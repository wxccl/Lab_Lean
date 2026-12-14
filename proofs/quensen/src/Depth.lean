import Std

namespace Depth
open Std Lean.Grind
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

-- Block of n qubits. x,y are first moments divided by n/2, p is absolute
-- z parity, s is FOUR times the transverse second moment. The two quantum
-- inputs that need an operator realization are explicit in Good.
structure Block (R : Type) where
  n : R
  x : R
  y : R
  p : R
  s : R

structure Good (k : R) (b : Block R) : Prop where
  pos : 0 ≤ b.n
  cap : b.n ≤ k
  p0 : 0 ≤ b.p
  p1 : b.p ≤ 1
  complement : b.x^2+b.y^2+b.p^2 ≤ 1
  casimir : b.s ≤ b.n*(b.n+2)

def size : List (Block R) → R
  | [] => 0
  | b::bs => b.n + size bs
def squares : List (Block R) → R
  | [] => 0
  | b::bs => b.n^2 + squares bs
def parity : List (Block R) → R
  | [] => 1
  | b::bs => b.p * parity bs
def cross (a : Block R) : List (Block R) → R
  | [] => 0
  | b::bs => 2*a.n*b.n*(a.x*b.x+a.y*b.y) + cross a bs
def spin : List (Block R) → R
  | [] => 0
  | b::bs => b.s + spin bs + cross b bs

variable {k : R}
theorem eq14 {a b : Block R} (ha : Good k a) (hb : Good k b) :
    a.x*b.x+a.y*b.y+a.p*b.p ≤ 1 := by
  have u := ha.complement
  have v := hb.complement
  have i := OrderedRing.sq_nonneg (a := a.x-b.x)
  have j := OrderedRing.sq_nonneg (a := a.y-b.y)
  have l := OrderedRing.sq_nonneg (a := a.p-b.p)
  grind

theorem pair_bound {a b : Block R} (ha : Good k a) (hb : Good k b) {p : R}
    (hp : p ≤ a.p*b.p) :
    2*a.n*b.n*(a.x*b.x+a.y*b.y) ≤ 2*a.n*b.n*(1-p) := by
  have e := eq14 ha hb
  have pos := OrderedRing.mul_nonneg ha.pos hb.pos
  exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) (by grind)

theorem ranges (bs : List (Block R)) (ok : ∀ b ∈ bs, Good k b) :
    0 ≤ size bs ∧ 0 ≤ parity bs ∧ parity bs ≤ 1 ∧ squares bs ≤ (size bs)^2 := by
  induction bs with
  | nil => simp only [size,parity,squares]; grind
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at ok
    obtain ⟨a,c,d,e⟩ := ih ok.2
    have x := ok.1.pos
    have y := ok.1.p0
    have z := ok.1.p1
    have h := OrderedRing.mul_nonneg x a
    have g := OrderedRing.mul_nonneg y c
    have l := OrderedRing.mul_le_mul_of_nonneg_left d y
    simp only [size,parity,squares]
    grind

theorem cross_bound {a : Block R} (ha : Good k a) (bs : List (Block R))
    (ok : ∀ b ∈ bs, Good k b) (p : R) (hp : p ≤ a.p * parity bs) :
    cross a bs ≤ 2*a.n*size bs*(1-p) := by
  induction bs with
  | nil => simp only [cross,size]; grind
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at ok
    obtain ⟨_,lo,hi,_⟩ := ranges bs ok.2
    rw [parity] at hp
    have e := OrderedRing.mul_le_mul_of_nonneg_left hi ok.1.p0
    have g := OrderedRing.mul_le_mul_of_nonneg_right ok.1.p1 lo
    have r := OrderedRing.mul_le_mul_of_nonneg_left e ha.p0
    have s := OrderedRing.mul_le_mul_of_nonneg_left g ha.p0
    have l := pair_bound ha ok.1 (p := p) (by grind)
    have m := ih ok.2 (by grind)
    rw [cross,size]
    grind

theorem product_bound (bs : List (Block R)) (ok : ∀ b ∈ bs, Good k b)
    (p : R) (hp : p ≤ parity bs) :
    spin bs + ((size bs)^2-squares bs)*p ≤ size bs*(size bs+2) := by
  induction bs with
  | nil => simp only [spin,size,squares]; grind
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at ok
    rw [parity] at hp
    have g := OrderedRing.mul_le_mul_of_nonneg_right ok.1.p1 (ranges bs ok.2).2.1
    have f := ih ok.2 (by grind)
    have c := cross_bound ok.1 bs ok.2 p hp
    have s := ok.1.casimir
    rw [spin,squares,size]
    grind

-- A proof for arbitrary partitions, including partitions that cannot be
-- regrouped into a k | N-k split without breaking an entangled block.
theorem small (bs : List (Block R)) (ok : ∀ b ∈ bs, Good k b)
    (u : R) (cap : ∀ b ∈ bs, b.n ≤ u) : squares bs ≤ u * size bs := by
  induction bs with
  | nil => simp only [squares,size]; grind
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at ok cap
    have x := ih ok.2 cap.2
    have y := OrderedRing.mul_le_mul_of_nonneg_right cap.1 ok.1.pos
    rw [size,squares]
    grind

theorem one_large (bs : List (Block R)) (ok : ∀ b ∈ bs, Good k b)
    (a : Block R) (mem : a ∈ bs) :
    a.n ≤ size bs ∧ squares bs ≤ a.n^2+(size bs-a.n)^2 := by
  induction bs with
  | nil => simp at mem
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at ok
    rw [squares,size]
    rcases List.mem_cons.mp mem with h|h
    · subst b
      obtain ⟨g,_,_,l⟩ := ranges bs ok.2
      grind
    · obtain ⟨g,l⟩ := ih ok.2 h
      have d := ok.1.pos
      have e := OrderedRing.mul_nonneg d (show 0 ≤ size bs-a.n by grind)
      grind

theorem cap_squares (bs : List (Block R)) (ok : ∀ b ∈ bs, Good k b)
    (hk : size bs ≤ 2*k) : squares bs ≤ k^2+(size bs-k)^2 := by
  by_cases allSmall : ∀ b ∈ bs, b.n ≤ size bs-k
  · have g := small bs ok _ allSmall
    have h := (ranges bs ok).1
    have p := OrderedRing.mul_nonneg (show 0 ≤ k by grind) (show 0 ≤ 2*k-size bs by grind)
    grind
  · have ex : ∃ a ∈ bs, size bs-k < a.n := by
      apply Classical.byContradiction
      intro h
      apply allSmall
      intro a mem
      have neg : ¬ size bs-k < a.n := fun hl => h ⟨a,mem,hl⟩
      grind
    obtain ⟨a,mem,h⟩ := ex
    have g := (one_large bs ok a mem).2
    have c := (ok a mem).cap
    have p := OrderedRing.mul_nonneg (show 0 ≤ k-a.n by grind) (show 0 ≤ a.n-(size bs-k) by grind)
    grind

-- Mixture constructor uses the triangle inequality for absolute parity.
inductive Produced (k : R) : R → R → R → Prop where
  | tensor (bs : List (Block R)) (ok : ∀ b ∈ bs, Good k b) :
      Produced k (size bs) (spin bs) (parity bs)
  | mix {n s t p q w a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
      (hw : 0 ≤ w) (tri : w ≤ a*p+b*q)
      (first : Produced k n s p) (other : Produced k n t q) :
      Produced k n (a*s+b*t) w

theorem eq4 {n s p : R} (h : Produced k n s p) (hk : n ≤ 2*k) (hu : k ≤ n) :
    s + 2*k*(n-k)*p ≤ n*(n+2) := by
  induction h with
  | tensor bs ok =>
    have u := product_bound bs ok (parity bs) (by grind)
    have m := OrderedRing.mul_le_mul_of_nonneg_right (cap_squares bs ok hk) (ranges bs ok).2.1
    grind
  | @mix n s t p q w a b ha hb hab _ tri _ _ ih1 ih2 =>
    have x := OrderedRing.mul_le_mul_of_nonneg_left (ih1 hk hu) ha
    have y := OrderedRing.mul_le_mul_of_nonneg_left (ih2 hk hu) hb
    have pos := OrderedRing.mul_nonneg (show 0 ≤ k by grind) (show 0 ≤ n-k by grind)
    have g := OrderedRing.mul_le_mul_of_nonneg_left tri pos
    have eq : a*n*(n+2)+b*n*(n+2) = n*(n+2) := by
      rw [show b = 1-a by grind]
      grind
    grind

theorem witness12 : ¬ Produced (10:Rat) 12 (4*(607/18)) (25/29) := by
  intro h
  have v := eq4 h (by decide +kernel) (by decide +kernel)
  exact (show ¬ ((4*(607/18):Rat) + 2*10*(12-10)*(25/29) ≤ 12*(12+2)) by decide +kernel) v

#print axioms eq14
#print axioms product_bound
#print axioms cap_squares
#print axioms eq4
#print axioms witness12
-- Real part of a complex inner product. sub x y t denotes x - t y.
-- Only universal laws are assumed, never bounds on spin or entanglement.
structure Space (R V : Type) [Field R] [LE R] where
  ip : V → V → R
  sub : V → V → R → V
  sym : ∀ x y, ip x y = ip y x
  lin : ∀ x y z t, ip (sub x y t) z = ip x z - t*ip y z
  pos : ∀ x, 0 ≤ ip x x

variable {V : Type}
structure Reflection (H : Space R V) where
  op : V → V
  selfAdj : ∀ x y, H.ip (op x) y = H.ip x (op y)
  sq : ∀ x, op (op x) = x

def anti {H : Space R V} (A B : Reflection H) :=
  ∀ x y, H.ip x (A.op (B.op y)) = - H.ip x (B.op (A.op y))

theorem orth {H : Space R V} (A B : Reflection H) (h : anti A B) (v : V) :
    H.ip (A.op v) (B.op v) = 0 := by
  have e := h v v
  rw [← A.selfAdj v (B.op v),← B.selfAdj v (A.op v),H.sym (B.op v) (A.op v)] at e
  grind

def project (H : Space R V) (v x : V) := H.sub v x (H.ip v x)
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem energy (H : Space R V) (v x : V) (hx : H.ip x x=1) :
    H.ip (project H v x) (project H v x) = H.ip v v - (H.ip v x)^2 := by
  have h : ∀ z, H.ip z (project H v x) = H.ip v z - H.ip v x * H.ip x z := by
    intro z
    rw [H.sym,project,H.lin]
  unfold project at *
  rw [H.lin,h,h,H.sym x v,hx]
  grind

theorem bessel (H : Space R V) (v x y z : V) (hv : H.ip v v=1)
    (hx : H.ip x x=1) (hy : H.ip y y=1) (hz : H.ip z z=1)
    (xy : H.ip x y=0) (xz : H.ip x z=0) (yz : H.ip y z=0) :
    (H.ip v x)^2+(H.ip v y)^2+(H.ip v z)^2 ≤ 1 := by
  have g := H.pos (project H (project H (project H v x) y) z)
  rw [energy _ _ _ hz,energy _ _ _ hy,energy _ _ _ hx] at g
  simp only [project,H.lin,xy,xz,yz,hv] at g
  grind

theorem local12 (H : Space R V) (v : V) (hv : H.ip v v=1)
    (X Y P : Reflection H) (xy : anti X Y) (xp : anti X P) (yp : anti Y P) :
    (H.ip v (X.op v))^2+(H.ip v (Y.op v))^2+(H.ip v (P.op v))^2 ≤ 1 := by
  apply bessel H v _ _ _ hv
  · rw [X.selfAdj,X.sq,hv]
  · rw [Y.selfAdj,Y.sq,hv]
  · rw [P.selfAdj,P.sq,hv]
  · exact orth X Y xy v
  · exact orth X P xp v
  · exact orth Y P yp v

-- For a site i take X_i,Y_i and ±Z^⊗N. Then average over sites and states.
inductive Averages : R → R → R → Prop where
  | site {W : Type} (H : Space R W) (v : W) (hv : H.ip v v=1)
      (X Y P : Reflection H) (xy : anti X Y) (xp : anti X P) (yp : anti Y P) :
      Averages (H.ip v (X.op v)) (H.ip v (Y.op v)) (H.ip v (P.op v))
  | convex {a b x y z u v w : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
      (l : Averages x y z) (r : Averages u v w) :
      Averages (a*x+b*u) (a*y+b*v) (a*z+b*w)

theorem jensen (a b x y : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have g := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb)
    (OrderedRing.sq_nonneg (a := x-y))
  have u : b=1-a := by grind
  subst b
  grind

theorem eq12 {x y z : R} (h : Averages x y z) : x^2+y^2+z^2 ≤ 1 := by
  induction h with
  | site H v hv X Y P xy xp yp => exact local12 H v hv X Y P xy xp yp
  | @convex a b x y z u v w ha hb hab _ _ hl hr =>
    have f := OrderedRing.mul_le_mul_of_nonneg_left hl ha
    have g := OrderedRing.mul_le_mul_of_nonneg_left hr hb
    have q := jensen a b x u ha hb hab
    have r := jensen a b y v ha hb hab
    have t := jensen a b z w ha hb hab
    grind

theorem swap_bound (H : Space R V) (v : V) (hv : H.ip v v=1) (W : Reflection H) :
    H.ip v (W.op v) ≤ 1 := by
  have t := H.pos (H.sub v (W.op v) 1)
  have w : H.ip (W.op v) (W.op v)=1 := by rw [W.selfAdj,W.sq,hv]
  rw [H.lin,H.sym v,H.sym (W.op v),H.lin,H.lin,w,hv,H.sym (W.op v) v] at t
  grind

-- W is the mean swap expectation on distinct pairs. z2 = 4<J_z²>.
-- The swap expansion of the Casimir operator is the explicit bridge 'expand'.
theorem good_of_operators (b : Block R) (hn : 1 ≤ b.n) (hk : b.n ≤ k)
    (hp : 0 ≤ b.p) (avg : Averages b.x b.y b.p) (w z2 : R)
    (hw : w ≤ 1) (hz : 0 ≤ z2)
    (expand : b.s+z2 = 3*b.n+b.n*(b.n-1)*(2*w-1)) : Good k b := by
  have ball := eq12 avg
  have sx := OrderedRing.sq_nonneg (a := b.x)
  have sy := OrderedRing.sq_nonneg (a := b.y)
  have sd := OrderedRing.sq_nonneg (a := b.p-1)
  have g := OrderedRing.mul_nonneg (show 0 ≤ b.n by grind) (show 0 ≤ b.n-1 by grind)
  have t := OrderedRing.mul_le_mul_of_nonneg_left hw g
  exact ⟨by grind,hk,hp,by grind,ball,by grind⟩

theorem operator_product (bs : List (Block R)) (hk : size bs ≤ 2*k) (hu : k ≤ size bs)
    (h : ∀ b ∈ bs, 1 ≤ b.n ∧ b.n ≤ k ∧ 0 ≤ b.p ∧ Averages b.x b.y b.p ∧
      ∃ w z2 : R, w ≤ 1 ∧ 0 ≤ z2 ∧ b.s+z2 = 3*b.n+b.n*(b.n-1)*(2*w-1)) :
    spin bs + 2*k*(size bs-k)*parity bs ≤ size bs*(size bs+2) := by
  apply eq4 _ hk hu
  apply Produced.tensor
  intro b hb
  obtain ⟨hn,cap,hp,avg,w,z2,hw,hz,e⟩ := h b hb
  exact good_of_operators b hn cap hp avg w z2 hw hz e

#print axioms operator_product
#print axioms eq12
#print axioms swap_bound
#print axioms good_of_operators
#print axioms pair_bound
#print axioms ranges
#print axioms cross_bound
#print axioms small
#print axioms one_large
#print axioms orth
#print axioms energy
#print axioms bessel
#print axioms local12
#print axioms jensen
end Depth
