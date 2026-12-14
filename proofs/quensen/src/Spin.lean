import Std

namespace Spin
open Std Lean.Grind
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

structure Site (R : Type) where
  x : R
  y : R
  z : R

def valid (p : Site R) := p.x^2 + p.y^2 + p.z^2 ≤ 1

-- (a+ib,c+id), Pauli expectations in real coordinates
def bloch (a b c d : R) : Site R :=
  ⟨2*(a*c+b*d), 2*(a*d-b*c), a^2+b^2-c^2-d^2⟩

theorem pure_valid (a b c d : R) (h : a^2+b^2+c^2+d^2=1) :
    valid (bloch a b c d) := by
  have eq : (2*(a*c+b*d))^2+(2*(a*d-b*c))^2+(a^2+b^2-c^2-d^2)^2 =
            (a^2+b^2+c^2+d^2)^2 := by grind
  simp only [valid,bloch,eq,h]
  grind

def mean (f : Site R → R) : List (Site R) → R
  | [] => 0
  | p::ps => f p + mean f ps

-- 4 <J_f²>, obtained by adding one Pauli observable, σ² = I
-- and factorising cross correlations in a product state.
def second (f : Site R → R) : List (Site R) → R
  | [] => 0
  | p::ps => 1 + 2*f p*mean f ps + second f ps

def count : List (Site R) → R
  | [] => 0
  | _::ps => 1 + count ps

def var4 (ps : List (Site R)) := second Site.z ps - (mean Site.z ps)^2
def d4 (ps : List (Site R)) := second Site.x ps + second Site.y ps - 2*count ps

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem add_var (p : Site R) (ps : List (Site R)) :
    var4 (p::ps) = 1-p.z^2+var4 ps := by
  simp only [var4,second,mean]
  grind

def gap (p q : Site R) := (1-p.z^2)+(1-q.z^2)-2*(p.x*q.x+p.y*q.y)

theorem gap_pos (p q : Site R) (hp : valid p) (hq : valid q) : 0 ≤ gap p q := by
  have hx := OrderedRing.sq_nonneg (a := p.x-q.x)
  have hy := OrderedRing.sq_nonneg (a := p.y-q.y)
  unfold valid at hp hq
  unfold gap
  grind

def row (p : Site R) : List (Site R) → R
  | [] => 0
  | q::qs => gap p q + row p qs

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem row_eq (p : Site R) (ps : List (Site R)) :
    row p ps = count ps*(1-p.z^2)+var4 ps -
      2*(p.x * mean Site.x ps + p.y * mean Site.y ps) := by
  induction ps with
  | nil => simp only [row,count,var4,mean,second]; grind
  | cons q qs ih =>
    rw [row,ih,add_var]
    simp only [mean,count,gap]
    grind

def pairs : List (Site R) → R
  | [] => 0
  | p::ps => row p ps + pairs ps

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem exact_slack (ps : List (Site R)) :
    (count ps-1)*var4 ps - d4 ps = pairs ps := by
  induction ps with
  | nil => simp only [pairs,count,var4,mean,second,d4]; grind
  | cons p ps ih =>
    rw [pairs,← ih,row_eq,add_var]
    simp only [d4,second,count]
    grind

theorem pairs_pos (ps : List (Site R)) (ok : ∀ p ∈ ps, valid p) : 0 ≤ pairs ps := by
  induction ps with
  | nil => simp [pairs]
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at ok
    have hr : 0 ≤ row p ps := by
      obtain ⟨hp,hps⟩ := ok
      clear ih
      induction ps with
      | nil => simp [row]
      | cons q qs iq =>
        simp only [List.forall_mem_cons] at hps
        have a := gap_pos p q hp hps.1
        have b := iq hps.2
        rw [row]
        grind
    have ht := ih ok.2
    rw [pairs]
    grind

-- n=N, d=4(S-N/2), z=2<Jz>, t=4<Jz²>. Every branch mixes the same N.
inductive Sep : R → R → R → R → Prop where
  | product (ps : List (Site R)) (ok : ∀ p ∈ ps, valid p) :
      Sep (count ps) (d4 ps) (mean Site.z ps) (second Site.z ps)
  | mix {n d e z w t u a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
      (left : Sep n d z t) (right : Sep n e w u) :
      Sep n (a*d+b*e) (a*z+b*w) (a*t+b*u)

theorem concave (z w t u a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*(t-z^2)+b*(u-w^2) ≤ a*t+b*u-(a*z+b*w)^2 := by
  have sq := OrderedRing.sq_nonneg (a := z-w)
  have g := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) sq
  have aux : b = 1-a := by grind
  subst b
  grind

theorem linear_mix (d e x y a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : d ≤ x) (he : e ≤ y) : a*d+b*e ≤ a*x+b*y := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left hd ha
  have k := OrderedRing.mul_le_mul_of_nonneg_left he hb
  grind

theorem eq28 {n d z t : R} (h : Sep n d z t) (hn : 1 ≤ n) :
    d ≤ (n-1)*(t-z^2) := by
  induction h with
  | product ps ok =>
    have hpos := pairs_pos ps ok
    rw [← exact_slack] at hpos
    unfold var4 at hpos
    grind
  | @mix n d e z w t u a b ha hb hab _ _ ih1 ih2 =>
    have hmix := linear_mix _ _ _ _ _ _ ha hb (ih1 hn) (ih2 hn)
    have hvar := OrderedRing.mul_le_mul_of_nonneg_left
      (concave z w t u a b ha hb hab) (show 0 ≤ n-1 by grind)
    grind

def xi2 (n d z t : R) : R := (n-1)*(t-z^2) / d

theorem ratio_iff (x d : R) (hd : 0 < d) : x / d < 1 ↔ x < d := by
  have h := Field.div_mul_cancel (x := x) (show d ≠ 0 by grind)
  constructor
  · intro hs
    have hm := OrderedRing.mul_lt_mul_of_pos_right hs hd
    grind
  · intro hs
    apply Classical.byContradiction
    intro hn
    have hm := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1 ≤ x/d by grind) (show 0 ≤ d by grind)
    grind

theorem squeezing {n d z t : R} (hn : 1 ≤ n) (hd : 0 < d)
    (hs : xi2 n d z t < 1) : ¬ Sep n d z t := by
  intro hsep
  have bound := eq28 hsep hn
  have vio := (ratio_iff _ d hd).mp hs
  grind

-- For Eq. (29), first divide within each sector. Mixing z and t is linear.
inductive Sectors : R → R → R → Prop where
  | fixed {n d z t : R} (hn : 1 < n) (h : Sep n d z t) :
      Sectors (d/(n-1)) z t
  | mix {d e z w t u a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
      (left : Sectors d z t) (right : Sectors e w u) :
      Sectors (a*d+b*e) (a*z+b*w) (a*t+b*u)

theorem eq29 {d z t : R} (h : Sectors d z t) : d ≤ t-z^2 := by
  induction h with
  | @fixed n d z t hn h =>
    have bound := eq28 h (by grind)
    have hn' : 0 < n-1 := by grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hn').mp
    rw [Field.div_mul_cancel (by grind)]
    grind
  | @mix d e z w t u a b ha hb hab _ _ ih1 ih2 =>
    have a1 := linear_mix _ _ _ _ _ _ ha hb ih1 ih2
    have a2 := concave z w t u a b ha hb hab
    grind

-- Genuine product-state countermodels in the moment semantics.
def xp : Site Rat := ⟨1,0,0⟩
def xm : Site Rat := ⟨-1,0,0⟩
def up : Site Rat := ⟨0,0,1⟩

theorem wrong_if_negative : Sep (2:Rat) (-2) 0 2 ∧ xi2 (2:Rat) (-2) 0 2 < 1 := by
  constructor
  ·
    have hh := Sep.product [xp,xm] (by simp [valid,xp,xm] <;> decide +kernel)
    rw [show count [xp,xm] = 2 by decide +kernel, show d4 [xp,xm] = -2 by decide +kernel,
        show mean Site.z [xp,xm] = 0 by decide +kernel, show second Site.z [xp,xm] = 2 by decide +kernel] at hh
    exact hh
  · decide +kernel

theorem singular : Sep (2:Rat) 0 2 4 := by
  have hh := Sep.product [up,up] (by simp [valid,up] <;> decide +kernel)
  rw [show count [up,up] = 2 by decide +kernel, show d4 [up,up] = 0 by decide +kernel,
      show mean Site.z [up,up] = 2 by decide +kernel, show second Site.z [up,up] = 4 by decide +kernel] at hh
  exact hh

theorem tight_and_bad_factor : Sep (2:Rat) 2 0 2 ∧
    xi2 (2:Rat) 2 0 2 = 1 ∧ ((2:Rat)-2)*2/2 < 1 := by
  constructor
  ·
    have hh := Sep.product [xp,xp] (by simp [valid,xp] <;> decide +kernel)
    rw [show count [xp,xp] = 2 by decide +kernel, show d4 [xp,xp] = 2 by decide +kernel,
        show mean Site.z [xp,xp] = 0 by decide +kernel, show second Site.z [xp,xp] = 2 by decide +kernel] at hh
    exact hh
  · decide +kernel

#print axioms pure_valid
#print axioms exact_slack
#print axioms eq28
#print axioms squeezing
#print axioms eq29
#print axioms wrong_if_negative
#print axioms singular
#print axioms tight_and_bad_factor

-- Pauli action in the real coordinates of C².
structure Ket (R : Type) where
  a : R
  b : R
  c : R
  d : R
def X (v : Ket R) : Ket R := ⟨v.c,v.d,v.a,v.b⟩
def Y (v : Ket R) : Ket R := ⟨v.d,-v.c,-v.b,v.a⟩
def Z (v : Ket R) : Ket R := ⟨v.a,v.b,-v.c,-v.d⟩
def ip (v w : Ket R) := v.a*w.a+v.b*w.b+v.c*w.c+v.d*w.d
def expect (v : Ket R) : Site R := ⟨ip v (X v),ip v (Y v),ip v (Z v)⟩
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem involutions (v : Ket R) : X (X v) = v ∧ Y (Y v) = v ∧ Z (Z v) = v := by
  cases v
  simp [X,Y,Z,AddCommGroup.neg_neg]

theorem pauli_ball (v : Ket R) (h : ip v v = 1) : valid (expect v) := by
  have h1 : expect v = bloch v.a v.b v.c v.d := by
    simp [expect,ip,X,Y,Z,bloch]
    grind
  rw [h1]
  apply pure_valid
  unfold ip at h
  grind

theorem from_spinors (vs : List (Ket R)) (h : ∀ v ∈ vs, ip v v = 1) :
    let ps := vs.map expect
    d4 ps ≤ (count ps-1) * var4 ps := by
  intro ps
  have ok : ∀ p ∈ ps, valid p := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact pauli_ball v (h v hv)
  have g := pairs_pos ps ok
  rw [← exact_slack] at g
  grind

-- Do not double the x moment in the absence of transverse symmetry.
theorem false_positive_without_symmetry :
    Sep (2:Rat) 2 0 2 ∧ second Site.x [xp,xp] = 4 ∧ second Site.y [xp,xp] = 2 ∧
    xi2 (2:Rat) (2*second Site.x [xp,xp]-4) 0 2 = 1/2 :=
  ⟨tight_and_bad_factor.1, by decide +kernel⟩

-- Eq. (27) cannot be extended to a mixture with merely zero mean x,y.
def momentAvg (f : List (Site Rat) → Rat) := (f [xp,xp]+f [xm,xm])/2
theorem zero_mean_not_support :
    momentAvg (mean Site.x) = 0 ∧ momentAvg (mean Site.y) = 0 ∧
    momentAvg (second Site.z) > 0 ∧
    momentAvg (second Site.x)+momentAvg (second Site.y) > 4 ∧
    (∀ p ∈ [xp,xp], valid p) ∧ (∀ p ∈ [xm,xm], valid p) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · simp [valid,xp] <;> decide +kernel
  · simp [valid,xm] <;> decide +kernel

#print axioms involutions
#print axioms pauli_ball
#print axioms from_spinors
#print axioms false_positive_without_symmetry
#print axioms zero_mean_not_support
-- Parities are products on product states and affine on mixtures.
def prodP (f : Site R → R) : List (Site R) → R
  | [] => 1
  | p::ps => f p * prodP f ps

theorem tail_sq (f : Site R → R) (ps : List (Site R))
    (ok : ∀ p ∈ ps, (f p)^2 ≤ 1) : (prodP f ps)^2 ≤ 1 := by
  induction ps with
  | nil => simp only [prodP]; grind
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at ok
    have h := OrderedRing.mul_le_mul_of_nonneg_left (ih ok.2) (OrderedRing.sq_nonneg (a := f p))
    have u := ok.1
    rw [prodP]
    grind

theorem axis (x y t a : R) (ht : t^2 ≤ 1) (ha : a^2=1) :
    2*a*(x*(y*t)) ≤ x^2+y^2 := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left ht (OrderedRing.sq_nonneg (a := y))
  have e : (a*y*t)^2 = y^2*t^2 := by grind
  have aux : ∀ u : R, 2*x*u ≤ x^2+u^2 := by
    intro u
    have v := OrderedRing.sq_nonneg (a := x-u)
    grind
  have v := aux (a*y*t)
  rw [e] at v
  clear aux e ha
  grind

inductive Psep : R → R → R → Prop where
  | product (p q : Site R) (ps : List (Site R)) (ok : ∀ r ∈ p::q::ps, valid r) :
      Psep (prodP Site.x (p::q::ps)) (prodP Site.y (p::q::ps)) (prodP Site.z (p::q::ps))
  | mix {a b x y z u v w : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
      (l : Psep x y z) (r : Psep u v w) :
      Psep (a*x+b*u) (a*y+b*v) (a*z+b*w)

theorem signed9 {x y z : R} (h : Psep x y z) (a b c : R)
    (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) : a*x+b*y+c*z ≤ 1 := by
  induction h with
  | product p q ps ok =>
    simp only [List.forall_mem_cons,valid] at ok
    have dims : ∀ r ∈ ps, r.x^2 ≤ 1 ∧ r.y^2 ≤ 1 ∧ r.z^2 ≤ 1 := by
      intro r hr
      have h := ok.2.2 r hr
      have u := OrderedRing.sq_nonneg (a := r.x)
      have v := OrderedRing.sq_nonneg (a := r.y)
      have w := OrderedRing.sq_nonneg (a := r.z)
      grind
    have hx := axis p.x q.x _ _ (tail_sq Site.x ps (fun r hr => (dims r hr).1)) ha
    have hy := axis p.y q.y _ _ (tail_sq Site.y ps (fun r hr => (dims r hr).2.1)) hb
    have hz := axis p.z q.z _ _ (tail_sq Site.z ps (fun r hr => (dims r hr).2.2)) hc
    simp only [prodP]
    grind
  | mix hl hr hab _ _ ihl ihr =>
    have h := linear_mix _ _ _ _ _ _ hl hr ihl ihr
    grind

variable [DecidableLE R]
def sign (x : R) := if 0 ≤ x then (1:R) else -1
def absR (x : R) := if 0 ≤ x then x else -x
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sign_ok (x : R) : (sign x)^2=1 ∧ sign x*x = absR x := by
  unfold sign absR
  split <;> grind
theorem eq9 {x y z : R} (h : Psep x y z) : absR x+absR y+absR z ≤ 1 := by
  have f := signed9 h _ _ _ (sign_ok x).1 (sign_ok y).1 (sign_ok z).1
  rw [(sign_ok x).2,(sign_ok y).2,(sign_ok z).2] at f
  exact f

#print axioms eq9
#print axioms add_var
#print axioms gap_pos
#print axioms row_eq
#print axioms pairs_pos
#print axioms concave
#print axioms linear_mix
#print axioms ratio_iff
#print axioms tail_sq
#print axioms axis
#print axioms signed9
#print axioms sign_ok
end Spin
