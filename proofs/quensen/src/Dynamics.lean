import Std

namespace Dynamics
open Std Lean.Grind
set_option maxHeartbeats 2000000

-- In basis (minus,plus,aux), v=-i exp(iφ), u=conj(v).
-- c and s denote cos(θ/2) and sin(θ/2). No choice of laboratory phase is asserted.
structure Modes (F : Type) where
  m : F
  p : F
  a : F
  deriving DecidableEq

section
variable {F : Type} [CommRing F]
def outer (u v : F) (r : Modes F) : Modes F := ⟨-u*r.a,r.p,v*r.m⟩
def middle (c s u v : F) (r : Modes F) : Modes F :=
  ⟨r.m,c*r.p-s*u*r.a,s*v*r.p+c*r.a⟩
def run (c s u v w x y z : F) (r : Modes F) :=
  outer y z (middle c s w x (outer u v r))
def dot (r q : Modes F) := r.m*q.m+r.p*q.p+r.a*q.a

theorem transfer (c s u v w x y z m p : F) :
    run c s u v w x y z ⟨m,p,0⟩ =
    ⟨-y*(s*x*p+c*v*m),c*p-s*w*v*m,0⟩ := by
  simp [run,outer,middle]
  grind

theorem outer_unit (u v : F) (r q : Modes F) (h : u*v=1) :
    dot (outer v u q) (outer u v r) = dot q r := by
  simp only [dot,outer]
  grind

theorem middle_unit (c s u v : F) (r q : Modes F) (h : u*v=1) (hc : c^2+s^2=1) :
    dot (middle c s v u q) (middle c s u v r) = dot q r := by
  simp only [dot,middle]
  grind

theorem unitary (c s u v w x y z : F) (r q : Modes F)
    (h1 : u*v=1) (h2 : w*x=1) (h3 : y*z=1) (hc : c^2+s^2=1) :
    dot (run c s v u x w z y q) (run c s u v w x y z r) = dot q r := by
  unfold run
  rw [outer_unit _ _ _ _ h3, middle_unit _ _ _ _ _ _ h2 hc,outer_unit _ _ _ _ h1]

-- Omitted last swap leaves a nonzero auxiliary amplitude in general.
theorem missing_last (u v w x c s m p : F) :
    (middle c s w x (outer u v ⟨m,p,0⟩)).a = s*x*p+c*(v*m) := rfl

-- Pull back the measured number difference (plus minus minus) as a bilinear form.
-- This fixes every matrix element, not only diagonal populations.
def diff (q r : Modes F) := q.p*r.p-q.m*r.m
theorem observable (c s u v w x y z a b m p : F)
    (h1 : u*v=1) (h2 : w*x=1) (h3 : y*z=1) :
    diff (run c s v u x w z y ⟨a,b,0⟩) (run c s u v w x y z ⟨m,p,0⟩) =
      (c^2-s^2)*(b*p-a*m) - 2*c*s*(u*x*a*p+v*w*b*m) := by
  rw [transfer,transfer]
  simp only [diff]
  grind

theorem balanced (c u v w x y z a b m p : F)
    (h1 : u*v=1) (h2 : w*x=1) (h3 : y*z=1) (hc : 2*c*c=1) :
    diff (run c c v u x w z y ⟨a,b,0⟩) (run c c u v w x y z ⟨m,p,0⟩) =
    -(u*x*a*p+v*w*b*m) := by
  rw [observable _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3]
  grind

-- Matrix sign convention only. Reversing one phase reverses the interference term.
theorem two_bosons (c s u v w x y z : F) (h2 : w*x=1) :
    let r := run c s u v w x y z ⟨1,0,0⟩
    let q := run c s u v w x y z ⟨0,1,0⟩
    r.m*q.p+r.p*q.m = y*v*(s^2-c^2) := by
  simp only [transfer]
  grind
end

-- Arbitrary pair number. Store the coefficient of X^m in the reduced
-- polynomial after removing the common normalization and mode phases.
abbrev Poly := Nat → Int
def shift (f : Poly) : Poly
  | 0 => 0
  | n+1 => f n
def plus (f : Poly) : Poly := fun m => f m + shift f m
def minus (f : Poly) : Poly := fun m => f m - shift f m
def out : Nat → Poly
  | 0 => fun m => if m=0 then 1 else 0
  | n+1 => minus (plus (out n))

theorem cancellation (f : Poly) (m : Nat) :
    minus (plus f) (m+2) = f (m+2)-f m := by
  simp only [plus,minus,shift]
  omega

theorem odd_amplitude (n k : Nat) : out n (2*k+1) = 0 := by
  induction n generalizing k with
  | zero => simp [out]
  | succ n ih =>
    cases k with
    | zero => simp [out,minus,plus,shift,show out n 1=0 from ih 0]
    | succ k =>
      rw [out,show 2*(k+1)+1 = 2*k+1+2 by omega,cancellation,
          show 2*k+1+2=2*(k+1)+1 by omega,ih,ih]
      decide

def pascal : Nat → Nat → Int
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 1
  | n+1,k+1 => pascal n (k+1)+pascal n k

theorem even_amplitude (n k : Nat) : out n (2*k) = (-1:Int)^k * pascal n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [out,pascal]
  | succ n ih =>
    cases k with
    | zero =>
      have a := ih 0
      have b : pascal n 0=1 := by cases n <;> simp [pascal]
      simp [out,plus,minus,shift,pascal,b] at a ⊢
      exact a
    | succ k =>
      rw [out,show 2*(k+1) = 2*k+2 by omega,cancellation,
          show 2*k+2=2*(k+1) by omega,ih,ih,pascal,Int.pow_succ]
      grind

-- Printed Eq. (6) vs the defining property of a peak under a strictly increasing exp.
theorem printed_peak {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (e : R → R)
    (strict : ∀ x y, x < y → e x < e y) (a t : R) (ha : 0 < a) (ht : 0 < t) :
    a*e 0 < a*e t ∧ a*e (-t) < a*e 0 := by
  exact ⟨OrderedRing.mul_lt_mul_of_pos_left (strict 0 t ht) ha,
         OrderedRing.mul_lt_mul_of_pos_left (strict (-t) 0 (by grind)) ha⟩

def leak : Rat := ((2940:Rat)/(47/10))^2 / (((2940:Rat)/(47/10))^2 + 2660^2)
theorem off_resonant : 52/1000 < leak ∧ leak < 53/1000 ∧ ¬ (leak ≤ 25/1000) := by
  decide +kernel

theorem nominal : (2:Rat)*2940*85/1000000=4998/10000 := by decide +kernel
-- Correct rounding of the three inputs by half a last displayed digit cannot give 2%.
theorem rounding : (5:Rat)/100 < 2935^2/(2935^2+((475:Rat)/100*2665)^2) ∧
    (2945:Rat)^2/(2945^2+((465:Rat)/100*2655)^2) < 55/1000 := by decide +kernel
#print axioms rounding
#print axioms missing_last
#print axioms transfer
#print axioms unitary
#print axioms observable
#print axioms balanced
#print axioms two_bosons
#print axioms odd_amplitude
#print axioms even_amplitude
#print axioms printed_peak
#print axioms off_resonant
#print axioms nominal
def fac : Nat → Int
  | 0 => 1
  | n+1 => (n+1:Int)*fac n

theorem boundary (n : Nat) : pascal n (n+1)=0 ∧ pascal n n=1 := by
  have above : ∀ i j, i < j → pascal i j = 0 := by
    intro i
    induction i with
    | zero => intro j h; simp [pascal,show j≠0 by omega]
    | succ i ih =>
      intro j h
      cases j with
      | zero => omega
      | succ j =>
        rw [pascal,ih _ (by omega),ih _ (by omega)]
        decide
  refine ⟨above _ _ (by omega),?_⟩
  induction n with
  | zero => decide
  | succ n ih => rw [pascal,above _ _ (by omega),ih]; decide

theorem choose_fac (k l : Nat) :
    pascal (k+l) k * fac k * fac l = fac (k+l) := by
  induction k generalizing l with
  | zero =>
    have h : pascal l 0 = 1 := by cases l <;> simp [pascal]
    simp [h,fac]
  | succ k ih =>
    induction l with
    | zero => simp [fac,(boundary (k+1)).2]
    | succ l il =>
      have ik := ih (l+1)
      rw [show k+(l+1)=k+1+l by omega] at ik
      rw [show k+1+(l+1)=k+1+l+1 by omega]
      rw [pascal,fac.eq_2 k,fac.eq_2 l,fac.eq_2 (k+1+l)]
      rw [fac.eq_2 k] at il
      rw [fac.eq_2 l] at ik
      have e : ((k+1+l:Nat):Int)+1 = ((k:Int)+1)+((l:Int)+1) := by omega
      rw [e]
      calc
        _ = ((l:Int)+1)*(pascal (k+1+l) (k+1)*(((k:Int)+1)*fac k)*fac l)
            + ((k:Int)+1)*(pascal (k+1+l) k*fac k*(((l:Int)+1)*fac l)) := by grind
        _ = _ := by rw [il,ik]; grind

-- Equality after clearing the positive (n!)² and common 4^n denominators.
-- l=n-k. The bosonic norm of the monomial is an external model input.
theorem eq3 (k l : Nat) :
    out (k+l) (2*k) ^ 2 * fac (2*k) * fac (2*l) =
    pascal (2*k) k * pascal (2*l) l * fac (k+l)^2 := by
  have sign : ((-1:Int)^k)^2=1 := by
    induction k with
    | zero => decide
    | succ n ih => rw [Int.pow_succ]; grind
  have u := choose_fac k k
  have v := choose_fac l l
  rw [show k+k=2*k by omega] at u
  rw [show l+l=2*l by omega] at v
  rw [even_amplitude, ← u, ← v, ← choose_fac k l,Int.mul_pow,sign]
  grind

#print axioms boundary
#print axioms choose_fac
#print axioms eq3
#print axioms outer_unit
#print axioms middle_unit
#print axioms cancellation
end Dynamics
