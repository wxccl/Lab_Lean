import Std

namespace Theory
open Std Lean.Grind
set_option maxHeartbeats 2400000

section
variable {F : Type} [CommRing F]
-- t = tanh ξ, q = sech ξ. Jet of C_n = q (-i t)^n, with ξ as variable.
-- Derivative recursion is the product rule using q'=-qt, t'=1-t².
def coeff (i q t : F) : Nat → F
  | 0 => q
  | n+1 => (-i*t)*coeff i q t n
def deriv (i q t : F) : Nat → F
  | 0 => -q*t
  | n+1 => (-i*(1-t^2))*coeff i q t n + (-i*t)*deriv i q t n
def number : Nat → F
  | 0 => 0
  | n+1 => number n + 1

theorem vacuum (i : F) : coeff i 1 0 0 = 1 ∧ ∀ n, coeff i 1 0 (n+1)=0 := by
  refine ⟨rfl,?_⟩
  intro n
  rw [coeff]
  grind

theorem closed (i q t : F) (n : Nat) : coeff i q t n = q*(-i*t)^n := by
  induction n with
  | zero => rw [coeff]; grind
  | succ n ih => rw [coeff,ih,Semiring.pow_succ]; grind

theorem boundary (i q t : F) : i*deriv i q t 0 = coeff i q t 1 := by
  simp only [deriv,coeff]
  grind

theorem ladder (i q t : F) (hi : i^2 = -1) (n : Nat) :
    i * deriv i q t (n+1) =
      (number n+2) * coeff i q t (n+2) + (number n+1)*coeff i q t n := by
  induction n with
  | zero =>
    simp only [deriv,coeff,number]
    grind
  | succ n ih =>
    rw [deriv,number,coeff.eq_2 i q t (n+2)]
    have mul := congrArg (fun x => (-i*t)*x) ih
    have e : coeff i q t (n+2) = (-i*t)*coeff i q t (n+1) := rfl
    have f : (-i*t)*coeff i q t n = coeff i q t (n+1) := rfl
    simp only [e] at mul ⊢
    grind

-- Partial probability of sectors n=0,...,M-1 plus the geometric tail.
def mass (q t : F) : Nat → F
  | 0 => 0
  | m+1 => mass q t m + q^2*(t^2)^m

theorem finite_norm (q t : F) (h : q^2+t^2=1) (m : Nat) :
    mass q t m + (t^2)^m = 1 := by
  induction m with
  | zero => rw [mass]; grind
  | succ m ih =>
    rw [mass,Semiring.pow_succ (t^2) m]
    rw [show q^2=1-t^2 by grind]
    grind

-- Exact identities for the Hellinger part of the fit.
-- Row entries are root probabilities and their derivative at the reference.
def total (g : F × F → F) : List (F × F) → F
  | [] => 0
  | r::rs => g r + total g rs

theorem overlap (ps : List (F × F)) :
    total (fun r => (r.1-r.2)^2) ps =
    total (fun r => r.1^2) ps + total (fun r => r.2^2) ps -
    2*total (fun r => r.1*r.2) ps := by
  induction ps with
  | nil => simp only [total]; grind
  | cons r rs ih => simp only [total]; rw [ih]; grind

theorem fisher_bin (r t : F) :
    (2*r*t)^2 = 4*t^2*r^2 := by grind

end
section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem fisher_leading (ps : List (R × R)) (h : ∀ r ∈ ps, 0 < r.1) :
    total (fun r => (2*r.1*r.2)^2 / r.1^2) ps =
    4*total (fun r => r.2^2) ps := by
  induction ps with
  | nil => simp only [total]; grind
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at h
    have a := h.1
    have b := OrderedRing.sq_pos (a := r.1) (by grind)
    have c := Field.div_mul_cancel (x := (2*r.1*r.2)^2) (show r.1^2 ≠ 0 by grind)
    have d : (2*r.1*r.2)^2/r.1^2=4*r.2^2 := by
      have f := fisher_bin r.1 r.2
      apply Std.IsPartialOrder.le_antisymm
      · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right b).mp
        grind
      · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right b).mp
        grind
    simp only [total,d,ih h.2]
    grind

-- Eq. 34 including samples exactly at the mean.
variable [DecidableLE R]
def energy (f : R → R) : List R → R
  | [] => 0
  | x::xs => f x + energy f xs

theorem split (xs : List R) :
    energy (fun x => if 0 ≤ x then x^2 else 0) xs +
    energy (fun x => if x ≤ 0 then x^2 else 0) xs =
    energy (fun x => x^2) xs := by
  induction xs with
  | nil => simp only [energy]; grind
  | cons x xs ih => simp only [energy]; split <;> split <;> grind
end

-- Timing in ns. Only order, active widths and the two free gaps are modeled.
structure Gates where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
def valid (g : Gates) (mid : Nat) :=
  g.b=g.a+153800 ∧ g.b ≤ g.c ∧ g.d=g.c+mid ∧ g.d ≤ g.e ∧ g.f=g.e+153800
theorem elapsed (g : Gates) (mid : Nat) (h : valid g mid) :
    g.f-g.a = 307600+mid+(g.c-g.b)+(g.e-g.d) := by
  unfold valid at h
  omega
theorem nominal_time (g : Gates) (h : valid g 85000) :
    392600 ≤ g.f-g.a ∧ (g.f-g.a=392600 ↔ g.c=g.b ∧ g.e=g.d) := by
  unfold valid at h
  omega
theorem overlap_rejected (g : Gates) (mid : Nat) (h : g.c < g.b) : ¬ valid g mid := by
  unfold valid
  omega

#print axioms vacuum
#print axioms closed
#print axioms boundary
#print axioms ladder
#print axioms finite_norm
#print axioms overlap
#print axioms fisher_bin
#print axioms fisher_leading
#print axioms split
#print axioms elapsed
#print axioms nominal_time
#print axioms overlap_rejected
end Theory
