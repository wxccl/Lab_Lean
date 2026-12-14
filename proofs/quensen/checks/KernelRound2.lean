import OriginalSpinReduction
import DepthTenWitness

set_option warningAsError true

namespace IndependentRoundTwo
noncomputable section
open Matrix
open scoped Matrix BigOperators

def magnet (k : ℕ) (i : Fin (k + 1)) : ℝ := (i.val : ℝ) - (k : ℝ) / 2

def around (k : ℕ) (i : ℕ) : ℝ := Real.sqrt (((k : ℝ) - i) * ((i : ℝ) + 1)) / 2

def between (k : ℕ) (i j : Fin (k + 1)) : ℝ :=
  if i.val + 1 = j.val then around k i.val else if j.val + 1 = i.val then around k j.val else 0

def physicalZ (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  diagonal fun i => ((magnet k i) : ℂ)

def physicalX (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  fun i j => ((between k i j) : ℂ)

def expected {k : ℕ} (ρ : MState (Fin (k + 1))) (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : ℝ :=
  (Matrix.trace (ρ.m * A)).re

def physicalValues (k : ℕ) (x : ℝ) : Set ℝ :=
  {v | ∃ ρ : MState (Fin (k + 1)),
    expected ρ (physicalX k) = (k : ℝ) / 2 * x ∧
    (expected ρ (physicalZ k * physicalZ k) - (expected ρ (physicalZ k))^2) / ((k : ℝ) / 2) = v}

theorem original_definition (k : ℕ) (x : ℝ) :
    OriginalSpin.F k x = sInf (physicalValues k x) := rfl

def realCapacity (k : ℕ) (a : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, between k i j * (a i * a j)

def realVariance (k : ℕ) (a : Fin (k + 1) → ℝ) : ℝ :=
  (∑ i, (a i)^2 * (magnet k i)^2) - (∑ i, (a i)^2 * magnet k i)^2

theorem polynomial_values (k : ℕ) (x : ℝ) (domain : 0 ≤ x) :
    physicalValues k x =
      {v | ∃ a : Fin (k + 1) → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, (a i)^2) = 1 ∧
        (k : ℝ) / 2 * x ≤ realCapacity k a ∧ realVariance k a / ((k : ℝ) / 2) = v} :=
  OriginalSpin.exact_polynomial_values domain

theorem centered_trial :
    ∃ ψ : Ket (Fin (10 + 1)),
      let ρ := MState.pure ψ
      expected ρ (physicalX 10) = 5 * Real.sqrt (31 / 648) ∧
        expected ρ (physicalZ 10 * physicalZ 10) - (expected ρ (physicalZ 10)) ^ 2 =
          (1 - Real.sqrt (1789 / 1944)) / 2 := by
  obtain ⟨ψ, hx, hz⟩ := Quensen.DepthTen.spinFive_witness_closed
  refine ⟨ψ, ?_, ?_⟩
  · change Physical.expect (MState.pure ψ) (OriginalSpin.X 10) = _
    rwa [← Quensen.DepthTen.jx_eq_original]
  · change Physical.expect (MState.pure ψ) (OriginalSpin.Z 10 * OriginalSpin.Z 10) -
      Physical.expect (MState.pure ψ) (OriginalSpin.Z 10)^2 = _
    rwa [← Quensen.DepthTen.jz_eq_original]

theorem point_formula23_not_violated :
    (6 : ℝ) * sInf (physicalValues 10 (Real.sqrt ((607 / 18 - 32) / 36))) < 27 / 406 := by
  have hu : (607 / 18 - 32 : ℝ) / 36 = 31 / 648 := by norm_num
  rw [hu, ← original_definition, ← Quensen.DepthTen.eq23_argument]
  exact Quensen.DepthTen.eq23_original_does_not_exclude

#check original_definition
#check polynomial_values
#check centered_trial
#check point_formula23_not_violated
#print axioms OriginalSpin.F
#print axioms OriginalSpin.exact_polynomial_values
#print axioms Quensen.DepthTen.eq23_original_does_not_exclude
#print axioms original_definition
#print axioms polynomial_values
#print axioms centered_trial
#print axioms point_formula23_not_violated

end
end IndependentRoundTwo
