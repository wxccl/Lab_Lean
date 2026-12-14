import DepthTenInterval

set_option warningAsError true

namespace IndependentK10
noncomputable section

open OriginalSpin

def independentlyCentered (j : Fin 321) : Rat := -5 + (j.val : Rat) / 32
def independentlyPadded : Rat := -21 / 1000 + 1 / 4096
def independentDiagonal (j : Fin 321) (i : Nat) : Rat :=
  ((Nat.choose 10 i : Nat) : Rat) * (((i : Rat) - 5 - independentlyCentered j)^2 - independentlyPadded)
def independentOffDiagonal (i : Nat) : Rat :=
  -(3 / 80 : Rat) * (10 - (i : Rat)) * ((Nat.choose 10 i : Nat) : Rat) / 2

theorem positive_rational_pivots :
    ∀ j : Fin 321, ∀ b : Fin 11, 0 < pivots (independentDiagonal j) independentOffDiagonal b.val := by
  have hD (j : Fin 321) : independentDiagonal j =
      diagQ 10 (grid 10 32 j.val) Quensen.DepthTen.paddedEnergy10 := by
    funext i
    simp only [independentDiagonal, diagQ, independentlyCentered, independentlyPadded, grid,
      Quensen.DepthTen.paddedEnergy10, Quensen.DepthTen.energy10]
    norm_num
  have hE : independentOffDiagonal = offQ 10 Quensen.DepthTen.slope10 := by
    funext i
    rfl
  intro j b
  rw [hD, hE]
  exact Quensen.DepthTen.allPivots10 j b

theorem distinct_radicands_and_interval :
    Quensen.Extreme.u22 12 10 (607 / 18 : ℝ) = -41 / 108 ∧
    Quensen.Extreme.u23 12 10 (607 / 18 : ℝ) = 31 / 648 ∧
    ((3 / 125 : ℝ) ≤ 6 * F 10 (Real.sqrt ((607 / 18 - 32) / 36)) ∧
      6 * F 10 (Real.sqrt ((607 / 18 - 32) / 36)) ≤ (49 / 2000 : ℝ)) := by
  refine ⟨Quensen.DepthTen.eq22_outside_domain.1, Quensen.DepthTen.eq23_argument, ?_⟩
  have hu : ((607 / 18 - 32) / 36 : ℝ) = 31 / 648 := by norm_num
  rw [hu, ← Quensen.DepthTen.eq23_argument]
  exact Quensen.DepthTen.eq23_interval

theorem measured_point_margin :
    (17053 / 406000 : ℝ) ≤ (27 / 406 : ℝ) - 6 * F 10 (Real.sqrt (31 / 648)) := by
  rw [← Quensen.DepthTen.eq23_argument]
  exact Quensen.DepthTen.eq23_separation_margin

#print axioms Quensen.DepthTen.allPivots10
#print axioms Quensen.DepthTen.eq22_outside_domain
#print axioms Quensen.DepthTen.eq23_interval
#print axioms Quensen.DepthTen.eq23_separation_margin
#print axioms positive_rational_pivots
#print axioms distinct_radicands_and_interval
#print axioms measured_point_margin

end
end IndependentK10
