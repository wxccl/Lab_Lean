import SpinGrid

set_option warningAsError true

namespace IndependentRoundTwoLDL

open OriginalSpin

def testedPivot (j : Fin 3) (b : Nat) : Rat :=
  pivots (diagQ 1 (grid 1 2 j.val) ((-35 : Rat) / 48 + (1 / (2 : Rat))^2 / 4))
    (offQ 1 2) b

theorem retained_outer_centers_pass :
    testedPivot 0 0 = 2 / 3 ∧ testedPivot 0 1 = 1 / 6 ∧
      testedPivot 2 0 = 5 / 3 ∧ testedPivot 2 1 = 1 / 15 := by
  decide +kernel

theorem omitted_center_pivot :
    testedPivot 1 0 = 11 / 12 ∧ testedPivot 1 1 = -23 / 132 := by
  decide +kernel

theorem missing_center_cannot_populate_kernel_premise :
    ¬ ∀ j : Fin (1 * 2 + 1), ∀ b : Fin (1 + 1), 0 <
      pivots (diagQ 1 (grid 1 2 j.val) ((-35 : Rat) / 48 + (1 / (2 : Rat))^2 / 4))
        (offQ 1 2) b.val := by
  intro assumed
  have wrong : 0 < testedPivot 1 1 := assumed 1 1
  rw [omitted_center_pivot.2] at wrong
  norm_num at wrong

theorem coupled_zero_pivot_rejected :
    diagQ 1 (-1 / 2) 0 0 = 0 ∧ diagQ 1 (-1 / 2) 0 1 = 1 ∧ offQ 1 1 0 = -1 / 2 ∧
      ¬ (∀ b : Fin 2, 0 < pivots (diagQ 1 (-1 / 2) 0) (offQ 1 1) b.val) := by
  decide +kernel

#check OriginalSpin.centers_from_grid
#print axioms OriginalSpin.grid_cover
#print axioms OriginalSpin.centers_from_grid
#print axioms retained_outer_centers_pass
#print axioms omitted_center_pivot
#print axioms missing_center_cannot_populate_kernel_premise
#print axioms coupled_zero_pivot_rejected

end IndependentRoundTwoLDL
