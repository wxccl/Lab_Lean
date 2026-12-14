import VarianceBudget
import TrialThree

set_option warningAsError true

namespace IndependentEvenAux
noncomputable section

theorem physical_density_budget {n k : ℕ} {ρ : MState (Physical.Basis n)}
    (hk : 0 < k) (h : Register.KP k ρ) :
    Physical.S ρ ≤ Quensen.Extreme.xBound n k + (((n : ℝ) / 2) + 1)^2 * Physical.V ρ :=
  Quensen.Extreme.density_budget hk h

theorem exact_trial_upper {K : ℕ} (hK : 0 < K) {u w : ℝ}
    (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (capacity : (K : ℝ)^2 * u ≤ 2 * (K : ℝ) * ((K : ℝ) + 1) * w * (1 - w)) :
    OriginalSpin.F (2 * K) (Real.sqrt u) ≤ w / (K : ℝ) :=
  OriginalSpin.G_trial hK hu hw0 hw1 capacity

#print axioms Quensen.Extreme.block_second_sum
#print axioms Quensen.Extreme.mean_cross_budget
#print axioms Quensen.Extreme.local_budget
#print axioms physical_density_budget
#print axioms exact_trial_upper

end
end IndependentEvenAux
