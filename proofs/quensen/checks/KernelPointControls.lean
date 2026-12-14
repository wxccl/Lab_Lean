import DepthPointControls

set_option warningAsError true

namespace IndependentPointControls
noncomputable section

open OriginalSpin Quensen.Extreme

theorem original_minimum_on_physical_domain {k : ℕ} {x : ℝ}
    (_hk : 0 < k) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∃ ρ : SpinState k, xMean ρ = (k : ℝ) / 2 * x) ∧
    IsLeast (values k x) (F k x) := by
  refine ⟨?_, OriginalSpin.F_isLeast hx.1 hx.2⟩
  obtain ⟨_, ρ, hρ, _⟩ := OriginalSpin.values_nonempty (k := k) hx.1 hx.2
  exact ⟨ρ, hρ⟩

theorem original_mono_in_normalized_squared_mean {k : ℕ} {u v : ℝ}
    (_hk : 0 < k) (_hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    F k (Real.sqrt u) ≤ F k (Real.sqrt v) :=
  OriginalSpin.G_mono huv hv

theorem common_state_k8_original22 :
    (607 / 18 - 30 : ℝ) / 12 = 67 / 216 ∧
    (27 / 406 : ℝ) < 6 * F 8 (Real.sqrt ((607 / 18 - 30) / 12)) := by
  have h : (607 / 18 - 30 : ℝ) / 12 = 67 / 216 := by norm_num
  refine ⟨h, ?_⟩
  rw [h, ← Quensen.DepthPoint.eq22_k8_point.1]
  exact Quensen.DepthPoint.eq22_k8_point.2

theorem common_state_k9_original23 :
    (607 / 18 - 28 : ℝ) / 36 = 103 / 648 ∧
    (27 / 406 : ℝ) < 6 * F 9 (Real.sqrt ((607 / 18 - 28) / 36)) := by
  have h : (607 / 18 - 28 : ℝ) / 36 = 103 / 648 := by norm_num
  refine ⟨h, ?_⟩
  rw [h, ← Quensen.DepthPoint.eq23_k9_point.1]
  exact Quensen.DepthPoint.eq23_k9_point.2

#print axioms OriginalSpin.polarized_capacity
#print axioms OriginalSpin.values_nonempty
#print axioms OriginalSpin.F_isLeast
#print axioms OriginalSpin.G_mono
#print axioms Quensen.DepthPoint.pivotsEight
#print axioms Quensen.DepthPoint.pivotsNine
#print axioms original_minimum_on_physical_domain
#print axioms original_mono_in_normalized_squared_mean
#print axioms common_state_k8_original22
#print axioms common_state_k9_original23

end
end IndependentPointControls
