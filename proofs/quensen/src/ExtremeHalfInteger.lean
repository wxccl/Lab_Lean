import PhysicalDicke

noncomputable section

namespace Quensen.Extreme

open Physical

-- ZH 对三个自旋，自旋 3/2 的中心 Dicke 态在 ⟨Jx⟩=0 时纵向方差为零。若错误限制 ⟨Jz⟩=0，则任何三比特态的方差至少是 1/4。
theorem k3_zero_mean_distortion :
    (∃ ρ : MState (Basis 3), expect ρ (J .x 3)=0 ∧ expect ρ (J .z 3)=1/2 ∧ V ρ=0) ∧
    (∀ ρ : MState (Basis 3), expect ρ (J .z 3)=0 → 1/4 ≤ V ρ) := by
  constructor
  · let ρ := MState.pure (dicke 3 1 (by decide))
    have hz := dicke_z_moments (by decide : 1 ≤ 3)
    have hx := dicke_transverse_zero (by decide : 1 ≤ 3) .x (Or.inl rfl)
    refine ⟨ρ, hx, ?_, ?_⟩
    · change expect ρ (J .z 3)=1/2
      norm_num [ρ] at hz ⊢
      exact hz.1
    · change expect ρ (J .z 3 * J .z 3) - expect ρ (J .z 3)^2=0
      change expect ρ (J .z 3)=_ ∧ expect ρ (J .z 3 * J .z 3)=_ at hz
      rw [hz.1, hz.2, sub_self]
  · intro ρ hz
    have h := zLower ρ
    unfold V
    rw [hz]
    norm_num at h ⊢
    exact h
#print axioms k3_zero_mean_distortion

end Quensen.Extreme
