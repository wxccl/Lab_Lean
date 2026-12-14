import Support
import PhysicalExamples
import Readout
import PulseStatistics
noncomputable section
open Physical Matrix Quensen.Extreme
namespace Evidence
set_option maxHeartbeats 2000000

-- ZH 从四个同向正 x 单体的真实直积态推出 S=5、V=1，两个式子的定义域都合法，但式（22）给 2/3、式（28）给 1。
theorem counterT048 :
    ∃ ρ : MState (Basis 4), FullySep ρ ∧ S ρ = 5 ∧ V ρ = 1 ∧
    0 ≤ u22 4 1 (S ρ) ∧ u22 4 1 (S ρ) ≤ 1 ∧
    spinLength 4 * (u22 4 1 (S ρ)/2) = (2:ℝ)/3 ∧ D ρ / (4-1) = 1 := by
  let a := MState.pure (equatorKet 1)
  let f : Fin 4 → MState (Fin 2) := fun _ => a
  let ρ := product 4 f
  have ha : site a = ⟨1,0,0⟩ := by simpa [a] using equator_x_site 1 (by norm_num)
  have rx := product_second .x 4 f
  have ry := product_second .y 4 f
  have rz := product_second .z 4 f
  have rm := product_mean .z 4 f
  rw [twiceJ_sq_exp] at rx ry rz
  rw [twiceJ_exp] at rm
  have ls : sites 4 f = [site a,site a,site a,site a] := rfl
  simp only [ls,ha,Axis.proj,Spin.second,Spin.mean] at rx ry rz rm
  have hS : S ρ = 5 := by rw [S,expect_add]; unfold ρ;linarith
  have hV : V ρ = 1 := by rw [V];unfold ρ;nlinarith
  refine ⟨ρ,product_isFullySep _ _,hS,hV,?_⟩
  rw [D,hS,k1_eq22_formula (by decide : 1 < 4)]
  norm_num [u22,spinLength]

-- ZH 对 N=12 的点估计统一在实数域核对。式（22）根号负，式（23）合法，保守线低于方差，不能用这条线排除深度十。
theorem point12 :
    let S : ℝ := 607/18
    let V : ℝ := 27/406
    let P : ℝ := 25/29
    (11*V/(S-6)=2673/101297) ∧ S+10*P-42 = 179/522 ∧
    S+11*P/2-42 = -923/261 ∧ u22 12 10 S = -41/108 ∧
    (xBound 12 10:ℝ) = 32 ∧ u23 12 10 S = 31/648 ∧
    6*tangent 5 (31/648) (u23 12 10 S) = 93/7466 ∧ (93:ℝ)/7466 < V := by
  have h : x4 12 10 = 128 := by decide +kernel
  norm_num [u22,u23,xBound,h,spinLength,tangent,tangentA,tangentB]

-- ZH 两场景的有限样本矩只有在确实对应同一态，且能得到正确 S 时，才给出这些条件性量子结论。
theorem conditional12 {n : ℕ} (hn : n = 12) {ρ : MState (Basis n)}
    (hs : S ρ = 607/18) (hv : V ρ = 27/406) (hp : |expect ρ (parity .z n)| = 25/29) :
    0 < D ρ ∧ xi2 ρ = 2673/101297 ∧ ¬ FullySep ρ ∧ ¬ Register.KP 10 ρ := by
  have hn' : (n:ℝ) = 12 := by exact_mod_cast hn
  have hd : 0 < D ρ := by rw [D,hs,hn']; norm_num
  have hξ : xi2 ρ = 2673/101297 := by rw [xi2,D,hs,hv,hn']; norm_num
  exact ⟨hd,hξ,squeezed_not_fullySep (by omega) hd (by rw [hξ];norm_num), Register.depth12 hn hs hp⟩

end Evidence
