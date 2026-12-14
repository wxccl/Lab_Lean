import SpinGrid
import DepthTenWitness

noncomputable section
namespace Quensen.DepthTen
open OriginalSpin
set_option maxHeartbeats 1800000

def slope10 : Rat := 3/80
def energy10 : Rat := -21/1000
def paddedEnergy10 : Rat := energy10 + (1/32)^2/4

-- ZH 321 个有理端点，每个端点检查 11 个三对角 LDL 主元。Lean 内核复算每个严格正号。
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem allPivots10 : ∀ j : Fin 321, ∀ b : Fin 11,
    0 < pivots (diagQ 10 (grid 10 32 j.val) paddedEnergy10) (offQ 10 slope10) b.val := by
  decide +kernel

-- ZH 对任意归一振幅，覆盖完整中心区间 [−5,5]。无需假定极值态纵向均值为零。
theorem centerCertificate10 (a : SpinBasis 10 → ℝ) (ha : (∑ i, a i^2)=1)
    (z : ℝ) (h0 : -angle 10≤z) (h1 : z≤angle 10) :
    (energy10:ℝ) ≤ centered 10 a z-(slope10:ℝ)*capacity 10 a := by
  exact centers_from_grid (by decide) (by decide : 0<32) energy10 slope10 allPivots10 a ha z h0 h1

-- ZH 给定公开计数重构的 u23，在真实极小化约束域内至少有一个物理态。
theorem point_feasible : (values 10 (Real.sqrt (31/648))).Nonempty := by
  obtain ⟨ψ,hx,_⟩ := spinFive_witness_closed
  refine ⟨zVar (MState.pure ψ) / angle 10,MState.pure ψ,?_,rfl⟩
  rw [xMean,← jx_eq_original,show angle 10 = 5 by norm_num [angle]]
  exact hx

-- ZH 论文原式（23）的右侧在这个点严格由双侧有理区间夹住。近似没有更换原函数。
theorem eq23_interval :
    (3/125 : ℝ) ≤ 6 * G 10 (Quensen.Extreme.u23 12 10 (607/18 : ℝ)) ∧
       6 * G 10 (Quensen.Extreme.u23 12 10 (607/18 : ℝ)) ≤ (49/2000 : ℝ) := by
  have H := F_lower_from_centers (k:=10) (x:=Real.sqrt (31/648))
    (slope:= (slope10:ℝ)) (ev:=(energy10:ℝ)) (by decide)
    (Real.sqrt_nonneg _) (by norm_num [slope10]) point_feasible centerCertificate10
  have hL : (82/75:ℝ) ≤ 5 * Real.sqrt (31/648) := by
    have hh : (82/375:ℝ) ≤ Real.sqrt (31/648) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have hU : (1151/1200:ℝ) ≤ Real.sqrt (1789/1944) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  constructor
  · rw [G,eq23_argument]
    rw [show angle 10 = 5 by norm_num [angle],
        show (slope10:ℝ) = 3/80 by norm_num [slope10],
        show (energy10:ℝ) = -21/1000 by norm_num [energy10]] at H
    linarith only [H,hL]
  · have h := eq23_closed_upper
    unfold G
    linarith only [h,hU]

-- ZH 同一数值输入的实际方差大于经独立上下界包围的原式阈值，不能排除块上限十。
theorem eq23_separation_margin :
    (17053/406000 : ℝ) ≤ 27/406 - 6 * G 10 (Quensen.Extreme.u23 12 10 (607/18 : ℝ)) := by
  linarith [eq23_interval.2]

-- ZH 对同一组计数，式（22）根号输入严格为负，实数库的负根约定不改变论文定义域。
theorem eq22_outside_domain :
    Quensen.Extreme.u22 12 10 (607/18 : ℝ) = -41/108 ∧
      Quensen.Extreme.u22 12 10 (607/18 : ℝ) < 0 := by
  norm_num [Quensen.Extreme.u22,Quensen.Extreme.spinLength]

#print axioms allPivots10
#print axioms eq23_interval
#print axioms eq23_separation_margin
end Quensen.DepthTen
