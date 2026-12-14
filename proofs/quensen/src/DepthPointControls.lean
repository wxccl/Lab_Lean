import SpinGrid
import OriginalSpinDomain

noncomputable section
namespace Quensen.DepthPoint
open OriginalSpin Quensen.Extreme
set_option maxHeartbeats 1600000

def eEight : Rat := -1/5
def sEight : Rat := 3/20
def eNine : Rat := -1/12
def sNine : Rat := 1/12

-- ZH 对自旋四和自旋九半各自覆盖整个中心范围，特意包含半整数与非零均值。
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pivotsEight : ∀ i : Fin 65, ∀ j : Fin 9,
    0 < pivots (diagQ 8 (grid 8 8 i.val) (eEight+(1/8)^2/4)) (offQ 8 sEight) j.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pivotsNine : ∀ i : Fin 145, ∀ j : Fin 10,
    0 < pivots (diagQ 9 (grid 9 16 i.val) (eNine+(1/16)^2/4)) (offQ 9 sNine) j.val := by
  decide +kernel

-- ZH 同一十二粒子复算点，取 k=8 的式（22）原右端严格超过样本方差。
-- 本声明比较原函数的两侧值，不提供式（22）在任意混态成立的额外前提。
theorem eq22_k8_point :
    u22 12 8 (607/18 : ℝ) = 67/216 ∧
    (27/406 : ℝ) < 6 * G 8 (u22 12 8 (607/18 : ℝ)) := by
  have hu : u22 12 8 (607/18 : ℝ) = 67/216 := by norm_num [u22,spinLength]
  refine ⟨hu,?_⟩
  rw [hu,G]
  let x := Real.sqrt (67/216)
  have h0 : 0≤x := Real.sqrt_nonneg _
  have h1 : x≤1 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hx : (1/2:ℝ)≤x := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hC := centers_from_grid (k := 8) (bins := 8) (by decide) (by decide) eEight sEight pivotsEight
  have h := F_lower_from_centers (k:=8) (x:=x) (by decide) h0 (by norm_num [sEight])
    (values_nonempty h0 h1) hC
  rw [show angle 8 = 4 by norm_num [angle],
    show (sEight:ℝ) = 3/20 by norm_num [sEight], show (eEight:ℝ) = -1/5 by norm_num [eEight]] at h
  change (27/406 : ℝ) < 6 * F 8 x
  linarith only [hx,h]

-- ZH 同一复算点，取半整数自旋 k=9 时的式（23）原右端也严格超过样本方差。
theorem eq23_k9_point :
    u23 12 9 (607/18 : ℝ) = 103/648 ∧
    (27/406 : ℝ) < 6 * G 9 (u23 12 9 (607/18 : ℝ)) := by
  have hX : x4 12 9 = 112 := by decide +kernel
  have hu : u23 12 9 (607/18 : ℝ) = 103/648 := by norm_num [u23,xBound,spinLength,hX]
  refine ⟨hu,?_⟩
  rw [hu,G]
  let x := Real.sqrt (103/648)
  have h0 : 0≤x := Real.sqrt_nonneg _
  have h1 : x≤1 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hx : (7/18:ℝ)≤x := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hC := centers_from_grid (k := 9) (bins := 16) (by decide) (by decide) eNine sNine pivotsNine
  have h := F_lower_from_centers (k:=9) (x:=x) (by decide) h0 (by norm_num [sNine])
    (values_nonempty h0 h1) hC
  rw [show angle 9 = 9/2 by norm_num [angle],
    show (sNine:ℝ) = 1/12 by norm_num [sNine], show (eNine:ℝ) = -1/12 by norm_num [eNine]] at h
  change (27/406 : ℝ) < 6 * F 9 x
  linarith only [hx,h]

#print axioms eq22_k8_point
#print axioms eq23_k9_point
end Quensen.DepthPoint
