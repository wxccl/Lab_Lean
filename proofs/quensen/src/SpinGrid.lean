import SpinLowerCertificate
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace OriginalSpin

set_option maxHeartbeats 1600000
-- ZH 端点固定为 −k/2 到 k/2。分母 bins 是每个角动量单位内的格数。
def grid (k bins i : ℕ) : Rat := -(k:Rat)/2+(i:Rat)/bins

theorem grid_real (k bins i : ℕ) :
    (grid k bins i : ℝ)= -angle k+(i:ℝ)/bins := by simp [grid,angle,neg_div]

-- ZH 商与下取整为每个合法中心找到覆盖格，最后一个端点也有归属。
theorem grid_cover {k bins : ℕ} (hk : 0<k) (hb : 0<bins)
    {z : ℝ} (h0 : -angle k≤z) (h1 : z≤angle k) :
    ∃ i : Fin (k*bins), (grid k bins i.val : ℝ) ≤ z ∧ z ≤ (grid k bins (i.val+1) : ℝ) := by
  have hb' : (0:ℝ)<bins := by exact_mod_cast hb
  let w := (z+angle k)*(bins:ℝ)
  have hw : 0≤w := mul_nonneg (by linarith) hb'.le
  have hmax : w ≤ ((k*bins : ℕ):ℝ) := by
    push_cast
    unfold w
    apply mul_le_mul_of_nonneg_right _ hb'.le
    unfold angle at *
    linarith
  have hcells : 0<k*bins := Nat.mul_pos hk hb
  by_cases H : w < ((k*bins : ℕ):ℝ)
  · let i := ⌊w⌋₊
    have hi : i < k*bins := (Nat.floor_lt hw).mpr H
    refine ⟨⟨i,hi⟩,?_,?_⟩
    · rw [grid_real]
      have h := (div_le_iff₀ hb').mpr (Nat.floor_le hw)
      change (i:ℝ)/bins ≤ z + angle k at h
      linarith
    · rw [grid_real]
      have h := (lt_div_iff₀ hb').mpr (Nat.lt_succ_floor w)
      change z + angle k < ((i+1 : ℕ):ℝ)/bins at h
      linarith
  · have h := le_antisymm hmax (not_lt.mp H)
    have hbEq : (k*bins-1+1 : ℕ)=k*bins := by omega
    have hlt : k*bins-1<k*bins := by omega
    refine ⟨⟨k*bins-1,hlt⟩,?_,?_⟩
    · rw [grid_real]
      have s : ((k*bins-1 : ℕ):ℝ) ≤ w := by rw [h]; exact_mod_cast Nat.sub_le _ _
      have t := (div_le_iff₀ hb').mpr s
      change ((k*bins-1 : ℕ):ℝ)/bins ≤ z+angle k at t
      linarith
    · rw [grid_real,hbEq]
      have t := (le_div_iff₀ hb').mpr hmax
      change z+angle k ≤ ((k*bins : ℕ):ℝ)/bins at t
      linarith

-- ZH 逐格大小精确为 1/bins，控制中心二次插值的最坏损失。
theorem grid_width (k bins i : ℕ) :
    (grid k bins (i+1):ℝ)-(grid k bins i:ℝ) = 1/(bins:ℝ) := by
  simp only [grid_real, Nat.cast_add,Nat.cast_one]
  rw [add_div]
  ring

-- ZH 全体端点的有理 LDL 证书和完整格覆盖，给出整个连续中心区间的界。
theorem centers_from_grid {k bins : ℕ} (hk : 0<k) (hb : 0<bins)
    (ev slope : Rat)
    (p : ∀ j : Fin (k*bins+1), ∀ b : Fin (k+1),
      0 < pivots (diagQ k (grid k bins j.val) (ev + (1/(bins:Rat))^2/4)) (offQ k slope) b.val)
    (a : SpinBasis k → ℝ) (ha : (∑ i, a i^2)=1)
    (z : ℝ) (h0 : -angle k≤z) (h1 : z≤angle k) :
    (ev:ℝ) ≤ centered k a z-(slope:ℝ)*capacity k a := by
  obtain ⟨i,hi,hj⟩ := grid_cover hk hb h0 h1
  let evUp : Rat := ev + (1/(bins:Rat))^2/4
  have left := centered_endpoint a ha (grid k bins i.val) evUp slope
    (fun b h => p i.castSucc ⟨b,Nat.lt_succ_of_le h⟩)
  have right := centered_endpoint a ha (grid k bins (i.val+1)) evUp slope
    (fun b h => p i.succ ⟨b,Nat.lt_succ_of_le h⟩)
  have E : (evUp:ℝ) = (ev:ℝ)+((grid k bins (i.val+1):ℝ)-(grid k bins i.val:ℝ))^2/4 := by
    rw [grid_width]
    simp [evUp]
  rw [E] at left right
  exact centered_cell a ha hi hj _ left right

#print axioms grid_cover
#print axioms centers_from_grid
end OriginalSpin
