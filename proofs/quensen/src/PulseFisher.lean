import PulseStatistics

namespace PulseFisher
open Physical Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1800000

-- ZH 对任意归一纯态及同维算符，密度矩阵迹期望等于态向量内积的实部。
theorem pureVectorExpect {α : Type*} [Fintype α] [DecidableEq α] (ψ : Ket α) (A : Matrix α α ℂ) :
    expect (MState.pure ψ) A = (∑ p, (A *ᵥ (fun q => ψ q)) p * star (ψ p)).re := by
  unfold expect expectMatrix
  rw [Matrix.trace_mul_comm]
  have point (p : α) : (A * (MState.pure ψ).m) p p =
      (A *ᵥ (fun q => ψ q)) p * star (ψ p) := by
    simp only [Matrix.mul_apply, MState.pure_apply, ← mul_assoc, ← Finset.sum_mul]
    rfl
  simp only [Matrix.trace, Matrix.diag_apply, point]

-- ZH 对任意合法 Dicke 激发数和任意两站点，XX 与 YY 的二点期望相同。同模式翻转的结果离开固定计数支持，异模式翻转的相位相乘为一。
theorem dickePairXY {n w : ℕ} (hw : w ≤ n) (i j : Fin n) :
    expect (MState.pure (dicke n w hw)) (Collective.corr .x i j) =
      expect (MState.pure (dicke n w hw)) (Collective.corr .y i j) := by
  by_cases h : i = j
  · subst j
    simp [Collective.corr, Collective.siteSq]
  let ψ := dicke n w hw
  rw [pureVectorExpect, pureVectorExpect]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : negativeCount n p = w
  · simp only [Collective.corr, ← Matrix.mulVec_mulVec, onSite_mulVec, axisPerm,
      bitAt_changeBit_other _ n i j h]
    let q := changeBit (Equiv.swap 0 1) n j (changeBit (Equiv.swap 0 1) n i p)
    change (axisCoeff .x (bitAt n i p) * (axisCoeff .x (bitAt n j p) * ψ q)) * star (ψ p) =
      (axisCoeff .y (bitAt n i p) * (axisCoeff .y (bitAt n j p) * ψ q)) * star (ψ p)
    by_cases hs : bitAt n i p = bitAt n j p
    · have hq : negativeCount n q ≠ w := by
        intro hq
        have h₁ := negativeCount_flip n i p
        have h₂ := negativeCount_flip n j (changeBit (Equiv.swap 0 1) n i p)
        rw [bitAt_changeBit_other _ n i j h, h₁, ← hs] at h₂
        change (negativeCount n q : ℤ) = _ at h₂
        rw [hq, hp] at h₂
        split at h₂ <;> omega
      rw [show ψ q = 0 from dicke_apply_zero hw _ hq]
      simp
    · generalize hi : bitAt n i p = b at hs ⊢
      generalize hj : bitAt n j p = c at hs ⊢
      fin_cases b <;> fin_cases c <;> simp_all [axisCoeff, ← mul_assoc, Complex.I_mul_I]
  · rw [dicke_apply_zero hw p hp]
    simp

-- ZH 对任意合法 Dicke 激发数，其两个横向集体自旋二阶矩完全相同。
theorem dickeSecondXY {n w : ℕ} (hw : w ≤ n) :
    expect (MState.pure (dicke n w hw)) (J .x n * J .x n) =
      expect (MState.pure (dicke n w hw)) (J .y n * J .y n) := by
  let ρ := MState.pure (dicke n w hw)
  have c : Gram.ev ρ.m (twiceJ .x n * twiceJ .x n) =
      Gram.ev ρ.m (twiceJ .y n * twiceJ .y n) := by
    simp only [Collective.ev_sq_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => dickePairXY hw i j
  change expect ρ (twiceJ .x n * twiceJ .x n) = expect ρ (twiceJ .y n * twiceJ .y n) at c
  simp only [twiceJ_sq_exp] at c
  linarith

-- ZH 对任意合法 Dicke 激发数，横向 y 生成元的期望为零，因为每个泡利 Y 项都会把固定计数旋量送到其他计数。
theorem dickeFirstY {n w : ℕ} (hw : w ≤ n) :
    expect (MState.pure (dicke n w hw)) (J .y n) = 0 := by
  let ψ := dicke n w hw
  let ρ := MState.pure ψ
  have hz (i : Fin n) : expect ρ (onSite .y n i) = 0 := by
    rw [pureVectorExpect]
    have term (p : Basis n) : ((onSite .y n i *ᵥ (fun q => ψ q)) p) * star (ψ p) = 0 := by
      by_cases hp : negativeCount n p = w
      · rw [onSite_mulVec]
        let q := changeBit (Equiv.swap 0 1) n i p
        have hn : negativeCount n q ≠ w := by
          intro hq
          have h := negativeCount_flip n i p
          change (negativeCount n q : ℤ) = _ at h
          rw [hq,hp] at h
          split at h <;> omega
        change (axisCoeff .y (bitAt n i p) * ψ q) * star (ψ p) = 0
        rw [show ψ q = 0 from dicke_apply_zero hw _ hn]
        simp
      · rw [show ψ p = 0 from dicke_apply_zero hw _ hp]
        simp
    simp only [term, Finset.sum_const_zero, Complex.zero_re]
  change expect ρ (J .y n) = 0
  rw [J, expect_smul, twiceJ_eq_sum]
  have sum0 : Gram.ev ρ.m (∑ i, onSite .y n i) = 0 := by
    rw [Collective.ev_sum]
    exact Finset.sum_eq_zero fun i _ => hz i
  change expect ρ (∑ i, onSite .y n i) = 0 at sum0
  rw [sum0, mul_zero]

def generatorInformation {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : MState α) (A : Matrix α α ℂ) : ℝ :=
  4 * (expect ρ (A*A) - expect ρ A^2)

-- ZH 对任意偶数粒子数，理想中心 Dicke 态的 y 生成元方差乘四恰等于两倍 S，亦即 E8 的 N²/2+N。
theorem dickeGeneratorE8 (N : ℕ) (he : Even N) :
    generatorInformation (MState.pure (dicke N (N/2) (Nat.div_le_self N 2))) (J .y N) =
      (N : ℝ)^2/2+N := by
  rw [← PulseStatistics.dickeIdeal8 N he]
  unfold generatorInformation
  simp only [dickeFirstY, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, S, expect_add,
    dickeSecondXY (Nat.div_le_self N 2)]
  ring

-- ZH 对任意固定粒子数密度矩阵，若横向两个二阶矩相等，则 y 生成元方差乘四不超过 E8 的理想 N²/2+N。
theorem symmetricGeneratorUpper {N : ℕ} (ρ : MState (Basis N))
    (hxy : expect ρ (J .x N*J .x N) = expect ρ (J .y N*J .y N)) :
    generatorInformation ρ (J .y N) ≤ (N : ℝ)^2/2+N := by
  have hb := physical_rBound ρ
  rw [Quensen.Extreme.rBound_formula] at hb
  have hr : 0 ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold generatorInformation
  simp only [S, expect_add, hxy, Quensen.Extreme.spinLength] at hb
  nlinarith only [hb, hr, sq_nonneg (expect ρ (J .y N))]

#print axioms pureVectorExpect
#print axioms dickePairXY
#print axioms dickeSecondXY
#print axioms dickeFirstY
#print axioms dickeGeneratorE8
#print axioms symmetricGeneratorUpper
end
end PulseFisher
