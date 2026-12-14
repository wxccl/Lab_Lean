import Physical
import ExtremeBridge

noncomputable section

namespace Physical

open Matrix
open scoped Matrix ComplexOrder BigOperators

-- ZH：实对角观测量的期望等于各对角值乘密度矩阵的相应对角权重之和。
theorem expect_real_diagonal {i : Type*} [Fintype i] [DecidableEq i] (ρ : MState i) (d : i → ℝ) :
    expect ρ (Matrix.diagonal fun p => (d p : ℂ)) = ∑ p, (ρ.m p p).re * d p := by
  simp [expect, expectMatrix, Matrix.trace, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re]

-- ZH：密度矩阵的计算基对角权重非负。
theorem diagonal_weight_nonneg {i : Type*} [Fintype i] [DecidableEq i] (ρ : MState i) (p : i) :
    0 ≤ (ρ.m p p).re :=
  (Complex.nonneg_iff.mp (ρ.psd.diag_nonneg (i := p))).1

-- ZH：密度矩阵的计算基对角权重之和为一。
theorem diagonal_weight_sum {i : Type*} [Fintype i] [DecidableEq i] (ρ : MState i) :
    ∑ p, (ρ.m p p).re = 1 := by
  simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re ρ.tr'

-- ZH：计算基标签 p 的纵向磁化本征值，允许半整数值。
def magnetization {n : ℕ} (p : Basis n) : ℝ := ((n : ℝ) - 2 * (negativeCount n p : ℝ)) / 2

-- ZH：J_z 的对角元素恰为磁化本征值，所有非对角元素均为零。
theorem J_z_eq_diagonal (n : ℕ) : J .z n = Matrix.diagonal fun p => (magnetization p : ℂ) := by
  rw [J, twiceJ_z_eq_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext p
  simp only [magnetization, Pi.smul_apply, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

-- ZH：J_z² 的对角元素恰为磁化本征值的平方。
theorem J_z_sq_diagonal (n : ℕ) :
    J .z n * J .z n = Matrix.diagonal fun p => ((magnetization p ^ 2 : ℝ) : ℂ) := by
  rw [J_z_eq_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [pow_two, Complex.ofReal_mul]

-- ZH：任意基矢的磁化平方至少为 (N mod 2)/4。
theorem magnetization_sq_lower {n : ℕ} (p : Basis n) :
    ((n % 2 : ℕ) : ℝ) / 4 ≤ magnetization p ^ 2 := by
  have hs : ((n % 2 : ℕ) : ℝ) ≤ (2 * (negativeCount n p : ℝ) - (n : ℝ)) ^ 2 := by
    have h : (((n % 2 : ℕ) : ℤ) : ℝ) ≤
        (((2 * (negativeCount n p : ℤ) - (n : ℤ)) ^ 2 : ℤ) : ℝ) :=
      Int.cast_le.mpr (Quensen.Extreme.magnetization_parity n (negativeCount n p))
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using h
  unfold magnetization
  nlinarith only [hs]

-- ZH：任意密度矩阵的纵向二阶矩至少为 (N mod 2)/4；奇数粒子没有零磁化谱值。
theorem zLower {n : ℕ} (ρ : MState (Basis n)) :
    ((n % 2 : ℕ) : ℝ) / 4 ≤ expect ρ (J .z n * J .z n) := by
  rw [J_z_sq_diagonal, expect_real_diagonal]
  calc
    _ = (∑ p : Basis n, (ρ.m p p).re) * (((n % 2 : ℕ) : ℝ) / 4) := by rw [diagonal_weight_sum, one_mul]
    _ = ∑ p : Basis n, (ρ.m p p).re * (((n % 2 : ℕ) : ℝ) / 4) := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun p _ =>
      mul_le_mul_of_nonneg_left (magnetization_sq_lower p) (diagonal_weight_nonneg ρ p))

-- ZH：任一介于零和 N 的负模式数在计算基中都有对应标签。
theorem negativeCount_exists (n w : ℕ) (hw : w ≤ n) : ∃ p : Basis n, negativeCount n p = w := by
  induction n generalizing w with
  | zero => exact ⟨PUnit.unit, (Nat.eq_zero_of_le_zero hw).symm⟩
  | succ n ih =>
      by_cases h : w ≤ n
      · obtain ⟨p, hp⟩ := ih w h
        exact ⟨((1 : Fin 2), p), by simp [negativeCount, hp]⟩
      · obtain ⟨p, hp⟩ := ih n le_rfl
        exact ⟨((0 : Fin 2), p), by simp [negativeCount, hp]; omega⟩

-- ZH：具有指定负模式数的标签其示性振幅的归一化，给出 Dicke 旋量。
def dicke (n w : ℕ) (hw : w ≤ n) : Ket (Basis n) :=
  Ket.normalize (fun p => if negativeCount n p = w then 1 else 0) (by
    obtain ⟨p, hp⟩ := negativeCount_exists n w hw
    exact ⟨p, by simp [hp]⟩)

-- ZH：Dicke 旋量在负模式数不同的标签上的振幅为零。
theorem dicke_apply_zero {n w : ℕ} (hw : w ≤ n) (p : Basis n) (h : negativeCount n p ≠ w) :
    dicke n w hw p = 0 := by
  simp [dicke, Ket.normalize, Ket.apply, h]

-- ZH：中心磁化标签的磁化平方达到奇偶下界。
theorem magnetization_sq_central {n : ℕ} (p : Basis n) (hp : negativeCount n p = n / 2) :
    magnetization p ^ 2 = ((n % 2 : ℕ) : ℝ) / 4 := by
  have hs : (2 * ((n / 2 : ℕ) : ℝ) - (n : ℝ)) ^ 2 = ((n % 2 : ℕ) : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Quensen.Extreme.central_magnetization n).1
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using h
  simp only [magnetization, hp]
  nlinarith only [hs]

-- ZH：每个 N 的中心 Dicke 密度矩阵真实达到纵向二阶矩下界。
theorem dicke_z_central (n : ℕ) :
    expect (MState.pure (dicke n (n / 2) (Nat.div_le_self n 2))) (J .z n * J .z n) =
      ((n % 2 : ℕ) : ℝ) / 4 := by
  let ψ := dicke n (n / 2) (Nat.div_le_self n 2)
  let ρ := MState.pure ψ
  change expect ρ _ = _
  rw [J_z_sq_diagonal, expect_real_diagonal]
  calc
    _ = ∑ p : Basis n, (ρ.m p p).re * (((n % 2 : ℕ) : ℝ) / 4) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : negativeCount n p = n / 2
      · rw [magnetization_sq_central p hp]
      · have hz : ψ p = 0 := dicke_apply_zero (Nat.div_le_self n 2) p hp
        simp [ρ, MState.pure_apply, hz]
    _ = _ := by rw [← Finset.sum_mul, diagonal_weight_sum, one_mul]

#print axioms zLower
#print axioms dicke_z_central

end Physical
