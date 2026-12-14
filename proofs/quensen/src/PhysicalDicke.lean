import PhysicalExt
import Casimir

noncomputable section

namespace Physical

open Matrix
open scoped Matrix Kronecker PauliMatrix BigOperators

-- ZH：读取计算基标签的指定站点。
def bitAt : (n : ℕ) → Fin n → Basis n → Fin 2
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, p => Fin.cases p.1 (fun j => bitAt n j p.2) i

-- ZH：给计算基标签的指定站点施加单比特映射。
def changeBit (g : Fin 2 → Fin 2) : (n : ℕ) → Fin n → Basis n → Basis n
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, p => Fin.cases (g p.1, p.2) (fun j => (p.1, changeBit g n j p.2)) i

-- ZH：X 和 Y 翻转计算基标签，Z 保持计算基标签。
def axisPerm : Axis → Fin 2 → Fin 2
  | .x | .y => Equiv.swap 0 1
  | .z => id

-- ZH：泡利矩阵在指定输出基标签的非零元素。Y 在负模式行给 i，正模式行给 −i。
def axisCoeff : Axis → Fin 2 → ℂ
  | .x, _ => 1
  | .y, b => if b = 0 then Complex.I else -Complex.I
  | .z, b => if b = 0 then -1 else 1

-- ZH：单站点泡利矩阵每行仅有一个非零元素，其位置和相位都可由基标签得出。
theorem pauli_entry (a : Axis) (r s : Fin 2) :
    pauli a r s = if s = axisPerm a r then axisCoeff a r else 0 := by
  cases a <;> fin_cases r <;> fin_cases s <;>
    simp [pauli, PauliMatrix.pauliMatrix, axisPerm, axisCoeff]

-- ZH：局部泡利矩阵每行仅有一个非零元素，对应改变该站点的计算基标签。
theorem onSite_entry (a : Axis) (n : ℕ) (i : Fin n) (p q : Basis n) :
    onSite a n i p q =
      if q = changeBit (axisPerm a) n i p then axisCoeff a (bitAt n i p) else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rcases p with ⟨b, p⟩
      rcases q with ⟨c, q⟩
      cases i using Fin.cases with
      | zero =>
          rw [onSite_zero, Matrix.kronecker_apply, pauli_entry]
          change (if c = axisPerm a b then axisCoeff a b else 0) *
            (1 : Matrix (Basis n) (Basis n) ℂ) p q =
              if (c, q) = (axisPerm a b, p) then axisCoeff a b else 0
          by_cases hb : c = axisPerm a b <;> by_cases hp : p = q <;>
            simp [Matrix.one_apply, Prod.ext_iff, hb, hp, eq_comm]
      | succ i =>
          rw [onSite_succ, Matrix.kronecker_apply, ih]
          change (1 : Matrix (Fin 2) (Fin 2) ℂ) b c *
            (if q = changeBit (axisPerm a) n i p then axisCoeff a (bitAt n i p) else 0) =
              if (c, q) = (b, changeBit (axisPerm a) n i p) then axisCoeff a (bitAt n i p) else 0
          by_cases hb : b = c <;> by_cases hp : q = changeBit (axisPerm a) n i p <;>
            simp [Matrix.one_apply, Prod.ext_iff, hb, hp, eq_comm]

-- ZH：局部泡利对振幅的作用是读取变换后的标签再乘上述相位。
theorem onSite_mulVec (a : Axis) (n : ℕ) (i : Fin n) (v : Basis n → ℂ) (p : Basis n) :
    (onSite a n i *ᵥ v) p = axisCoeff a (bitAt n i p) * v (changeBit (axisPerm a) n i p) := by
  simp [Matrix.mulVec, dotProduct, onSite_entry, ite_mul]

-- ZH：站点映射为恒等时计算基标签保持原样。
theorem changeBit_id (n : ℕ) (i : Fin n) (p : Basis n) : changeBit id n i p = p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rcases p with ⟨b, p⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
          change (b, changeBit id n i p) = (b, p)
          rw [ih]

-- ZH：改变某站点时，其余任一站点的计算基取值保持不变。
theorem bitAt_changeBit_other (g : Fin 2 → Fin 2) (n : ℕ) (i j : Fin n) (h : i ≠ j) (p : Basis n) :
    bitAt n j (changeBit g n i p) = bitAt n j p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rcases p with ⟨b, p⟩
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (h rfl).elim
      · rfl
      · rfl
      · rename_i i j
        exact ih i j (fun hh => h (congrArg Fin.succ hh)) p

-- ZH：翻转一个站点使负模式数增减一，符号取决于该站点原来的模式。
theorem negativeCount_flip (n : ℕ) (i : Fin n) (p : Basis n) :
    (negativeCount n (changeBit (Equiv.swap 0 1) n i p) : ℤ) =
      (negativeCount n p : ℤ) + (if bitAt n i p = 0 then -1 else 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rcases p with ⟨b, p⟩
      cases i using Fin.cases with
      | zero =>
          change ((if Equiv.swap (0 : Fin 2) 1 b = 0 then 1 else 0) + negativeCount n p : ℕ) =
            (((if b = 0 then 1 else 0) + negativeCount n p : ℕ) : ℤ) + (if b = 0 then -1 else 1)
          fin_cases b <;> simp [add_comm]
      | succ i =>
          change ((if b = 0 then 1 else 0) + negativeCount n (changeBit (Equiv.swap 0 1) n i p) : ℕ) =
            (((if b = 0 then 1 else 0) + negativeCount n p : ℕ) : ℤ) + (if bitAt n i p = 0 then -1 else 1)
          push_cast
          rw [ih]
          ring

-- ZH：两站点模式不同时，将两者同时翻转不改变总负模式数。
theorem negativeCount_flip_pair {n : ℕ} {i j : Fin n} (h : i ≠ j) (p : Basis n)
    (hp : bitAt n i p ≠ bitAt n j p) :
    negativeCount n (changeBit (Equiv.swap 0 1) n j (changeBit (Equiv.swap 0 1) n i p)) =
      negativeCount n p := by
  have h₁ := negativeCount_flip n i p
  have h₂ := negativeCount_flip n j (changeBit (Equiv.swap 0 1) n i p)
  rw [bitAt_changeBit_other _ n i j h, h₁] at h₂
  have hd : (if bitAt n i p = 0 then (-1 : ℤ) else 1) +
      (if bitAt n j p = 0 then (-1 : ℤ) else 1) = 0 := by
    generalize ei : bitAt n i p = b at hp ⊢
    generalize ej : bitAt n j p = c at hp ⊢
    fin_cases b <;> fin_cases c <;> simp_all
  omega

-- ZH：Dicke 旋量的振幅只取决于计算基标签的负模式数。
theorem dicke_apply_eq_of_count {n w : ℕ} (hw : w ≤ n) (p q : Basis n)
    (h : negativeCount n p = negativeCount n q) : dicke n w hw p = dicke n w hw q := by
  simp [dicke, Ket.normalize, Ket.apply, h]

-- ZH：任意一对不同站点的 XX+YY+ZZ 在 Dicke 旋量上的本征值为一。
theorem dicke_pair_eigen {n w : ℕ} (hw : w ≤ n) {i j : Fin n} (h : i ≠ j) :
    (Collective.corr .x i j + Collective.corr .y i j + Collective.corr .z i j) *ᵥ
      (fun p => dicke n w hw p) = fun p => dicke n w hw p := by
  funext p
  let ψ := dicke n w hw
  simp only [Collective.corr, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    Pi.add_apply, onSite_mulVec, axisPerm, changeBit_id,
    bitAt_changeBit_other _ n i j h]
  let q := changeBit (Equiv.swap (0 : Fin 2) 1) n j (changeBit (Equiv.swap 0 1) n i p)
  change axisCoeff .x (bitAt n i p) * (axisCoeff .x (bitAt n j p) * ψ q) +
      axisCoeff .y (bitAt n i p) * (axisCoeff .y (bitAt n j p) * ψ q) +
        axisCoeff .z (bitAt n i p) * (axisCoeff .z (bitAt n j p) * ψ p) = ψ p
  by_cases hp : bitAt n i p = bitAt n j p
  · rw [hp]
    generalize hb : bitAt n j p = b
    fin_cases b <;> simp [axisCoeff, ← mul_assoc, Complex.I_mul_I]
  · have hq : ψ q = ψ p := dicke_apply_eq_of_count hw _ _ (negativeCount_flip_pair h p hp)
    rw [hq]
    generalize hb : bitAt n i p = b at hp ⊢
    generalize hc : bitAt n j p = c at hp ⊢
    fin_cases b <;> fin_cases c <;> simp_all [axisCoeff, ← mul_assoc, Complex.I_mul_I]

-- ZH：某归一旋量是算符的本征态时，其纯密度矩阵期望等于本征值的实部。
theorem expect_pure_eigen {i : Type*} [Fintype i] [DecidableEq i] (ψ : Ket i)
    (A : Matrix i i ℂ) (c : ℂ) (h : A *ᵥ (fun p => ψ p) = fun p => c * ψ p) :
    expect (MState.pure ψ) A = c.re := by
  have hm : A * (MState.pure ψ).m = c • (MState.pure ψ).m := by
    ext r s
    simp only [Matrix.mul_apply, MState.pure_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      ← Finset.sum_mul]
    change (A *ᵥ (fun p => ψ p)) r * star (ψ s) = (c * ψ r) * star (ψ s)
    rw [h]
  unfold expect expectMatrix
  rw [Matrix.trace_mul_comm, hm, Matrix.trace_smul, MState.tr', smul_eq_mul, mul_one]

-- ZH：纯态期望可写成算符作用后的振幅乘原振幅共轭，再对计算基求和。
theorem expect_pure_mulVec {i : Type*} [Fintype i] [DecidableEq i] (ψ : Ket i) (A : Matrix i i ℂ) :
    expect (MState.pure ψ) A = (∑ p : i, (A *ᵥ (fun q => ψ q)) p * star (ψ p)).re := by
  unfold expect expectMatrix
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
    ← mul_assoc, ← Finset.sum_mul, Matrix.mulVec, dotProduct]
  rfl

-- ZH：每个横向单站点算符改变负模式数，所以在指定负模式数的 Dicke 态上期望为零。
theorem dicke_site_transverse_zero {n w : ℕ} (hw : w ≤ n) (a : Axis) (ha : a = .x ∨ a = .y)
    (i : Fin n) : expect (MState.pure (dicke n w hw)) (onSite a n i) = 0 := by
  have hPerm : axisPerm a = Equiv.swap 0 1 := by rcases ha with rfl | rfl <;> rfl
  rw [expect_pure_mulVec]
  have hs : ∑ p : Basis n, (onSite a n i *ᵥ (fun q => dicke n w hw q)) p *
      star (dicke n w hw p) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : negativeCount n p = w
    · have hflip := negativeCount_flip n i p
      have hdiff : negativeCount n (changeBit (Equiv.swap 0 1) n i p) ≠ w := by
        intro he
        rw [he, hp] at hflip
        split at hflip <;> omega
      rw [onSite_mulVec, hPerm, dicke_apply_zero hw _ hdiff, mul_zero, zero_mul]
    · rw [dicke_apply_zero hw p hp, star_zero, mul_zero]
  rw [hs, Complex.zero_re]

-- ZH：Dicke 态的两条横向集体自旋均值均为零。
theorem dicke_transverse_zero {n w : ℕ} (hw : w ≤ n) (a : Axis) (ha : a = .x ∨ a = .y) :
    expect (MState.pure (dicke n w hw)) (J a n) = 0 := by
  let ρ := MState.pure (dicke n w hw)
  have h : expect ρ (twiceJ a n) = 0 := by
    rw [twiceJ_eq_sum]
    change Gram.ev ρ.m (∑ i : Fin n, onSite a n i) = 0
    rw [Collective.ev_sum]
    exact Finset.sum_eq_zero (fun i _ => dicke_site_transverse_zero hw a ha i)
  rw [twiceJ_exp] at h
  linarith only [h]

-- ZH：指定负模式数的 Dicke 旋量是 J_z 的本征态；本征值为 (N−2w)/2。
theorem dicke_z_eigen {n w : ℕ} (hw : w ≤ n) :
    J .z n *ᵥ (fun p => dicke n w hw p) =
      fun p => ((((n : ℝ) - 2 * (w : ℝ)) / 2 : ℝ) : ℂ) * dicke n w hw p := by
  rw [J_z_eq_diagonal]
  funext p
  rw [Matrix.mulVec_diagonal]
  by_cases hp : negativeCount n p = w
  · simp [magnetization, hp]
  · simp [dicke_apply_zero hw p hp]

-- ZH：指定负模式数的 Dicke 态的 J_z 均值是对应磁化值，二阶矩是其平方。
theorem dicke_z_moments {n w : ℕ} (hw : w ≤ n) :
    let ρ := MState.pure (dicke n w hw)
    let z := ((n : ℝ) - 2 * (w : ℝ)) / 2
    expect ρ (J .z n) = z ∧ expect ρ (J .z n * J .z n) = z ^ 2 := by
  dsimp only
  let z := ((n : ℝ) - 2 * (w : ℝ)) / 2
  change expect (MState.pure (dicke n w hw)) (J .z n) = z ∧
    expect (MState.pure (dicke n w hw)) (J .z n * J .z n) = z ^ 2
  constructor
  · simpa using expect_pure_eigen (dicke n w hw) (J .z n) (z : ℂ) (dicke_z_eigen hw)
  · have hSq : (J .z n * J .z n) *ᵥ (fun p => dicke n w hw p) =
        fun p => ((z ^ 2 : ℝ) : ℂ) * dicke n w hw p := by
      rw [← Matrix.mulVec_mulVec, dicke_z_eigen hw]
      change J .z n *ᵥ ((z : ℂ) • (fun p => dicke n w hw p)) = _
      rw [Matrix.mulVec_smul, dicke_z_eigen hw]
      ext p
      simp [z, pow_two, ← mul_assoc]
    simpa only [Complex.ofReal_re] using
      expect_pure_eigen (dicke n w hw) (J .z n * J .z n) (z ^ 2 : ℝ) hSq

-- ZH：Dicke 态上，三轴两站点相关和为一，三个同站点自相关的和为三。
theorem dicke_corr_sum {n w : ℕ} (hw : w ≤ n) (i j : Fin n) :
    Gram.ev (MState.pure (dicke n w hw)).m (Collective.corr .x i j) +
      Gram.ev (MState.pure (dicke n w hw)).m (Collective.corr .y i j) +
      Gram.ev (MState.pure (dicke n w hw)).m (Collective.corr .z i j) = 1 + if i = j then 2 else 0 := by
  by_cases h : i = j
  · subst j
    simp [Collective.corr, Collective.siteSq, Gram.ev]
    norm_num
  · have hEigen := dicke_pair_eigen hw h
    have he := expect_pure_eigen (dicke n w hw) _ 1 (by simpa using hEigen)
    simp only [expect_add, Complex.one_re] at he
    simpa only [expect, expectMatrix, Gram.ev, h, ite_false, add_zero] using he

-- ZH：Dicke 密度矩阵的三轴二阶矩之和达到最大总自旋的 Casimir 值乘四。
theorem dicke_casimir {n w : ℕ} (hw : w ≤ n) :
    Gram.ev (MState.pure (dicke n w hw)).m (twiceJ .x n * twiceJ .x n) +
      Gram.ev (MState.pure (dicke n w hw)).m (twiceJ .y n * twiceJ .y n) +
      Gram.ev (MState.pure (dicke n w hw)).m (twiceJ .z n * twiceJ .z n) = (n : ℝ) * (n + 2) := by
  simp only [Collective.ev_sq_sum, ← Finset.sum_add_distrib, dicke_corr_sum]
  simp [Finset.sum_add_distrib, mul_add]

-- ZH：每个 N 的中心 Dicke 态真实达到式 (25) 的横向上界 R(N)。
theorem dicke_attains_R (n : ℕ) :
    S (MState.pure (dicke n (n / 2) (Nat.div_le_self n 2))) = (Quensen.Extreme.rBound n : ℝ) := by
  let ρ := MState.pure (dicke n (n / 2) (Nat.div_le_self n 2))
  have hc := dicke_casimir (Nat.div_le_self n 2)
  change expect ρ (twiceJ .x n * twiceJ .x n) + expect ρ (twiceJ .y n * twiceJ .y n) +
      expect ρ (twiceJ .z n * twiceJ .z n) = (n : ℝ) * (n + 2) at hc
  have hz : expect ρ (J .z n * J .z n) = ((n % 2 : ℕ) : ℝ) / 4 := dicke_z_central n
  rw [Quensen.Extreme.rBound_formula]
  change S ρ = ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - ((n % 2 : ℕ) : ℝ) / 4
  simp only [twiceJ_sq_exp, hz] at hc
  simp only [S, expect_add]
  nlinarith only [hc]

-- ZH：任意真实 N 站点密度矩阵的横向二阶矩至多为 R(N)。
theorem physical_rBound {n : ℕ} (ρ : MState (Basis n)) :
    S ρ ≤ (Quensen.Extreme.rBound n : ℝ) := by
  have hc := Collective.casimir ρ.psd ρ.tr'
  change expect ρ (twiceJ .x n * twiceJ .x n) + expect ρ (twiceJ .y n * twiceJ .y n) +
      expect ρ (twiceJ .z n * twiceJ .z n) ≤ (n : ℝ) * (n + 2) at hc
  have hz := zLower ρ
  rw [Quensen.Extreme.rBound_formula]
  change S ρ ≤ ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - ((n % 2 : ℕ) : ℝ) / 4
  simp only [twiceJ_sq_exp] at hc
  simp only [S, expect_add]
  linarith only [hc, hz]

-- ZH：对任一磁化格达到最小磁化平方的 Dicke 态，横向二阶矩均取 R(N)；允许两种中心磁化符号。
theorem dicke_attains_R_of_center {n w : ℕ} (hw : w ≤ n)
    (hc : (((n : ℝ) - 2 * (w : ℝ)) / 2) ^ 2 = ((n % 2 : ℕ) : ℝ) / 4) :
    S (MState.pure (dicke n w hw)) = (Quensen.Extreme.rBound n : ℝ) := by
  let ρ := MState.pure (dicke n w hw)
  have h := dicke_casimir hw
  change expect ρ (twiceJ .x n * twiceJ .x n) + expect ρ (twiceJ .y n * twiceJ .y n) +
      expect ρ (twiceJ .z n * twiceJ .z n) = (n : ℝ) * (n + 2) at h
  have hz : expect ρ (J .z n * J .z n) = ((n % 2 : ℕ) : ℝ) / 4 := (dicke_z_moments hw).2.trans hc
  rw [Quensen.Extreme.rBound_formula]
  change S ρ = ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - ((n % 2 : ℕ) : ℝ) / 4
  simp only [twiceJ_sq_exp, hz] at h
  simp only [S, expect_add]
  nlinarith only [h]

#print axioms dicke_attains_R
#print axioms physical_rBound

end Physical
