import PhysicalExamples

noncomputable section

namespace Physical

open Matrix
open scoped Matrix Kronecker PauliMatrix

-- ZH：实验基序中的单站点绕 Z 四分之一圈，去掉共同的全局相位。
def localQuarterTurn : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 1]

-- ZH：去掉全局相位的单站点四分之一圈是酉算符。
theorem localQuarterTurn_unitary :
    localQuarterTurnᴴ * localQuarterTurn = 1 ∧ localQuarterTurn * localQuarterTurnᴴ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [localQuarterTurn, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

-- ZH：单站点四分之一圈将实验约定中的 X 转为 Y。
theorem localQuarterTurn_x : localQuarterTurn * pauli .x * localQuarterTurnᴴ = pauli .y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localQuarterTurn, pauli, PauliMatrix.pauliMatrix, Matrix.mul_apply,
      Fin.sum_univ_two]

-- ZH：集体四分之一圈是在所有站点施加同一个单站点四分之一圈的张量积。
def quarterTurn : (n : ℕ) → Matrix (Basis n) (Basis n) ℂ
  | 0 => 1
  | n + 1 => localQuarterTurn ⊗ₖ quarterTurn n

-- ZH：集体四分之一圈在任意站点数时都是酉算符。
theorem quarterTurn_unitary (n : ℕ) :
    (quarterTurn n)ᴴ * quarterTurn n = 1 ∧ quarterTurn n * (quarterTurn n)ᴴ = 1 := by
  induction n with
  | zero => simp [quarterTurn]
  | succ n ih =>
      simp only [quarterTurn, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        localQuarterTurn_unitary.1, localQuarterTurn_unitary.2, ih.1, ih.2, Matrix.one_kronecker_one]
      exact ⟨trivial, trivial⟩

-- ZH：集体四分之一圈将全部站点的 X 泡利和变为 Y 泡利和。
theorem quarterTurn_twiceJx (n : ℕ) : quarterTurn n * twiceJ .x n * (quarterTurn n)ᴴ = twiceJ .y n := by
  induction n with
  | zero => simp [quarterTurn, twiceJ]
  | succ n ih =>
      simp only [quarterTurn, twiceJ, Matrix.conjTranspose_kronecker, mul_add, add_mul,
        ← Matrix.mul_kronecker_mul, mul_one, localQuarterTurn_x,
        localQuarterTurn_unitary.2, (quarterTurn_unitary n).2, ih]

-- ZH：集体四分之一圈将 Jₓ 共轭为 Jᵧ。
theorem quarterTurn_Jx (n : ℕ) : quarterTurn n * J .x n * (quarterTurn n)ᴴ = J .y n := by
  simp only [J, Matrix.mul_smul, smul_mul_assoc, quarterTurn_twiceJx]

-- ZH：集体四分之一圈也将 Jₓ² 共轭为 Jᵧ²。
theorem quarterTurn_Jx_sq (n : ℕ) :
    quarterTurn n * (J .x n * J .x n) * (quarterTurn n)ᴴ = J .y n * J .y n := by
  rw [← quarterTurn_Jx n]
  let U := quarterTurn n
  let A := J .x n
  change U * (A * A) * Uᴴ = (U * A * Uᴴ) * (U * A * Uᴴ)
  calc
    _ = U * A * ((Uᴴ * U) * A) * Uᴴ := by rw [(quarterTurn_unitary n).1, one_mul, Matrix.mul_assoc U A A]
    _ = _ := by simp only [Matrix.mul_assoc]

-- ZH：同一真实密度矩阵在集体四分之一圈作用及其共轭下保持不变。
def QuarterTurnSymmetric {n : ℕ} (ρ : MState (Basis n)) : Prop :=
  quarterTurn n * ρ.m * (quarterTurn n)ᴴ = ρ.m

-- ZH：若真实态对绕 Z 四分之一圈不变，则从该态取出的 X 与 Y 二阶矩相等。
theorem transverse_second_eq {n : ℕ} {ρ : MState (Basis n)} (h : QuarterTurnSymmetric ρ) :
    expect ρ (J .x n * J .x n) = expect ρ (J .y n * J .y n) := by
  let U := quarterTurn n
  let A := J .x n * J .x n
  have h' : Uᴴ * ρ.m * U = ρ.m := by
    calc
      _ = Uᴴ * (U * ρ.m * Uᴴ) * U := congrArg (fun m => Uᴴ * m * U) h.symm
      _ = (Uᴴ * U) * ρ.m * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(quarterTurn_unitary n).1, one_mul, mul_one]
  rw [← quarterTurn_Jx_sq]
  change expect ρ A = expect ρ (U * A * Uᴴ)
  unfold expect expectMatrix
  congr 1
  symm
  rw [show ρ.m * (U * A * Uᴴ) = ρ.m * U * A * Uᴴ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc Uᴴ ρ.m U, h']

-- ZH：有四分之一圈对称证据时，可将任一横向单轴的二阶矩加倍，恰好得到 S。
theorem transverse_double {n : ℕ} {ρ : MState (Basis n)} (h : QuarterTurnSymmetric ρ) :
    S ρ = 2 * expect ρ (J .x n * J .x n) ∧ S ρ = 2 * expect ρ (J .y n * J .y n) := by
  have hEq := transverse_second_eq h
  simp only [S, expect_add]
  constructor <;> linarith only [hEq]

-- ZH：任意厄米算符的二阶矩非负。
theorem square_expect_nonneg {i : Type*} [Fintype i] [DecidableEq i] (ρ : MState i)
    {A : Matrix i i ℂ} (hA : A.IsHermitian) : 0 ≤ expect ρ (A * A) := by
  simpa only [hA.eq] using expect_adjoint_mul_nonneg ρ A

-- ZH：缺少横向对称性时，单轴矩仍给 S 的保守下界。严格越过单轴线性界可排除完全可分。
theorem single_axis_excludes {n : ℕ} {ρ : MState (Basis n)} (hn : 1 ≤ n) (a : Axis)
    (ha : a = .x ∨ a = .y)
    (hv : ((n : ℝ) - 1) * V ρ + (n : ℝ) / 2 < expect ρ (J a n * J a n)) : ¬ FullySep ρ := by
  intro hs
  have h28 := sep_bound28 hn hs
  simp only [S, expect_add] at h28
  rcases ha with rfl | rfl
  · linarith only [h28, hv, square_expect_nonneg ρ (J_hermitian .y n)]
  · linarith only [h28, hv, square_expect_nonneg ρ (J_hermitian .x n)]

-- ZH：两粒子同向 X 态可分且不具四分之一圈对称。把 X 二阶矩加倍会误报 E7=1/2。
theorem single_axis_counterexample :
    ∃ ρ : MState (Basis 2), FullySep ρ ∧ ¬ QuarterTurnSymmetric ρ ∧
      expect ρ (J .x 2 * J .x 2) = 1 ∧ expect ρ (J .y 2 * J .y 2) = 1 / 2 ∧
      xi2 ρ = 1 ∧ V ρ / (2 * expect ρ (J .x 2 * J .x 2) - 1) = 1 / 2 := by
  let a := MState.pure (equatorKet 1)
  let ρ := productTwo a a
  have ha : site a = ⟨1, 0, 0⟩ := by simpa [a] using equator_x_site 1 (by norm_num)
  have hx := product_second .x 2 (Fin.cases a fun _ => a)
  have hy := product_second .y 2 (Fin.cases a fun _ => a)
  change expect ρ (twiceJ .x 2 * twiceJ .x 2) = Spin.second Axis.x.proj [site a, site a] at hx
  change expect ρ (twiceJ .y 2 * twiceJ .y 2) = Spin.second Axis.y.proj [site a, site a] at hy
  rw [twiceJ_sq_exp] at hx hy
  norm_num [Spin.second, Spin.mean, Axis.proj, ha] at hx hy
  have hx' : expect ρ (J .x 2 * J .x 2) = 1 := by linarith only [hx]
  have hy' : expect ρ (J .y 2 * J .y 2) = 1 / 2 := by linarith only [hy]
  obtain ⟨hs, _, hV, hxi⟩ := same_x_tight
  refine ⟨ρ, hs, ?_, hx', hy', hxi, ?_⟩
  · intro h
    linarith only [transverse_second_eq h, hx', hy']
  · rw [hx', show V ρ = 1 / 2 from hV]
    norm_num

-- ZH：式（20）的横向归一化量在 N>0 时位于闭区间 [0,1]。
theorem transverse_normalized20 {n : ℕ} (hn : 0 < n) (ρ : MState (Basis n)) :
    let j := (n : ℝ) / 2
    0 ≤ S ρ / (j * (j + 1)) ∧ S ρ / (j * (j + 1)) ≤ 1 := by
  dsimp only
  have hp : (0 : ℝ) < (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) := by positivity
  have hS : 0 ≤ S ρ := by
    simp only [S, expect_add]
    exact add_nonneg (square_expect_nonneg ρ (J_hermitian .x n))
      (square_expect_nonneg ρ (J_hermitian .y n))
  refine ⟨div_nonneg hS hp.le, (div_le_one hp).2 ?_⟩
  have h := physical_rBound ρ
  rw [Quensen.Extreme.rBound_formula] at h
  change S ρ ≤ (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) - ((n % 2 : ℕ) : ℝ) / 4 at h
  linarith only [h, Nat.cast_nonneg (α := ℝ) (n % 2)]

#print axioms transverse_double
#print axioms single_axis_excludes
#print axioms single_axis_counterexample
#print axioms transverse_normalized20

end Physical
