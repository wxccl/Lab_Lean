import PhysicalCore
import Spin
import QuantumInfo.States.Mixed.MState
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace Physical

open Matrix
open scoped Matrix Kronecker ComplexOrder PauliMatrix BigOperators
section Expectation

variable {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

-- ZH：对矩阵做迹配对后取实部，便于在密度矩阵的凸包上论证。
def expectMatrix (m A : Matrix i i ℂ) : ℝ := (Matrix.trace (m * A)).re

-- ZH：对密度矩阵 ρ，期望值定义为 Tr(ρA) 的实部。
def expect (ρ : MState i) (A : Matrix i i ℂ) : ℝ := expectMatrix ρ.m A

-- ZH：厄米矩阵 ρ 与 A 的迹配对为实数，由共轭转置和迹循环性得到。
omit [DecidableEq i] in
theorem trace_real {m A : Matrix i i ℂ} (hm : m.IsHermitian) (hA : A.IsHermitian) :
    ((Matrix.trace (m * A)).re : ℂ) = Matrix.trace (m * A) := by
  rw [← Complex.conj_eq_iff_re, starRingEnd_apply, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, hm.eq, hA.eq, Matrix.trace_mul_comm]

-- ZH：固定前一个矩阵时，配对对算符的加法可分配。
@[simp] theorem expectMatrix_add (m A B : Matrix i i ℂ) :
    expectMatrix m (A + B) = expectMatrix m A + expectMatrix m B := by
  simp [expectMatrix, mul_add]

-- ZH：固定前一个矩阵时，配对对算符的实数倍呈线性。
@[simp] theorem expectMatrix_smul (m A : Matrix i i ℂ) (r : ℝ) :
    expectMatrix m (r • A) = r * expectMatrix m A := by
  simp [expectMatrix, Complex.real_smul, Complex.mul_re]

-- ZH：固定算符时，配对对任意两个矩阵的实数线性组合呈线性。
theorem expectMatrix_mix (m q A : Matrix i i ℂ) (a b : ℝ) :
    expectMatrix (a • m + b • q) A =
      a * expectMatrix m A + b * expectMatrix q A := by
  simp [expectMatrix, add_mul, Complex.real_smul, Complex.mul_re]

-- ZH：密度态对单位矩阵的期望等于一。
@[simp] theorem expect_one (ρ : MState i) : expect ρ 1 = 1 := by
  simp [expect, expectMatrix]

-- ZH：零算符的期望为零。
@[simp] theorem expect_zero (ρ : MState i) : expect ρ 0 = 0 := by
  simp [expect, expectMatrix]

-- ZH：实部迹期望对算符的加法可分配。
@[simp] theorem expect_add (ρ : MState i) (A B : Matrix i i ℂ) :
    expect ρ (A + B) = expect ρ A + expect ρ B := expectMatrix_add _ _ _

-- ZH：实部迹期望对算符的实数倍呈线性。
@[simp] theorem expect_smul (ρ : MState i) (A : Matrix i i ℂ) (r : ℝ) :
    expect ρ (r • A) = r * expect ρ A := expectMatrix_smul _ _ _

-- ZH：实部迹期望对算符的减法可分配。
@[simp] theorem expect_sub (ρ : MState i) (A B : Matrix i i ℂ) :
    expect ρ (A - B) = expect ρ A - expect ρ B := by
  simp [expect, expectMatrix, mul_sub]

-- ZH：C†C 的期望非负；先循环迹，把密度矩阵夹在 C 和 C† 之间。
theorem expect_adjoint_mul_nonneg (ρ : MState i) (C : Matrix i i ℂ) :
    0 ≤ expect ρ (Cᴴ * C) := by
  unfold expect expectMatrix
  rw [Matrix.trace_mul_cycle' ρ.m Cᴴ C, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (ρ.psd.mul_mul_conjTranspose_same C).trace_nonneg).1

-- ZH：厄米 A 以实数 μ 中心化后，平方期望是方差加上 μ 到均值的平方。
theorem variance_center (ρ : MState i) (A : Matrix i i ℂ) (μ : ℝ) :
    expect ρ ((A - μ • 1) * (A - μ • 1)) =
      expect ρ (A * A) - expect ρ A ^ 2 + (μ - expect ρ A) ^ 2 := by
  simp only [sub_mul, mul_sub, Matrix.mul_smul, smul_mul_assoc, mul_one, one_mul,
    smul_smul, expect_sub, expect_smul, expect_one]
  ring

-- ZH：厄米算符的方差非负；取中心 μ 等于均值。
theorem variance_nonneg (ρ : MState i) {A : Matrix i i ℂ} (hA : A.IsHermitian) :
    0 ≤ expect ρ (A * A) - expect ρ A ^ 2 := by
  have hc : (A - expect ρ A • (1 : Matrix i i ℂ)).IsHermitian :=
    hA.sub ((Matrix.isHermitian_one : (1 : Matrix i i ℂ).IsHermitian).smul_real _)
  have hp := expect_adjoint_mul_nonneg ρ (A - expect ρ A • 1)
  rwa [hc.eq, variance_center, sub_self, zero_pow (by decide), add_zero] at hp

-- ZH：密度矩阵的张量积上，两个厄米因子的期望相乘。
theorem expect_prod (ρ : MState i) (τ : MState j) {A : Matrix i i ℂ} {B : Matrix j j ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    expect (ρ.prod τ) (A ⊗ₖ B) = expect ρ A * expect τ B := by
  unfold expect expectMatrix
  change (Matrix.trace ((ρ.m ⊗ₖ τ.m) * (A ⊗ₖ B))).re = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    ← trace_real ρ.Hermitian hA, ← trace_real τ.Hermitian hB]
  simp [Complex.mul_re]

end Expectation

-- ZH：用同一单比特态的 X、Y、Z 迹期望建立旧证明使用的站点坐标。
def site (ρ : MState (Fin 2)) : Spin.Site ℝ :=
  ⟨expect ρ (pauli .x), expect ρ (pauli .y), expect ρ (pauli .z)⟩

-- ZH：任意单比特密度矩阵的布洛赫向量都在单位球内。
theorem site_valid (ρ : MState (Fin 2)) : Spin.valid (site ρ) := by
  let p := site ρ
  let q := p.x ^ 2 + p.y ^ 2 + p.z ^ 2
  let A := p.x • pauli .x + p.y • pauli .y + p.z • pauli .z
  have hA : A.IsHermitian :=
    (((pauli_hermitian .x).smul_real _).add ((pauli_hermitian .y).smul_real _)).add
      ((pauli_hermitian .z).smul_real _)
  have hsq : A * A = q • 1 := by
    have h := PauliMatrix.vectorMatrix_sq ![p.x, -p.y, -p.z]
    simpa [A, q, pauli, PauliMatrix.vectorMatrix, Fin.sum_univ_three,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ), neg_smul, smul_neg] using h
  have hmean : expect ρ A = q := by
    simp only [A, expect_add, expect_smul, q]
    change p.x * p.x + p.y * p.y + p.z * p.z = _
    ring
  have hvar := variance_nonneg ρ hA
  rw [hsq, expect_smul, expect_one, mul_one, hmean] at hvar
  change q ≤ 1
  by_contra! h
  nlinarith [mul_pos (show 0 < q by linarith) (sub_pos.mpr h)]

-- ZH：张量积从第一个站点开始，按指定顺序连接所有单比特密度矩阵。
def product : (n : ℕ) → (Fin n → MState (Fin 2)) → MState (Basis n)
  | 0, _ => (default : MState PUnit)
  | n + 1, f => (f 0).prod (product n (fun i => f i.succ))

-- ZH：ρ 完全可分时，其矩阵在真实单比特乘积矩阵的有限凸包内。
def FullySep {n : ℕ} (ρ : MState (Basis n)) : Prop :=
  ρ.m ∈ convexHull ℝ (Set.range fun f : Fin n → MState (Fin 2) => (product n f).m)

-- ZH：任意指定单比特密度矩阵的真实张量积都是完全可分态。
theorem product_isFullySep (n : ℕ) (f : Fin n → MState (Fin 2)) : FullySep (product n f) :=
  subset_convexHull ℝ _ (Set.mem_range_self f)

-- ZH：凸包定义等价于有限个真实张量积的加权密度矩阵，权重非负且总和为一。
theorem fullySep_iff_finite {n : ℕ} (ρ : MState (Basis n)) :
    FullySep ρ ↔ ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ)
      (f : ι → Fin n → MState (Fin 2)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • (product n (f i)).m) = ρ.m := by
  classical
  constructor
  · intro h
    obtain ⟨ι, hι, w, m, hw, hwSum, hm, hEq⟩ := mem_convexHull_iff_exists_fintype.mp h
    let _ := hι
    change ∀ i, ∃ f, (product n f).m = m i at hm
    choose f hf using hm
    exact ⟨ι, hι, w, f, hw, hwSum, by simpa only [hf] using hEq⟩
  · rintro ⟨ι, hι, w, f, hw, hwSum, hEq⟩
    let _ := hι
    exact mem_convexHull_of_exists_fintype w (fun i => (product n (f i)).m)
      hw hwSum (fun i => ⟨f i, rfl⟩) hEq

-- ZH：横向二阶矩 S 等于 Jₓ² 和 Jᵧ² 的期望之和。
def S {n : ℕ} (ρ : MState (Basis n)) : ℝ :=
  expect ρ (J .x n * J .x n + J .y n * J .y n)

-- ZH：V 为纵向 J_z 的真实方差，减去第一矩的平方。
def V {n : ℕ} (ρ : MState (Basis n)) : ℝ :=
  expect ρ (J .z n * J .z n) - expect ρ (J .z n) ^ 2

-- ZH：E7 分母基于 S 扣除 N/2，N 转为实数后再除。
def D {n : ℕ} (ρ : MState (Basis n)) : ℝ := S ρ - (n : ℝ) / 2

-- ZH：E7 比值；排除定理需同时验证 D 严格为正。
def xi2 {n : ℕ} (ρ : MState (Basis n)) : ℝ := ((n : ℝ) - 1) * V ρ / D ρ

-- ZH：给定方向时，选择旧站点向量中的同轴分量。
def Axis.proj : Axis → Spin.Site ℝ → ℝ
  | .x => Spin.Site.x
  | .y => Spin.Site.y
  | .z => Spin.Site.z

-- ZH：旧站点向量的轴分量就是该单比特态在该方向的迹期望。
theorem proj_site (a : Axis) (ρ : MState (Fin 2)) :
    a.proj (site ρ) = expect ρ (pauli a) := by
  cases a <;> rfl

-- ZH：按真实乘积的站点次序列出布洛赫向量。
def sites : (n : ℕ) → (Fin n → MState (Fin 2)) → List (Spin.Site ℝ)
  | 0, _ => []
  | n + 1, f => site (f 0) :: sites n (fun i => f i.succ)

-- ZH：每个站点都满足布洛赫球界。
theorem sites_valid (n : ℕ) (f : Fin n → MState (Fin 2)) :
    ∀ p ∈ sites n f, Spin.valid p := by
  induction n with
  | zero => simp [sites]
  | succ n ih => exact List.forall_mem_cons.mpr ⟨site_valid (f 0), ih _⟩

-- ZH：站点向量列表的实数计数恰为粒子数 N。
theorem sites_count (n : ℕ) (f : Fin n → MState (Fin 2)) :
    Spin.count (sites n f) = (n : ℝ) := by
  induction n with
  | zero => simp [sites, Spin.count]
  | succ n ih => rw [sites, Spin.count, ih, Nat.cast_succ, add_comm]

-- ZH：增加首站点时，两倍集体自旋的平方出现单位项、旧平方项和双倍交叉项。
theorem twiceJ_sq_succ (a : Axis) (n : ℕ) :
    twiceJ a (n + 1) * twiceJ a (n + 1) =
      (1 : Matrix (Fin 2 × Basis n) (Fin 2 × Basis n) ℂ) + (2 : ℝ) • (pauli a ⊗ₖ twiceJ a n) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (twiceJ a n * twiceJ a n) := by
  simp only [twiceJ, add_mul, mul_add, ← Matrix.mul_kronecker_mul, pauli_sq,
    one_mul, mul_one, Matrix.one_kronecker_one, two_smul]
  abel

-- ZH：对乘积密度矩阵，两倍集体自旋期望等于各站点同轴均值之和。
theorem product_mean (a : Axis) (n : ℕ) (f : Fin n → MState (Fin 2)) :
    expect (product n f) (twiceJ a n) = Spin.mean a.proj (sites n f) := by
  induction n with
  | zero => simp [twiceJ, sites, Spin.mean]
  | succ n ih =>
      rw [product, twiceJ, expect_add, expect_prod _ _ (pauli_hermitian a) Matrix.isHermitian_one,
        expect_prod _ _ Matrix.isHermitian_one (twiceJ_hermitian a n),
        expect_one, expect_one, mul_one, one_mul, ih, sites, Spin.mean, proj_site]

-- ZH：对乘积密度矩阵，两倍集体自旋的二阶矩满足旧 Spin.second 的递推。
theorem product_second (a : Axis) (n : ℕ) (f : Fin n → MState (Fin 2)) :
    expect (product n f) (twiceJ a n * twiceJ a n) = Spin.second a.proj (sites n f) := by
  induction n with
  | zero => simp [twiceJ, sites, Spin.second]
  | succ n ih =>
      have hA := twiceJ_hermitian a n
      have hsq : (twiceJ a n * twiceJ a n).IsHermitian := by
        change (twiceJ a n * twiceJ a n)ᴴ = _
        rw [Matrix.conjTranspose_mul, hA.eq]
      rw [product, twiceJ_sq_succ, expect_add, expect_add, expect_one, expect_smul,
        expect_prod _ _ (pauli_hermitian a) hA,
        expect_prod _ _ Matrix.isHermitian_one hsq, expect_one, one_mul,
        product_mean, ih, sites, Spin.second, proj_site]
      ring

-- ZH：矩阵的 Z 一阶量按旧 Spin 使用的比例取两倍集体自旋期望。
def scaledMeanZ {n : ℕ} (m : Matrix (Basis n) (Basis n) ℂ) : ℝ :=
  expectMatrix m (twiceJ .z n)

-- ZH：矩阵的 Z 二阶量按旧 Spin 使用的比例取四倍二阶矩。
def scaledSecondZ {n : ℕ} (m : Matrix (Basis n) (Basis n) ℂ) : ℝ :=
  expectMatrix m (twiceJ .z n * twiceJ .z n)

-- ZH：矩阵的横向量按旧 Spin 使用的比例取四倍横向矩，再扣除 2N。
def scaledD {n : ℕ} (m : Matrix (Basis n) (Basis n) ℂ) : ℝ :=
  expectMatrix m (twiceJ .x n * twiceJ .x n) +
    expectMatrix m (twiceJ .y n * twiceJ .y n) - 2 * (n : ℝ)

-- ZH：任意完全可分密度矩阵都产生旧 Spin.Sep 的矩；乘积矩和混合仿射性均由迹证明。
theorem fullySep_to_moments {n : ℕ} {ρ : MState (Basis n)} (h : FullySep ρ) :
    Spin.Sep (n : ℝ) (scaledD ρ.m) (scaledMeanZ ρ.m) (scaledSecondZ ρ.m) := by
  let target : Set (Matrix (Basis n) (Basis n) ℂ) :=
    {m | Spin.Sep (n : ℝ) (scaledD m) (scaledMeanZ m) (scaledSecondZ m)}
  have hProd : (Set.range fun f : Fin n → MState (Fin 2) => (product n f).m) ⊆ target := by
    rintro _ ⟨f, rfl⟩
    have hp := Spin.Sep.product (sites n f) (sites_valid n f)
    rw [sites_count] at hp
    change Spin.Sep (n : ℝ) (scaledD (product n f).m)
      (scaledMeanZ (product n f).m) (scaledSecondZ (product n f).m)
    change Spin.Sep (n : ℝ)
      (expect (product n f) (twiceJ .x n * twiceJ .x n) +
        expect (product n f) (twiceJ .y n * twiceJ .y n) - 2 * (n : ℝ))
      (expect (product n f) (twiceJ .z n))
      (expect (product n f) (twiceJ .z n * twiceJ .z n))
    rw [product_mean, product_second, product_second, product_second]
    simpa [Spin.d4, sites_count, Axis.proj] using hp
  have hConvex : Convex ℝ target := by
    intro m hm q hq a b ha hb hab
    change Spin.Sep (n : ℝ) (scaledD m) (scaledMeanZ m) (scaledSecondZ m) at hm
    change Spin.Sep (n : ℝ) (scaledD q) (scaledMeanZ q) (scaledSecondZ q) at hq
    change Spin.Sep (n : ℝ) (scaledD (a • m + b • q))
      (scaledMeanZ (a • m + b • q)) (scaledSecondZ (a • m + b • q))
    have hd : scaledD (a • m + b • q) = a * scaledD m + b * scaledD q := by
      simp only [scaledD, expectMatrix_mix]
      rw [show b = 1 - a by linarith]
      ring
    simpa only [hd, scaledMeanZ, scaledSecondZ, expectMatrix_mix] using
      Spin.Sep.mix ha hb hab hm hq
  exact convexHull_min hProd hConvex h

-- ZH：两倍算符的第一矩恰为集体自旋一阶矩的两倍。
theorem twiceJ_exp {n : ℕ} (a : Axis) (ρ : MState (Basis n)) :
    expect ρ (twiceJ a n) = 2 * expect ρ (J a n) := by
  simp only [J, expect_smul]
  ring

-- ZH：两倍算符的第二矩恰为集体自旋二阶矩的四倍。
theorem twiceJ_sq_exp {n : ℕ} (a : Axis) (ρ : MState (Basis n)) :
    expect ρ (twiceJ a n * twiceJ a n) = 4 * expect ρ (J a n * J a n) := by
  simp only [J, smul_mul_smul_comm, expect_smul]
  ring

-- ZH：完全可分态满足论文式 (28)，这里 S、V 直接由同一密度矩阵计算。
theorem sep_bound28 {n : ℕ} {ρ : MState (Basis n)} (hn : 1 ≤ n) (h : FullySep ρ) :
    0 ≤ ((n : ℝ) - 1) * V ρ - S ρ + (n : ℝ) / 2 := by
  have hw := Spin.eq28 (fullySep_to_moments h) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  change expect ρ (twiceJ .x n * twiceJ .x n) + expect ρ (twiceJ .y n * twiceJ .y n) -
    2 * (n : ℝ) ≤ ((n : ℝ) - 1) * (expect ρ (twiceJ .z n * twiceJ .z n) -
      expect ρ (twiceJ .z n) ^ 2) at hw
  simp only [twiceJ_sq_exp, twiceJ_exp] at hw
  simp only [V, S, expect_add]
  nlinarith only [hw]

-- ZH：真空没有自旋，S 和 V 都等于零。
theorem vacuum_moments (ρ : MState (Basis 0)) : S ρ = 0 ∧ V ρ = 0 := by
  simp [S, V, J, twiceJ]

-- ZH：一个站点上横向 S 恒为一半，所以式 (28) 恰为等号。
theorem single_site_bound28 (ρ : MState (Basis 1)) : S ρ = 1 / 2 := by
  have hsq (a : Axis) : twiceJ a 1 * twiceJ a 1 = 1 := by
    rw [twiceJ_sq_succ a 0]
    simp [twiceJ]
  have hx := twiceJ_sq_exp .x ρ
  have hy := twiceJ_sq_exp .y ρ
  rw [hsq, expect_one] at hx hy
  simp only [S, expect_add]
  linarith only [hx, hy]

-- ZH：分母严格为正时，E7 小于一等价于式 (28) 的左端严格为负。
theorem e7_ratio_iff {n : ℕ} {ρ : MState (Basis n)} (hD : 0 < D ρ) :
    xi2 ρ < 1 ↔ ((n : ℝ) - 1) * V ρ - S ρ + (n : ℝ) / 2 < 0 := by
  rw [xi2, div_lt_one hD]
  unfold D
  constructor <;> intro h <;> linarith only [h]

-- ZH：N 至少为二且 D 严格为正时，从同一密度矩阵计算的 E7 比值严格小于一排除完全可分。
theorem squeezed_not_fullySep {n : ℕ} {ρ : MState (Basis n)} (hn : 2 ≤ n)
    (hD : 0 < D ρ) (hξ : xi2 ρ < 1) : ¬ FullySep ρ := by
  intro hs
  have hb := sep_bound28 (by omega : 1 ≤ n) hs
  exact (not_lt_of_ge hb) ((e7_ratio_iff hD).mp hξ)

-- ZH：同一组归一化扇区权重用于一阶、二阶与界。每个扇区 N≥2 且完全可分时，
-- 总纵向方差至少为各扇区 (S−N/2)/(N−1) 的加权和，这是式 (29)。
theorem sector_bound29 {ι : Type*} [Fintype ι] (n : ι → ℕ) (ρ : (i : ι) → MState (Basis (n i)))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hn : ∀ i, 2 ≤ n i) (hSep : ∀ i, FullySep (ρ i)) :
    (∑ i, w i * (D (ρ i) / ((n i : ℝ) - 1))) ≤
      (∑ i, w i * expect (ρ i) (J .z (n i) * J .z (n i))) -
        (∑ i, w i * expect (ρ i) (J .z (n i))) ^ 2 := by
  classical
  have hi : ∀ i, D (ρ i) / ((n i : ℝ) - 1) ≤ V (ρ i) := by
    intro i
    have hn' : (2 : ℝ) ≤ n i := by exact_mod_cast hn i
    apply (div_le_iff₀ (show 0 < (n i : ℝ) - 1 by linarith)).2
    have h28 := sep_bound28 (le_trans (by decide : 1 ≤ 2) (hn i)) (hSep i)
    unfold D
    linarith only [h28]
  have hsum : (∑ i, w i * (D (ρ i) / ((n i : ℝ) - 1))) ≤ ∑ i, w i * V (ρ i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)
  apply hsum.trans
  let z (i : ι) := expect (ρ i) (J .z (n i))
  let μ := ∑ i, w i * z i
  have hpos := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg (z i - μ)))
  have hcenter : (∑ i, w i * (z i - μ)^2) = (∑ i, w i * z i ^ 2) - μ ^ 2 := by
    calc
      _ = ∑ i, (w i * z i ^ 2 - (2 * μ) * (w i * z i) + μ ^ 2 * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hwSum, mul_one]
        change (∑ i, w i * z i ^ 2) - 2 * μ * μ + μ ^ 2 = _
        ring
  rw [hcenter] at hpos
  simp only [V, mul_sub, Finset.sum_sub_distrib]
  change (∑ i, w i * expect (ρ i) (J .z (n i) * J .z (n i))) - (∑ i, w i * z i ^ 2) ≤
    (∑ i, w i * expect (ρ i) (J .z (n i) * J .z (n i))) - μ ^ 2
  linarith only [hpos]

-- ZH：乘积密度矩阵的同轴宇称期望等于各站点同轴期望的乘积。
theorem product_parity (a : Axis) (n : ℕ) (f : Fin n → MState (Fin 2)) :
    expect (product n f) (parity a n) = Spin.prodP a.proj (sites n f) := by
  induction n with
  | zero => simp [parity, sites, Spin.prodP]
  | succ n ih =>
      rw [product, parity, expect_prod _ _ (pauli_hermitian a) (parity_hermitian a n),
        ih, sites, Spin.prodP, proj_site]

-- ZH：至少两个粒子的完全可分态满足式 (9)，三轴有符号宇称期望的绝对值之和至多一。
theorem sep_parity9 {n : ℕ} {ρ : MState (Basis n)} (hn : 2 ≤ n) (h : FullySep ρ) :
    |expect ρ (parity .x n)| + |expect ρ (parity .y n)| + |expect ρ (parity .z n)| ≤ 1 := by
  let target : Set (Matrix (Basis n) (Basis n) ℂ) :=
    {m | Spin.Psep (expectMatrix m (parity .x n)) (expectMatrix m (parity .y n))
      (expectMatrix m (parity .z n))}
  have hProd : (Set.range fun f : Fin n → MState (Fin 2) => (product n f).m) ⊆ target := by
    rintro _ ⟨f, rfl⟩
    change Spin.Psep (expect (product n f) (parity .x n)) (expect (product n f) (parity .y n))
      (expect (product n f) (parity .z n))
    rw [product_parity, product_parity, product_parity]
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n => exact Spin.Psep.product _ _ _ (sites_valid _ f)
  have hConv : Convex ℝ target := by
    intro m hm q hq a b ha hb hab
    change Spin.Psep (expectMatrix (a • m + b • q) (parity .x n))
      (expectMatrix (a • m + b • q) (parity .y n)) (expectMatrix (a • m + b • q) (parity .z n))
    simp only [expectMatrix_mix]
    exact Spin.Psep.mix ha hb hab hm hq
  have hP : ρ.m ∈ target := convexHull_min hProd hConv h
  have habs (x : ℝ) : Spin.absR x = |x| := by
    by_cases hx : 0 ≤ x
    · simp [Spin.absR, hx, abs_of_nonneg hx]
    · simp [Spin.absR, hx, abs_of_neg (lt_of_not_ge hx)]
  simpa only [expect, habs] using Spin.eq9 hP

#print axioms site_valid
#print axioms product_second
#print axioms fullySep_to_moments
#print axioms sep_bound28
#print axioms squeezed_not_fullySep
#print axioms sector_bound29
#print axioms sep_parity9

end Physical
