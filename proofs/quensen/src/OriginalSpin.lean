import PhysicalExt
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder
namespace OriginalSpin
set_option maxHeartbeats 1200000

abbrev SpinBasis (k : ℕ) := Fin (k+1)
abbrev SpinState (k : ℕ) := MState (SpinBasis k)

-- ZH 用整数 k=2j 统一表示整数和半整数自旋。
def angle (k : ℕ) : ℝ := (k:ℝ)/2

-- ZH 计算基按照由负到正的 z 磁量子数排列。
def magnetic (k : ℕ) (i : SpinBasis k) : ℝ := (i.val:ℝ) - angle k

-- ZH 在同一自旋表示中，Lz 的谱恰是 m=−j,…,j。
def Z (k : ℕ) : Matrix (SpinBasis k) (SpinBasis k) ℂ :=
  Matrix.diagonal fun i => (magnetic k i : ℂ)

-- ZH 标准升降矩阵元除以二后，给出 Lx 的相邻耦合。
def edge (k i : ℕ) : ℝ := Real.sqrt (((k:ℝ)-i)*((i:ℝ)+1))/2

def entryX (k : ℕ) (i j : SpinBasis k) : ℝ :=
  if i.val+1=j.val then edge k i.val else if j.val+1=i.val then edge k j.val else 0

def X (k : ℕ) : Matrix (SpinBasis k) (SpinBasis k) ℂ :=
  fun i j => (entryX k i j : ℂ)

-- ZH 相邻耦合为非负，且两方向权重相同。
theorem xEntry_nonneg (k : ℕ) (i j : SpinBasis k) : 0 ≤ entryX k i j := by
  unfold entryX edge
  split <;> positivity

theorem xEntry_symm (k : ℕ) (i j : SpinBasis k) : entryX k i j = entryX k j i := by
  unfold entryX
  by_cases h : i.val+1 = j.val
  · have e : j.val+1 ≠ i.val := by omega
    simp [h,e]
  · by_cases e : j.val+1 = i.val <;> simp [h,e]

theorem zHermitian (k : ℕ) : (Z k).IsHermitian := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [Z]
  · simp [Z,h,Ne.symm h]

theorem xHermitian (k : ℕ) : (X k).IsHermitian := by
  ext i j
  simp [X,xEntry_symm k j i]

def prob {k : ℕ} (ρ : SpinState k) (i : SpinBasis k) : ℝ := (ρ.m i i).re
def xMean {k : ℕ} (ρ : SpinState k) : ℝ := Physical.expect ρ (X k)
def zVar {k : ℕ} (ρ : SpinState k) : ℝ :=
  Physical.expect ρ (Z k * Z k) - Physical.expect ρ (Z k)^2

-- ZH F 的值域取固定且精确的 Lx 均值。纵向方差保留均值平方这一项。
def values (k : ℕ) (x : ℝ) : Set ℝ :=
  {v | ∃ ρ : SpinState k, xMean ρ = angle k*x ∧ zVar ρ / angle k = v}

def F (k : ℕ) (x : ℝ) : ℝ := sInf (values k x)

def G (k : ℕ) (u : ℝ) : ℝ := F k (Real.sqrt u)

-- ZH 非真空自旋的归一化分母严格为正。
theorem angle_pos {k : ℕ} (hk : 0<k) : 0 < angle k := by unfold angle; positivity

-- ZH 真实正规态的方差非负。
theorem variance_nonneg {k : ℕ} (ρ : SpinState k) : 0 ≤ zVar ρ :=
  Physical.variance_nonneg ρ (zHermitian k)

-- ZH 所有可行值的共同下界为零。
theorem values_bdd (k : ℕ) (x : ℝ) : BddBelow (values k x) := by
  refine ⟨0,?_⟩
  rintro v ⟨ρ,_,rfl⟩
  exact div_nonneg (variance_nonneg ρ) (by unfold angle; positivity)

-- ZH 给定精确均值的一个归一态，其方差给 F 的严格方向上界。
theorem F_le_state {k : ℕ} {x : ℝ} (ρ : SpinState k) (h : xMean ρ = angle k*x) :
    F k x ≤ zVar ρ / angle k :=
  csInf_le (values_bdd k x) ⟨ρ,h,rfl⟩

-- ZH 实对角权重给出纵向均值，包含非零均值的半整数情形。
theorem zMean_prob {k : ℕ} (ρ : SpinState k) :
    Physical.expect ρ (Z k) = ∑ i, prob ρ i * magnetic k i :=
  Physical.expect_real_diagonal _ _

theorem zSecond_prob {k : ℕ} (ρ : SpinState k) :
    Physical.expect ρ (Z k * Z k) = ∑ i, prob ρ i * magnetic k i ^ 2 := by
  have h : Z k * Z k = Matrix.diagonal (fun i => ((magnetic k i ^ 2 : ℝ) : ℂ)) := by
    rw [Z,Matrix.diagonal_mul_diagonal]
    simp only [pow_two,Complex.ofReal_mul]
  rw [h]
  exact Physical.expect_real_diagonal ρ (fun i => magnetic k i ^ 2)

-- ZH 在全部维度内横向期望只由实部相邻相干给出。
theorem xMean_entries {k : ℕ} (ρ : SpinState k) :
    xMean ρ = ∑ i, ∑ j, entryX k i j * (ρ.m i j).re := by
  simp only [xMean,Physical.expect,Physical.expectMatrix,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Complex.re_sum,X,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [xEntry_symm k j i,mul_comm]

#print axioms F_le_state
#print axioms xMean_entries
end OriginalSpin
