import Readout
import PhysicalDicke
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PulseStatistics
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def average {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := ∑ i, p i * q i

def variance {ι : Type*} [Fintype ι] (p z : ι → ℝ) : ℝ :=
  average p (fun i => (z i)^2) - average p z ^ 2

def noiseVariance (σ0 c1 : ℝ) (n : ℕ) : ℝ := σ0^2 + (n : ℝ)*c1^2

-- ZH 对任意有限噪声模型，若背景项和 n 个逐原子项的均值为零、两两交叉二阶矩为零，且背景和每原子的二阶矩分别为 σ₀² 与 c₁²，则合成方差是式（7）。
theorem countingVariance {ω : Type*} [Fintype ω] (n : ℕ) (p : ω → ℝ)
    (noise : Option (Fin n) → ω → ℝ) (σ0 c1 : ℝ)
    (centered : ∀ i, average p (noise i) = 0)
    (uncorrelated : ∀ i j, i ≠ j → average p (fun k => noise i k * noise j k) = 0)
    (background : average p (fun k => (noise none k)^2) = σ0^2)
    (atoms : ∀ i, average p (fun k => (noise (some i) k)^2) = c1^2) :
    variance p (fun k => ∑ i, noise i k) = noiseVariance σ0 c1 n := by
  have lin (f : Option (Fin n) → ω → ℝ) :
      average p (fun k => ∑ i, f i k) = ∑ i, average p (f i) := by
    simp only [average, Finset.mul_sum]
    exact Finset.sum_comm
  have hmean : average p (fun k => ∑ i, noise i k) = 0 := by
    rw [lin]
    simp [centered]
  have square (k : ω) : (∑ i, noise i k)^2 = ∑ i, ∑ j, noise i k * noise j k := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [variance, hmean, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, square, lin]
  have diag (i : Option (Fin n)) :
      ∑ j, average p (fun k => noise i k * noise j k) =
      average p (fun k => (noise i k)^2) := by
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hji
      exact uncorrelated i j (Ne.symm hji)
    · simp
  simp [diag, Fintype.sum_option, background, atoms, noiseVariance]

abbrev PrintedWindow := Σ n : Fin 21, Fin (n.val + 1)

def countProbability {b : Type*} [Fintype b] (c : b → ℕ) (j : b) : ℝ :=
  (c j : ℝ) / ∑ i, (c i : ℝ)

-- ZH 对任意式（8）的印刷总粒子数窗口数据，只要保留的计数总数严格为正，按联合计数归一的每格概率非负且总和为一。
theorem jointWindow8 (c : PrintedWindow → ℕ) (h : 0 < ∑ i, (c i : ℝ)) :
    (∀ i, 0 ≤ countProbability c i) ∧ ∑ i, countProbability c i = 1 := by
  constructor
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) h.le
  · simp only [countProbability, ← Finset.sum_div, div_self h.ne']

-- ZH 逐模式上限均为 20 时可以保留计数 (20,1)，但总数上限为 20 时该格被排除。
theorem windowsDiffer : (20 : ℕ) ≤ 20 ∧ (1 : ℕ) ≤ 20 ∧ 20 + 1 > (20 : ℕ) := by decide +kernel

-- ZH 对固定 N 的条件分箱，只要该扇区样本总数严格为正，条件计数概率的行和为一。
theorem conditionalRow (N : ℕ) (c : Fin (N+1) → ℕ) (h : 0 < ∑ i, (c i : ℝ)) :
    ∑ i, countProbability c i = 1 := by
  simp only [countProbability, ← Finset.sum_div, div_self h.ne']

def relativeWeight (F ΔF : ℝ) : ℝ := (1/(ΔF/F))^2

-- ZH 对任意非零拟合 Fisher 值及严格正的拟合不确定度，式（32）定义的相对权重等于 (F/ΔF)² 且权重严格为正。
theorem relativeWeight32 (F ΔF : ℝ) (hf : F ≠ 0) (hu : 0 < ΔF) :
    relativeWeight F ΔF = (F/ΔF)^2 ∧ 0 < relativeWeight F ΔF := by
  have h : relativeWeight F ΔF = (F/ΔF)^2 := by
    unfold relativeWeight
    field_simp
  refine ⟨h, ?_⟩
  rw [h]
  exact sq_pos_of_ne_zero (div_ne_zero hf hu.ne')

def normalizedWeight {ι : Type*} [Fintype ι] (w : ι → ℝ) (i : ι) : ℝ :=
  w i / ∑ j, w j

def fisherAverage {ι : Type*} [Fintype ι] (w F : ι → ℝ) : ℝ :=
  ∑ i, normalizedWeight w i * F i

-- ZH 对任意有限参考角集合，若权重均非负且总权重严格为正，则式（31）的归一权重和为一，拟合均值等于加权分子除以总权重，并保持所有拟合值的任意共同上下界。
theorem weightedAverage31 {ι : Type*} [Fintype ι] (w F : ι → ℝ) (L U : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i, w i)
    (range : ∀ i, L ≤ F i ∧ F i ≤ U) :
    ∑ i, normalizedWeight w i = 1 ∧
      fisherAverage w F = (∑ i, w i * F i)/(∑ i, w i) ∧
      L ≤ fisherAverage w F ∧ fisherAverage w F ≤ U := by
  have sum : ∑ i, normalizedWeight w i = 1 := by
    simp only [normalizedWeight, ← Finset.sum_div, div_self ht.ne']
  have nn (i) : 0 ≤ normalizedWeight w i := div_nonneg (hw i) ht.le
  have low : ∑ i, normalizedWeight w i*L ≤ fisherAverage w F :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (range i).1 (nn i))
  have up : fisherAverage w F ≤ ∑ i, normalizedWeight w i*U :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (range i).2 (nn i))
  refine ⟨sum, ?_, ?_, ?_⟩
  · simp [fisherAverage, normalizedWeight, ← Finset.sum_div, div_mul_eq_mul_div]
  · simpa [← Finset.sum_mul, sum] using low
  · simpa [← Finset.sum_mul, sum] using up

def sampleMean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := (∑ i, x i)/Fintype.card ι

def upperVariance {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (2/Fintype.card ι) * ∑ i, if x i ≥ sampleMean x then (x i - sampleMean x)^2 else 0

def lowerVariance {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (2/Fintype.card ι) * ∑ i, if x i < sampleMean x then (x i - sampleMean x)^2 else 0

def populationVariance {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∑ i, (x i - sampleMean x)^2)/Fintype.card ι

-- ZH 对任意非空有限样本，使用同一个算术均值，以 ≥ 分配上侧、以 < 分配下侧，式（33）的两个分侧方差均非负且其平均等于按 M 归一的方差（34）。
theorem asymmetricVariance34 {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    0 ≤ upperVariance x ∧ 0 ≤ lowerVariance x ∧
      populationVariance x = (upperVariance x+lowerVariance x)/2 := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have add :
      (∑ i, if x i ≥ sampleMean x then (x i - sampleMean x)^2 else 0) +
      (∑ i, if x i < sampleMean x then (x i - sampleMean x)^2 else 0) =
      ∑ i, (x i - sampleMean x)^2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : sampleMean x ≤ x i
    · simp [hi, not_lt.mpr hi]
    · simp [hi, lt_of_not_ge hi]
  have u0 : 0 ≤ ∑ i, if x i ≥ sampleMean x then (x i - sampleMean x)^2 else 0 := by
    exact Finset.sum_nonneg fun i _ => by split <;> positivity
  have l0 : 0 ≤ ∑ i, if x i < sampleMean x then (x i - sampleMean x)^2 else 0 := by
    exact Finset.sum_nonneg fun i _ => by split <;> positivity
  refine ⟨mul_nonneg (by positivity) u0, mul_nonneg (by positivity) l0, ?_⟩
  unfold populationVariance upperVariance lowerVariance
  rw [← add, ← mul_add]
  ring

-- ZH 对已有 N=12 第 7 组读出样本，旧模块中的横向单轴二阶矩在嵌入实数后为 607/36。
theorem transverse12 : (Readout.moment Readout.x12 2 : ℝ) = 607/36 := by
  have value : Readout.moment Readout.x12 2 = 607/36 := by decide +kernel
  rw [value, Rat.cast_div]
  norm_num

-- ZH 对任意偶数粒子数，中心 Dicke 归一态的两倍横向二阶矩和等于式 E8 的理想值 N²/2+N。
theorem dickeIdeal8 (N : ℕ) (evenN : Even N) :
    2 * Physical.S (MState.pure (Physical.dicke N (N/2) (Nat.div_le_self N 2))) =
      (N : ℝ)^2/2 + N := by
  have h : N % 2 = 0 := Nat.even_iff.mp evenN
  rw [Physical.dicke_attains_R, Quensen.Extreme.rBound_formula, h]
  norm_num [Quensen.Extreme.spinLength]
  ring

#print axioms countingVariance
#print axioms jointWindow8
#print axioms windowsDiffer
#print axioms conditionalRow
#print axioms relativeWeight32
#print axioms weightedAverage31
#print axioms asymmetricVariance34
#print axioms transverse12
#print axioms dickeIdeal8
end
end PulseStatistics
