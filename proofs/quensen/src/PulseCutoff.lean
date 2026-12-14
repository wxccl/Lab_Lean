import PulseSource
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.GCongr

noncomputable section

namespace PulseCutoff

open Matrix PulseSource
open Filter
open scoped Matrix BigOperators Topology

-- ZH：保留配对数 0,…,M−1 的有限开放边界阶梯矩阵；耦合仅在相邻配对数之间。
def H (M : ℕ) : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j =>
  (if i.val + 1 = j.val then (j.val : ℂ) else 0) +
    (if j.val + 1 = i.val then (i.val : ℂ) else 0)

-- ZH：有限阶梯矩阵的耦合实且对称，因此是厄米算符。
theorem H_hermitian (M : ℕ) : (H M).IsHermitian := by
  ext i j
  by_cases h₁ : i.val + 1 = j.val <;> by_cases h₂ : j.val + 1 = i.val <;>
    simp [H, h₁, h₂, add_comm]

-- ZH：解析配对解在有限阶梯上的原始振幅前缀。
def prefixVec (M : ℕ) (ξ : ℝ) (i : Fin M) : ℂ := amplitude i.val ξ

-- ZH：开放边界截去的唯一耦合，在最后保留格中留下 M 乘下一格振幅的残差。
def residual (M : ℕ) (ξ : ℝ) (i : Fin M) : ℂ :=
  if i.val + 1 = M then (M : ℂ) * amplitude M ξ else 0

-- ZH：矩阵相乘的上邻接项只在下一格保留时出现。
private theorem upper_sum {M : ℕ} (i : Fin M) (v : Fin M → ℂ) :
    (∑ j : Fin M, (if i.val + 1 = j.val then (j.val : ℂ) else 0) * v j) =
      if h : i.val + 1 < M then ((i.val + 1 : ℕ) : ℂ) * v ⟨i.val + 1, h⟩ else 0 := by
  split
  · rename_i h
    let j₀ : Fin M := ⟨i.val + 1, h⟩
    have he (j : Fin M) : i.val + 1 = j.val ↔ j = j₀ := by
      change j₀.val = j.val ↔ j = j₀
      exact ⟨fun hh => Fin.ext hh.symm, fun hh => congrArg Fin.val hh.symm⟩
    simp_rw [he, ite_mul, zero_mul]
    simp [j₀]
  · rename_i h
    apply Finset.sum_eq_zero
    intro j _
    have hj : i.val + 1 ≠ j.val := by omega
    simp [hj]

-- ZH：矩阵相乘的下邻接项在非真空格是配对数乘前一格振幅，真空格没有下邻项。
private theorem lower_sum {M : ℕ} (i : Fin M) (v : Fin M → ℂ) :
    (∑ j : Fin M, (if j.val + 1 = i.val then (i.val : ℂ) else 0) * v j) =
      if 0 < i.val then (i.val : ℂ) * v ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0 := by
  split
  · rename_i h
    let j₀ : Fin M := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have he (j : Fin M) : j.val + 1 = i.val ↔ j = j₀ := by
      change j.val + 1 = i.val ↔ j = ⟨i.val - 1, _⟩
      rw [Fin.ext_iff]
      change j.val + 1 = i.val ↔ j.val = i.val - 1
      omega
    simp_rw [he, ite_mul, zero_mul]
    simp [j₀]
  · rename_i h
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val + 1 ≠ i.val := by omega
    simp [hj]

-- ZH：有限 H 的矩阵作用等于上、下两个可用邻接格的加权贡献。
theorem H_mulVec {M : ℕ} (v : Fin M → ℂ) (i : Fin M) :
    (H M *ᵥ v) i =
      (if h : i.val + 1 < M then ((i.val + 1 : ℕ) : ℂ) * v ⟨i.val + 1, h⟩ else 0) +
      (if 0 < i.val then (i.val : ℂ) * v ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    upper_sum, lower_sum]

-- ZH：统一书写真空与非真空配对数的精确无限阶梯微分方程。
theorem full_pair_ode (ξ : ℝ) (n : ℕ) :
    Complex.I * deriv (amplitude n) ξ =
      ((n + 1 : ℕ) : ℂ) * amplitude (n + 1) ξ + (n : ℂ) * amplitude (n - 1) ξ := by
  cases n with
  | zero => simpa using vacuumODE ξ
  | succ n => simpa [Nat.cast_succ, add_assoc, one_add_one_eq_two] using pairODE ξ n

-- ZH：任何保留格上的真实复振幅导数，等于有限 H 的作用加开放边界残差。
theorem cutoff_ode {M : ℕ} (ξ : ℝ) (i : Fin M) :
    Complex.I * deriv (fun s => prefixVec M s i) ξ = (H M *ᵥ prefixVec M ξ) i + residual M ξ i := by
  change Complex.I * deriv (amplitude i.val) ξ = _
  rw [full_pair_ode, H_mulVec]
  have hu : (if h : i.val + 1 < M then
        ((i.val + 1 : ℕ) : ℂ) * prefixVec M ξ ⟨i.val + 1, h⟩ else 0) + residual M ξ i =
      ((i.val + 1 : ℕ) : ℂ) * amplitude (i.val + 1) ξ := by
    by_cases h : i.val + 1 < M
    · have h' : i.val + 1 ≠ M := by omega
      simp [prefixVec, residual, h, h']
    · have h' : i.val + 1 = M := by omega
      simp [residual, h']
  have hl : (if 0 < i.val then (i.val : ℂ) * prefixVec M ξ
        ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) =
      (i.val : ℂ) * amplitude (i.val - 1) ξ := by
    by_cases h : 0 < i.val
    · simp [prefixVec, h]
    · have h' : i.val = 0 := by omega
      simp [h']
  rw [hl, ← hu]
  ring

-- ZH：用恒定角频率将 ξ=Ωt 代回后，有限阶梯方程和单边残差都乘 Ω。
theorem cutoff_time_ode {M : ℕ} (Ω t : ℝ) (i : Fin M) :
    Complex.I * deriv (fun s => prefixVec M (Ω * s) i) t =
      (Ω : ℂ) * ((H M *ᵥ prefixVec M (Ω * t)) i + residual M (Ω * t) i) := by
  change Complex.I * deriv (fun s => amplitude i.val (Ω * s)) t = _
  rw [(amplitudeTimeDerivative Ω t i.val).deriv, mul_left_comm]
  congr 1
  exact cutoff_ode (Ω * t) i

-- ZH：有限阶梯残差的平方范数恰为 M² sech²(ξ) tanh(ξ)^(2M)。
theorem residual_mass (M : ℕ) (ξ : ℝ) :
    (∑ i : Fin M, ‖residual M ξ i‖ ^ 2) =
      (M : ℝ) ^ 2 * sech ξ ^ 2 * (Real.tanh ξ ^ 2) ^ M := by
  by_cases hM : 0 < M
  · let j₀ : Fin M := ⟨M - 1, by omega⟩
    have he (i : Fin M) : i.val + 1 = M ↔ i = j₀ := by
      change i.val + 1 = M ↔ i = ⟨M - 1, _⟩
      rw [Fin.ext_iff]
      change i.val + 1 = M ↔ i.val = M - 1
      omega
    simp only [residual, he, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [norm_mul, mul_pow, amplitudeMass, Complex.norm_natCast, mul_assoc]
  · have h : M = 0 := by omega
    subst M
    simp

-- ZH：残差平方范数至多为 M² 乘同一截断阶的尾概率。
theorem residual_mass_le (M : ℕ) (ξ : ℝ) :
    (∑ i : Fin M, ‖residual M ξ i‖ ^ 2) ≤ (M : ℝ) ^ 2 * (Real.tanh ξ ^ 2) ^ M := by
  have hs : sech ξ ^ 2 ≤ 1 := by linarith [normIdentity ξ, sq_nonneg (Real.tanh ξ)]
  rw [residual_mass]
  calc
    _ ≤ (M : ℝ) ^ 2 * 1 * (Real.tanh ξ ^ 2) ^ M := by gcongr
    _ = _ := by rw [mul_one]

-- ZH：任一有限压缩参数窗口 |ξ|≤T 内，共用同一随截断阶缩小的残差平方上界。
theorem residual_window (M : ℕ) {ξ T : ℝ} (hT : |ξ| ≤ T) :
    (∑ i : Fin M, ‖residual M ξ i‖ ^ 2) ≤ (M : ℝ) ^ 2 * (Real.tanh T ^ 2) ^ M := by
  have hm : Monotone Real.tanh := by
    apply monotone_of_deriv_nonneg (fun x => (tanhDerivative x).differentiableAt)
    intro x
    rw [(tanhDerivative x).deriv]
    exact sub_nonneg.mpr (Real.tanh_sq_lt_one x).le
  obtain ⟨hl, hu⟩ := abs_le.mp hT
  have hab : |Real.tanh ξ| ≤ Real.tanh T :=
    abs_le.mpr ⟨by simpa only [Real.tanh_neg] using hm hl, hm hu⟩
  have hs : Real.tanh ξ ^ 2 ≤ Real.tanh T ^ 2 := by
    have hnonneg := (abs_nonneg (Real.tanh ξ)).trans hab
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hnonneg).2 hab
  exact (residual_mass_le M ξ).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hs _) (sq_nonneg _))

-- ZH：每个有限窗口的共同残差平方上界随截断阶趋于零。
theorem residual_window_bound_limit (T : ℝ) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ 2 * (Real.tanh T ^ 2) ^ M) atTop (𝓝 0) := by
  have hnorm : ‖Real.tanh T ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.tanh T))]
    exact Real.tanh_sq_lt_one T
  exact (summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).tendsto_atTop_zero

#print axioms H_hermitian
#print axioms cutoff_ode
#print axioms cutoff_time_ode
#print axioms residual_mass
#print axioms residual_mass_le
#print axioms residual_window
#print axioms residual_window_bound_limit

end PulseCutoff
