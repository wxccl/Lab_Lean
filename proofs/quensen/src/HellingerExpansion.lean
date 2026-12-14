import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

namespace HellingerExpansion
open Filter
open scoped Topology BigOperators
noncomputable section

def hellingerSq {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (∑ i, (Real.sqrt (q i) - Real.sqrt (p i))^2) / 2

def classicalFisherAt {ι : Type*} [Fintype ι] (p : ℝ → ι → ℝ) (θ : ℝ) : ℝ :=
  ∑ i, (deriv (fun u => p u i) θ)^2 / p θ i

def scaledBin (p : ℝ → ℝ) (θ δ : ℝ) : ℝ :=
  ((Real.sqrt (p (θ + δ)) - Real.sqrt (p θ))^2 / δ^2) / 2

-- ZH 对任意在参考点可微且参考概率严格为正的分箱，平方根概率差平方的一半除以步长平方，在非零步长趋零时趋于该分箱 Fisher 项的八分之一。
theorem positiveBin (p : ℝ → ℝ) (θ : ℝ) (hp : 0 < p θ) (hd : DifferentiableAt ℝ p θ) :
    Tendsto (scaledBin p θ) (𝓝[≠] (0 : ℝ)) (𝓝 ((deriv p θ)^2 / p θ / 8)) := by
  have hroot := (hd.hasDerivAt.sqrt hp.ne').tendsto_slope_zero
  have hsq := (hroot.pow 2).div_const 2
  have rhs : (deriv p θ / (2 * Real.sqrt (p θ)))^2 / 2 = (deriv p θ)^2 / p θ / 8 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hp.le]
    ring
  rw [rhs] at hsq
  convert hsq using 1
  funext δ
  simp only [scaledBin, smul_eq_mul, div_eq_mul_inv, mul_pow, inv_pow]
  ring

-- ZH 对任意有限分箱的单参数概率族，在参考角各分箱严格为正且逐分箱可微时，式（5）的 d_H² 除以非零角差平方趋于参考角经典 Fisher 信息的八分之一。这给出式（30）的理想局部二阶系数。
theorem positiveSupport {ι : Type*} [Fintype ι] (p : ℝ → ι → ℝ) (θ : ℝ)
    (hp : ∀ i, 0 < p θ i) (hd : ∀ i, DifferentiableAt ℝ (fun u => p u i) θ) :
    Tendsto (fun δ => hellingerSq (p θ) (p (θ + δ)) / δ^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (classicalFisherAt p θ / 8)) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    positiveBin (fun u => p u i) θ (hp i) (hd i)
  convert h using 1
  · funext δ
    simp only [hellingerSq, scaledBin, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp only [classicalFisherAt, Finset.sum_div]

-- ZH 对任意参考概率为零且位移后概率非负的分箱，归一化的 Hellinger 单项化为位移后概率除以两倍步长平方。
theorem zeroBin (p : ℝ → ℝ) (θ δ : ℝ) (h0 : p θ = 0) (hp : 0 ≤ p (θ + δ)) :
    scaledBin p θ δ = p (θ + δ) / δ^2 / 2 := by
  simp [scaledBin, h0, Real.sq_sqrt hp]

-- ZH 若有限分箱中有参考概率为零的格，正格仍各贡献 Fisher 项的八分之一。若每个零格在近邻非负，且其概率除以步长平方趋于所给 L，则零格额外各贡献 L/2。
theorem withZeros {ι : Type*} [Fintype ι] (p : ℝ → ι → ℝ) (θ : ℝ) (L : ι → ℝ)
    (href : ∀ i, 0 ≤ p θ i)
    (hd : ∀ i, 0 < p θ i → DifferentiableAt ℝ (fun u => p u i) θ)
    (hnear : ∀ i, p θ i = 0 → ∀ᶠ δ in 𝓝[≠] (0 : ℝ), 0 ≤ p (θ + δ) i)
    (hzero : ∀ i, p θ i = 0 →
      Tendsto (fun δ => p (θ + δ) i / δ^2) (𝓝[≠] (0 : ℝ)) (𝓝 (L i))) :
    Tendsto (fun δ => hellingerSq (p θ) (p (θ + δ)) / δ^2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∑ i, if p θ i = 0 then L i / 2 else (deriv (fun u => p u i) θ)^2 / p θ i / 8)) := by
  have one (i : ι) :
      Tendsto (scaledBin (fun u => p u i) θ) (𝓝[≠] (0 : ℝ))
        (𝓝 (if p θ i = 0 then L i / 2 else (deriv (fun u => p u i) θ)^2 / p θ i / 8)) := by
    by_cases hi : p θ i = 0
    · rw [ite_eq_left hi]
      refine ((hzero i hi).div_const 2).congr' ?_
      filter_upwards [hnear i hi] with δ hδ
      exact (zeroBin (fun u => p u i) θ δ hi hδ).symm
    · rw [ite_eq_right hi]
      have hpos : 0 < p θ i := lt_of_le_of_ne (href i) (fun e => hi e.symm)
      exact positiveBin (fun u => p u i) θ hpos (hd i hpos)
  have hs := tendsto_finsetSum Finset.univ (fun i _ => one i)
  convert hs using 1
  funext δ
  simp only [hellingerSq, scaledBin, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

#print axioms positiveBin
#print axioms positiveSupport
#print axioms zeroBin
#print axioms withZeros
end
end HellingerExpansion
