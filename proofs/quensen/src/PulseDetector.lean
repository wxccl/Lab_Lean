import PulseMeasurement
import PulseIntertwining
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

namespace PulseDetector
open scoped Matrix ComplexOrder BigOperators
open Matrix
noncomputable section

section
variable {n k x y : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

def physicalBin [DecidableEq x] (tag : n → x) (b : x) : Matrix n n ℂ :=
  diagonal (fun i => if tag i = b then 1 else 0)

-- ZH 对任意有限输出基底的分箱映射，任意分箱投影自伴幂等，不同分箱的投影乘积为零。
theorem binsOrthogonal [DecidableEq x] (tag : n → x) (a b : x) :
    (physicalBin tag a)ᴴ = physicalBin tag a ∧
      physicalBin tag a * physicalBin tag b = if a=b then physicalBin tag a else 0 := by
  constructor
  · simp [physicalBin, apply_ite]
  · by_cases h : a=b
    · subst b
      simp only [physicalBin, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      split <;> simp_all
    · simp only [ite_eq_right h, physicalBin, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
      congr 1
      funext i
      by_cases ha : tag i=a <;> by_cases hb : tag i=b <;> simp_all

def recordedEffect (tag : n → x) (C : y → x → ℝ) (W : Matrix n k ℂ) (b : y) :
    Matrix k k ℂ :=
  Wᴴ * diagonal (fun i => (C b (tag i) : ℂ)) * W

-- ZH 对任意非负记录核和任意输出映射，每个记录分箱回拉所得的效应半正。
omit [Fintype k] [DecidableEq k] in
theorem effectPositive (tag : n → x) (C : y → x → ℝ) (W : Matrix n k ℂ)
    (h : ∀ a b, 0 ≤ C a b) (a : y) : (recordedEffect tag C W a).PosSemidef := by
  have dp : (diagonal (fun i => (C a (tag i) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (h a (tag i)))
  exact dp.conjTranspose_mul_mul_same W

-- ZH 对任意有限记录分箱、列和为一的实核和等距输入映射，各记录效应之和等于逻辑单位算符。
omit [Fintype k] in
theorem effectNormalized [Fintype y] (tag : n → x) (C : y → x → ℝ) (W : Matrix n k ℂ)
    (h : ∀ b, ∑ a, C a b = 1) (hW : Wᴴ*W=1) : ∑ a, recordedEffect tag C W a = 1 := by
  have hd : ∑ a, diagonal (fun i => (C a (tag i) : ℂ)) = (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact_mod_cast h (tag i)
    · simp [Matrix.sum_apply, hij]
  simp only [recordedEffect, ← Matrix.sum_mul, ← Matrix.mul_sum, hd, Matrix.mul_one, hW]

-- ZH 对任意迹为一的输入密度矩阵，只要记录效应归一，按 Born 公式计算的记录概率之和也严格为一。
theorem traceNormalized [Fintype y] (tag : n → x) (C : y → x → ℝ) (W : Matrix n k ℂ)
    (ρ : Matrix k k ℂ) (hρ : ρ.trace = 1)
    (h : ∀ b, ∑ a, C a b = 1) (hW : Wᴴ*W=1) :
    ∑ a, (ρ * recordedEffect tag C W a).trace = 1 := by
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, effectNormalized tag C W h hW, Matrix.mul_one, hρ]

end

-- ZH 对任意论文目标和理想共振时序参数，若所有记录分箱组成的核各列非负且和为一，则从时序生成元指数回拉所得的全部记录效应半正，且总和为逻辑单位算符。
theorem timelineEffects {x y : Type*} [Fintype y] (tag : Fin 3 → x) (C : y → x → ℝ)
    (id : Fin 7) (middleRabiHz : Rat) (t : PulseEndToEnd.Timing)
    (hp : ∀ a b, 0 ≤ C a b) (hn : ∀ b, ∑ a, C a b = 1) :
    let W := PulseEndToEnd.fromGenerators id middleRabiHz t
    (∀ a, (recordedEffect tag C W a).PosSemidef) ∧ ∑ a, recordedEffect tag C W a = 1 := by
  let W := PulseEndToEnd.fromGenerators id middleRabiHz t
  exact ⟨effectPositive tag C W hp,
    effectNormalized tag C W hn (PulseIntertwining.timelineIsometry id middleRabiHz t)⟩

def countPlus {N : ℕ} (occupation : Fin N → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i => occupation i = 1)).card

def twiceMagnetization (N r : ℕ) : ℤ := 2*(r : ℤ) - (N : ℤ)
def countParity (N r : ℕ) : ℤ := (-1)^(N-r)

-- ZH 对三粒子且正模式计数为零的分箱，磁量子数的两倍是 −3，负模式宇称是 −1。
theorem threeMinusBin : twiceMagnetization 3 0 = -3 ∧ countParity 3 0 = -1 := by
  decide +kernel

-- ZH 对任意 N 粒子和任意有效正模式数 r，轴反向使二倍磁化取负，平方保持相同。
theorem magnetizationFlip (N r : ℕ) (hr : r ≤ N) :
    twiceMagnetization N (N-r) = -twiceMagnetization N r ∧
      (twiceMagnetization N (N-r))^2 = (twiceMagnetization N r)^2 := by
  have hz : twiceMagnetization N (N-r) = -twiceMagnetization N r := by
    unfold twiceMagnetization
    omega
  exact ⟨hz, by rw [hz]; ring⟩

-- ZH 对任意 N 粒子和任意有效正模式数 r，反向后宇称等于原值乘 (−1)^N，奇 N 时反号。
theorem parityFlip (N r : ℕ) (hr : r ≤ N) :
    countParity N (N-r) = (-1)^N * countParity N r := by
  unfold countParity
  have hs : ∀ m : ℕ, ((-1:ℤ)^m)^2 = 1 := by
    intro m
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [show N-(N-r)=r by omega]
  calc
    ((-1:ℤ)^r) = ((-1:ℤ)^r) * (((-1:ℤ)^(N-r))^2) := by rw [hs, mul_one]
    _ = (((-1:ℤ)^r) * ((-1:ℤ)^(N-r))) * ((-1:ℤ)^(N-r)) := by ring
    _ = _ := by rw [← pow_add, show r+(N-r)=N by omega]

#print axioms binsOrthogonal
#print axioms effectPositive
#print axioms effectNormalized
#print axioms traceNormalized
#print axioms timelineEffects
#print axioms threeMinusBin
#print axioms magnetizationFlip
#print axioms parityFlip
end
end PulseDetector
