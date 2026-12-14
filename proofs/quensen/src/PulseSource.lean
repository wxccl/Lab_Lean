import Theory
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PulseSource
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1600000

def sech (ξ : ℝ) : ℝ := (Real.cosh ξ)⁻¹
def amplitude (n : ℕ) (ξ : ℝ) : ℂ :=
  Theory.coeff Complex.I (sech ξ : ℂ) (Real.tanh ξ : ℂ) n

-- ZH 对任意实压缩参数及配对数，旧递归系数在复数上的闭式恰为印刷式（1）的双曲函数振幅。
theorem amplitudeClosed (n : ℕ) (ξ : ℝ) :
    amplitude n ξ = ((-Complex.I * (Real.tanh ξ : ℂ))^n)/(Real.cosh ξ : ℂ) := by
  rw [amplitude, Theory.closed, div_eq_mul_inv, mul_comm]
  simp [sech]

-- ZH 对任意实压缩参数，sech² 加 tanh² 等于一。
theorem normIdentity (ξ : ℝ) : sech ξ ^ 2 + Real.tanh ξ ^ 2 = 1 := by
  rw [sech, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos ξ).ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq ξ]

-- ZH 对任意实压缩量和配对数，复振幅平方范数等于 sech² 乘所列几何幂。
theorem amplitudeMass (n : ℕ) (ξ : ℝ) :
    ‖amplitude n ξ‖^2 = sech ξ ^ 2 * (Real.tanh ξ ^ 2)^n := by
  rw [amplitude, Theory.closed, norm_mul, norm_pow, norm_mul]
  simp only [Complex.norm_real, norm_neg, Complex.norm_I, one_mul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [pow_mul, sq_abs]

-- ZH 对任意实压缩参数，所有配对扇区的复振幅平方范数之和收敛且等于一。
theorem infiniteNormalization (ξ : ℝ) : HasSum (fun n => ‖amplitude n ξ‖^2) 1 := by
  let R := Real.tanh ξ ^ 2
  have r0 : 0 ≤ R := sq_nonneg _
  have r1 : R < 1 := Real.tanh_sq_lt_one ξ
  have h := (hasSum_geometric_of_lt_one r0 r1).mul_left (sech ξ ^ 2)
  have id : sech ξ ^ 2 * (1-R)⁻¹ = 1 := by
    have e : sech ξ ^ 2 = 1-R := by linarith only [normIdentity ξ]
    rw [e, mul_inv_cancel₀ (by linarith)]
  simpa only [amplitudeMass, id, R] using h

-- ZH 对任意实压缩参数和截断阶 M，从第 M 个配对扇区开始的精确尾概率为 tanh(ξ)^(2M)。
theorem tailMass (ξ : ℝ) (M : ℕ) :
    HasSum (fun n => ‖amplitude (n+M) ξ‖^2) ((Real.tanh ξ ^ 2)^M) := by
  have h := (infiniteNormalization ξ).mul_left ((Real.tanh ξ ^ 2)^M)
  simp only [amplitudeMass, pow_add, mul_one] at h ⊢
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

-- ZH 对任意实压缩参数，旧有限概率账本和上述尾项相加等于一，且尾项随截断趋于零。
theorem finiteMassAndTail (ξ : ℝ) :
    (∀ M, Theory.mass (sech ξ) (Real.tanh ξ) M + (Real.tanh ξ ^ 2)^M = 1) ∧
      Tendsto (fun M : ℕ => (Real.tanh ξ ^ 2)^M) atTop (𝓝 0) := by
  exact ⟨Theory.finite_norm _ _ (normIdentity ξ),
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (Real.tanh_sq_lt_one ξ)⟩

-- ZH 对任意实压缩参数和任意截断阶，实际复振幅的前缀平方和等于旧有限概率账本。
theorem prefixMass (ξ : ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range M, ‖amplitude n ξ‖^2 =
      Theory.mass (sech ξ) (Real.tanh ξ) M := by
  induction M with
  | zero => simp [Theory.mass]
  | succ m ih => rw [Finset.sum_range_succ, ih, amplitudeMass, Theory.mass]

-- ZH 对任意实参数，双曲余弦和双曲正弦的真实导数分别是双曲正弦和双曲余弦。
theorem hyperbolicDerivatives (ξ : ℝ) :
    HasDerivAt Real.cosh (Real.sinh ξ) ξ ∧ HasDerivAt Real.sinh (Real.cosh ξ) ξ := by
  have hn : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-ξ)) ξ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-ξ)).comp ξ ((hasDerivAt_id ξ).neg)
  constructor
  · rw [show Real.cosh = (fun x => (Real.exp x + Real.exp (-x))/2) from funext Real.cosh_eq,
      Real.sinh_eq]
    simpa only [sub_eq_add_neg, Pi.add_apply] using ((Real.hasDerivAt_exp ξ).add hn).div_const 2
  · rw [show Real.sinh = (fun x => (Real.exp x - Real.exp (-x))/2) from funext Real.sinh_eq,
      Real.cosh_eq]
    simpa only [sub_neg_eq_add, Pi.sub_apply] using ((Real.hasDerivAt_exp ξ).sub hn).div_const 2

-- ZH 对任意实压缩参数，sech 的真实导数等于负的 sech 乘 tanh。
theorem sechDerivative (ξ : ℝ) :
    HasDerivAt sech (-(sech ξ)*Real.tanh ξ) ξ := by
  have h := (hyperbolicDerivatives ξ).1.inv (Real.cosh_pos ξ).ne'
  have eq : -(Real.sinh ξ) / Real.cosh ξ ^ 2 = -(sech ξ)*Real.tanh ξ := by
    rw [sech, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos ξ).ne']
  rw [← eq]
  exact h

-- ZH 对任意实压缩参数，tanh 的真实导数等于一减 tanh 的平方。
theorem tanhDerivative (ξ : ℝ) :
    HasDerivAt Real.tanh (1-Real.tanh ξ ^ 2) ξ := by
  have h := (hyperbolicDerivatives ξ).2.fun_div (hyperbolicDerivatives ξ).1 (Real.cosh_pos ξ).ne'
  have eq : (Real.cosh ξ * Real.cosh ξ - Real.sinh ξ * Real.sinh ξ)/Real.cosh ξ ^ 2 =
      1-Real.tanh ξ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos ξ).ne']
  rw [← eq, show Real.tanh = (fun x => Real.sinh x / Real.cosh x) from
    funext Real.tanh_eq_sinh_div_cosh]
  exact h

-- ZH 对任意实压缩参数和配对数，复系数作为实变量函数的真实导数等于旧 Theory 的递归导数。
theorem amplitudeDerivative (n : ℕ) (ξ : ℝ) :
    HasDerivAt (amplitude n) (Theory.deriv Complex.I (sech ξ : ℂ) (Real.tanh ξ : ℂ) n) ξ := by
  induction n with
  | zero =>
    change HasDerivAt (fun x : ℝ => (sech x : ℂ)) _ ξ
    simpa only [Theory.deriv, Complex.ofReal_neg, Complex.ofReal_mul] using
      (sechDerivative ξ).ofReal_comp
  | succ n ih =>
    have phaseD := ((tanhDerivative ξ).ofReal_comp).const_mul (-Complex.I)
    change HasDerivAt ((fun x : ℝ => -Complex.I * (Real.tanh x : ℂ)) * amplitude n) _ ξ
    simpa only [amplitude, Theory.deriv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow] using
      phaseD.mul ih

-- ZH 对任意实压缩参数，真空系数真实导数乘虚数单位等于一对粒子扇区的系数。
theorem vacuumODE (ξ : ℝ) :
    Complex.I * deriv (amplitude 0) ξ = amplitude 1 ξ := by
  rw [(amplitudeDerivative 0 ξ).deriv]
  exact Theory.boundary _ _ _

-- ZH 对任意自然数 n，旧阶梯系数递归中的计数指的是复数域中的同一自然数 n。
theorem ladderIndex (n : ℕ) : Theory.number (F := ℂ) n = (n : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Theory.number, ih, Nat.cast_succ]

-- ZH 对任意实压缩参数和非真空配对扇区 n+1，真实导数乘虚数单位等于相邻两扇区复系数乘各自阶梯因数之和。
theorem pairODE (ξ : ℝ) (n : ℕ) :
    Complex.I * deriv (amplitude (n+1)) ξ =
      ((n : ℂ)+2)*amplitude (n+2) ξ + ((n : ℂ)+1)*amplitude n ξ := by
  rw [(amplitudeDerivative (n+1) ξ).deriv]
  simpa only [amplitude, ladderIndex] using
    Theory.ladder Complex.I (sech ξ : ℂ) (Real.tanh ξ : ℂ) Complex.I_sq n

-- ZH 真空初值处，零对振幅为一，所有至少一对的复振幅等于零。
theorem vacuumInitial :
    amplitude 0 0 = 1 ∧ ∀ n, amplitude (n+1) 0 = 0 := by
  simpa [amplitude, sech] using Theory.vacuum Complex.I

-- ZH 若恒定角频率 Ω 将物理时间 t 转成压缩参数 Ωt，则复振幅的时间导数等于按压缩参数求导再乘 Ω。
theorem amplitudeTimeDerivative (Ω t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => amplitude n (Ω*s)) ((Ω : ℂ) * deriv (amplitude n) (Ω*t)) t := by
  have h : HasDerivAt (fun s : ℝ => Ω*s) Ω t := by
    simpa [id] using (hasDerivAt_id t).const_mul Ω
  simpa only [Function.comp_def, Complex.real_smul, (amplitudeDerivative n (Ω*t)).deriv] using
    (amplitudeDerivative n (Ω*t)).scomp t h

-- ZH 在任意恒定角频率 Ω 下，非真空系数的物理时间方程保留同样的相邻扇区阶梯权重，整体再乘 Ω。
theorem pairTimeODE (Ω t : ℝ) (n : ℕ) :
    Complex.I * deriv (fun s => amplitude (n+1) (Ω*s)) t =
      (Ω : ℂ)*(((n : ℂ)+2)*amplitude (n+2) (Ω*t) + ((n : ℂ)+1)*amplitude n (Ω*t)) := by
  rw [(amplitudeTimeDerivative Ω t (n+1)).deriv]
  rw [mul_left_comm, pairODE]

def nominalSpinHz : Rat := 22/10
def preparationSeconds : Rat := 120/1000
def statedBECAtoms : ℕ := 250
def magneticFieldGauss : Rat := 955/1000
def nominalSqueezing : ℝ := (2 * Real.pi * (nominalSpinHz : ℝ)) * preparationSeconds

-- ZH E1 中使用名义 2.2 Hz 及 120 ms，换成每秒角频率后，理想恒速模型的压缩参数 ξ 等于 66π/125；论文名义磁场 0.955 G 对应 0.0000955 T。
theorem preparationE1 : nominalSqueezing = (66:ℝ)/125*Real.pi ∧
    magneticFieldGauss/10000 = 955/10000000 := by
  constructor
  · norm_num [nominalSqueezing, nominalSpinHz, preparationSeconds]
    ring
  · decide +kernel

def gradientMs : Rat × Rat := (5/10, 65/10)
def illuminationMs : Rat × Rat := (10, 142/10)

-- ZH E5 的释放相对时间中，梯度为 6 ms，梯度结束后静置 3.5 ms，照明持续 4.2 ms，净化相对照明开始提前 2.5 ms 给出名义标记 7.5 ms。
theorem detectionE5 :
    gradientMs.2-gradientMs.1=6 ∧ illuminationMs.1-gradientMs.2=35/10 ∧
    illuminationMs.2-illuminationMs.1=42/10 ∧ illuminationMs.1-25/10=75/10 := by
  decide +kernel

#print axioms amplitudeClosed
#print axioms normIdentity
#print axioms amplitudeMass
#print axioms infiniteNormalization
#print axioms tailMass
#print axioms finiteMassAndTail
#print axioms prefixMass
#print axioms hyperbolicDerivatives
#print axioms sechDerivative
#print axioms tanhDerivative
#print axioms amplitudeDerivative
#print axioms vacuumODE
#print axioms ladderIndex
#print axioms pairODE
#print axioms vacuumInitial
#print axioms amplitudeTimeDerivative
#print axioms pairTimeODE
#print axioms preparationE1
#print axioms detectionE5
end
end PulseSource
