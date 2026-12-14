import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PulseAlgebra

namespace PulseComplex
open Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 1600000

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

-- ZH 任意两实数相位相加对应其单位复相因子的乘积。
theorem phaseAdd (t u : ℝ) : phase (t + u) = phase t * phase u := by
  simp [phase, add_mul, Complex.exp_add]

-- ZH 对任意实数相位，复相因子的共轭对应相反相位。
@[simp] theorem phaseStar (t : ℝ) : star (phase t) = phase (-t) := by
  simp [phase, ← Complex.exp_conj]

-- ZH 任意实数相位因子与其复共轭的乘积等于一。
@[simp] theorem phaseUnit (t : ℝ) : phase (-t) * phase t = 1 := by
  rw [← phaseAdd]
  simp [phase]

-- ZH 相因子与其共轭的乘积也可反序相乘，结果等于一。
@[simp] theorem phaseUnitReverse (t : ℝ) : phase t * phase (-t) = 1 := by
  rw [mul_comm, phaseUnit]

-- ZH 任意实相位因子等于该角的余弦加 i 乘该角的正弦。
theorem phaseTrig (t : ℝ) : phase t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  simp [phase, Complex.exp_mul_I]

-- ZH 无论相位是多少，额外增加任意整数圈保持复相因子不变。
theorem phaseWrap (t : ℝ) (k : ℤ) : phase (t + (k : ℝ) * (2 * Real.pi)) = phase t := by
  rw [phaseAdd]
  have h : phase ((k : ℝ) * (2 * Real.pi)) = 1 := by
    simpa [phase, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k
  rw [h, mul_one]

def v (t : ℝ) : ℂ := -Complex.I * phase t
def u (t : ℝ) : ℂ := star (v t)

-- ZH 每个交换相因子的对偶就是复共轭，并且两者乘积等于一。
@[simp] theorem uv (t : ℝ) : u t * v t = 1 := by
  simp only [u, v, star_mul, star_neg, Complex.star_def, Complex.conj_I]
  rw [show (starRingEnd ℂ) (phase t) = phase (-t) from phaseStar t]
  calc
    phase (-t) * -(-Complex.I) * (-Complex.I * phase t) =
        -(Complex.I * Complex.I) * (phase (-t) * phase t) := by ring
    _ = 1 := by simp [Complex.I_mul_I]

-- ZH 按各模式的角频率在自由段取负相位，空闲段的对偶为逐模式复共轭。
def freePhase (freq : Dynamics.Modes ℝ) (duration : ℝ) : Dynamics.Modes ℂ :=
  ⟨phase (-(freq.m * duration)), phase (-(freq.p * duration)), phase (-(freq.a * duration))⟩

def dual (r : Dynamics.Modes ℂ) : Dynamics.Modes ℂ := ⟨star r.m, star r.p, star r.a⟩

-- ZH 对任意各模复振幅，交换门与逐分量取共轭可交换，若交换参数同时取共轭。
theorem outerDual (t : ℝ) (r : Dynamics.Modes ℂ) :
    dual (Dynamics.outer (u t) (v t) r) = Dynamics.outer (v t) (u t) (dual r) := by
  simp [dual, Dynamics.outer, u, mul_comm]

-- ZH 对任意各模复振幅和门角，混合门与逐分量取共轭可交换，若交换参数同时取共轭。
theorem middleDual (θ t : ℝ) (r : Dynamics.Modes ℂ) :
    dual (Dynamics.middle (Real.cos (θ/2) : ℂ) (Real.sin (θ/2) : ℂ) (u t) (v t) r) =
    Dynamics.middle (Real.cos (θ/2) : ℂ) (Real.sin (θ/2) : ℂ) (v t) (u t) (dual r) := by
  simp [dual, Dynamics.middle, u, -Complex.ofReal_cos, -Complex.ofReal_sin, mul_comm]

-- ZH 对任意各模复振幅，对角传播与取共轭可交换，若各模传播因子也取共轭。
theorem freeDual (d r : Dynamics.Modes ℂ) :
    dual (PulseAlgebra.free d r) = PulseAlgebra.free (dual d) (dual r) := by
  simp [dual, PulseAlgebra.free]

def axisPhase (first middle : ℝ) (freq : Dynamics.Modes ℝ) (duration : ℝ) : ℝ :=
  middle - first + (freq.a - freq.p) * duration

-- ZH 在任意首、中门相位和第一段自由频率及长度下，数差左上交叉项的复相位正好是 δ。
theorem readoutPhase (first middle : ℝ) (freq : Dynamics.Modes ℝ) (duration : ℝ) :
    u first * v middle * (dual (freePhase freq duration)).a *
      (freePhase freq duration).p = phase (axisPhase first middle freq duration) := by
  simp only [u, v, star_mul, star_neg, Complex.star_def, Complex.conj_I, freePhase, dual,
    ← show ∀ t : ℝ, phase (-t) = (starRingEnd ℂ) (phase t) from fun t => (phaseStar t).symm]
  calc
    phase (-first) * -(-Complex.I) * (-Complex.I * phase middle) *
        phase (-(-(freq.a * duration))) * phase (-(freq.p * duration)) =
      -(Complex.I * Complex.I) *
        (phase (-first) * phase middle * phase (freq.a * duration) *
          phase (-(freq.p * duration))) := by rw [neg_neg]; ring
    _ = _ := by
      rw [Complex.I_mul_I, neg_neg, one_mul]
      simp only [← phaseAdd]
      congr 1
      unfold axisPhase
      ring

-- ZH 右下交叉项的复相位为左上交叉项的共轭。
theorem readoutPhaseConjugate (first middle : ℝ) (freq : Dynamics.Modes ℝ) (duration : ℝ) :
    v first * u middle * (freePhase freq duration).a *
      (dual (freePhase freq duration)).p = phase (-axisPhase first middle freq duration) := by
  rw [← phaseStar, ← readoutPhase]
  simp [u, dual, mul_comm]

def spinX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1/2; 1/2, 0]
def spinY : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I/2; -Complex.I/2, 0]
def spinZ : Matrix (Fin 2) (Fin 2) ℂ := !![-1/2, 0; 0, 1/2]
def physicalZ : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![-1/2, 1/2, 0]

def readoutAxis (θ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • spinZ -
    (Real.sin θ : ℂ) • ((Real.cos δ : ℂ) • spinX + (Real.sin δ : ℂ) • spinY)

def run (θ first middle last : ℝ) (d e : Dynamics.Modes ℂ) (r : Dynamics.Modes ℂ) :=
  PulseAlgebra.runFree (Real.cos (θ/2) : ℂ) (Real.sin (θ/2) : ℂ)
    (u first) (v first) (u middle) (v middle) (u last) (v last) d e r

def embedRun (θ first middle last : ℝ) (d e : Dynamics.Modes ℂ) :
    Matrix (Fin 3) (Fin 2) ℂ :=
  let x := run θ first middle last d e ⟨1,0,0⟩
  let y := run θ first middle last d e ⟨0,1,0⟩
  !![x.m, y.m; x.p, y.p; x.a, y.a]

-- ZH 回拉使用的传播矩阵在任意列 j 的前两行分别是逻辑基矢 j 传播后的负模式及正模式振幅。
theorem embedEntries (θ first middle last : ℝ) (d e : Dynamics.Modes ℂ) (j : Fin 2) :
    let r := run θ first middle last d e ⟨![1,0] j, ![0,1] j, 0⟩
    embedRun θ first middle last d e 0 j = r.m ∧
      embedRun θ first middle last d e 1 j = r.p := by
  fin_cases j <;> exact ⟨rfl, rfl⟩

-- ZH 对任意逻辑输入，理想时序得到的输出向量矩阵作用与旧门模型相同。
theorem embedRunAction (θ first middle last : ℝ) (d e : Dynamics.Modes ℂ) (m p : ℂ) :
    embedRun θ first middle last d e *ᵥ ![m,p] =
    let q := run θ first middle last d e ⟨m,p,0⟩
    ![q.m,q.p,q.a] := by
  ext i
  fin_cases i <;>
    simp [embedRun, run, PulseAlgebra.transfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

-- ZH 对任意两个逻辑输入基矢，回拉矩阵的元素是传播后输出向量间的带权共轭内积。
theorem pullEntry (w : Matrix (Fin 3) (Fin 2) ℂ) (i j : Fin 2) :
    (wᴴ * physicalZ * w) i j =
    (star (w 1 i) * w 1 j - star (w 0 i) * w 0 j) / 2 := by
  simp [physicalZ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
  ring

-- ZH 对任意实门角、门起相、两段自由时间和每段模式角频率，理想三门的整张逻辑读出矩阵等于所指定的自旋轴组合。
theorem pullback (θ first middle last : ℝ) (freq nextFreq : Dynamics.Modes ℝ) (g h : ℝ) :
    let w := embedRun θ first middle last (freePhase freq g) (freePhase nextFreq h)
    wᴴ * physicalZ * w = readoutAxis θ (axisPhase first middle freq g) := by
  let d := freePhase freq g
  let e := freePhase nextFreq h
  let w := embedRun θ first middle last d e
  let δ := axisPhase first middle freq g
  change wᴴ * physicalZ * w = readoutAxis θ δ
  have dp : (dual d).p * d.p = 1 := by simp [d, dual, freePhase]
  have da : (dual d).a * d.a = 1 := by simp [d, dual, freePhase]
  have ep : (dual e).p * e.p = 1 := by simp [e, dual, freePhase]
  have ea : (dual e).a * e.a = 1 := by simp [e, dual, freePhase]
  let c := (Real.cos (θ/2) : ℂ)
  let s := (Real.sin (θ/2) : ℂ)
  have cosθ : c^2-s^2 = (Real.cos θ : ℂ) := by
    have z := Real.cos_two_mul' (θ/2)
    rw [show 2 * (θ/2) = θ by ring] at z
    dsimp [c, s]
    exact_mod_cast z.symm
  have sinθ : 2*c*s = (Real.sin θ : ℂ) := by
    have z := Real.sin_two_mul (θ/2)
    rw [show 2 * (θ/2) = θ by ring] at z
    rw [mul_right_comm] at z
    dsimp [c, s]
    exact_mod_cast z.symm
  have pair (i j : Fin 2) :
      (wᴴ * physicalZ * w) i j =
      ((c^2-s^2)*(![0,1] i * ![0,1] j - ![1,0] i * ![1,0] j) -
        2*c*s*(phase δ * ![1,0] i * ![0,1] j + phase (-δ) * ![0,1] i * ![1,0] j)) / 2 := by
    rw [pullEntry]
    obtain ⟨mi, pi⟩ := embedEntries θ first middle last d e i
    obtain ⟨mj, pj⟩ := embedEntries θ first middle last d e j
    change (star (embedRun θ first middle last d e 1 i) * embedRun θ first middle last d e 1 j -
      star (embedRun θ first middle last d e 0 i) * embedRun θ first middle last d e 0 j) / 2 = _
    rw [mi, pi, mj, pj]
    have alg := PulseAlgebra.observable c s (u first) (v first) (u middle) (v middle)
      (u last) (v last) (![1,0] i) (![0,1] i) (![1,0] j) (![0,1] j)
      d (dual d) e (dual e) (uv first) (uv middle) (uv last) dp da ep ea
    rw [readoutPhase first middle freq g, readoutPhaseConjugate first middle freq g] at alg
    have adj (m p : ℂ) (hm : star m = m) (hp : star p = p) :
        dual (run θ first middle last d e ⟨m,p,0⟩) =
        PulseAlgebra.runFree c s (v first) (u first) (v middle) (u middle) (v last) (u last)
          (dual d) (dual e) ⟨m,p,0⟩ := by
      unfold run PulseAlgebra.runFree
      rw [outerDual, freeDual, middleDual, freeDual, outerDual]
      simp [dual, hm, hp, c, s]
    have miReal : star (![1,0] i : ℂ) = ![1,0] i := by fin_cases i <;> simp
    have piReal : star (![0,1] i : ℂ) = ![0,1] i := by fin_cases i <;> simp
    rw [← adj _ _ miReal piReal] at alg
    exact congrArg (fun z : ℂ => z / 2) alg
  ext i j
  rw [pair, cosθ, sinθ, phaseTrig, phaseTrig]
  fin_cases i <;> fin_cases j <;>
    simp [readoutAxis, spinX, spinY, spinZ, Real.cos_neg, Real.sin_neg] <;>
    ring

#print axioms phaseAdd
#print axioms phaseStar
#print axioms phaseUnit
#print axioms phaseUnitReverse
#print axioms phaseTrig
#print axioms phaseWrap
#print axioms uv
#print axioms outerDual
#print axioms middleDual
#print axioms freeDual
#print axioms readoutPhase
#print axioms readoutPhaseConjugate
#print axioms embedEntries
#print axioms embedRunAction
#print axioms pullEntry
#print axioms pullback
end
end PulseComplex
