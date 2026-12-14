import PulseIntertwining
import PulseTensor
import Physical
import Mathlib.Tactic.NormNum

namespace PulseCollective
open PulseComplex PulseEndToEnd
open Matrix
open scoped Matrix Kronecker PauliMatrix
noncomputable section
set_option maxHeartbeats 1700000

abbrev Logical := Matrix (Fin 2) (Fin 2) ℂ
abbrev SingleEmbedding := Matrix (Fin 3) (Fin 2) ℂ
abbrev Output (n : ℕ) := PulseTensor.Basis (Fin 3) n

def singleSpin (a : Physical.Axis) : Logical := (1/2 : ℝ) • Physical.pauli a

-- ZH 在相同的负/正计算基序下，单粒子脉冲读出的三个自旋矩阵分别等于物理模块对应泡利矩阵的一半。
theorem pauliBasis : spinX = singleSpin .x ∧ spinY = singleSpin .y ∧ spinZ = singleSpin .z := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spinX, spinY, spinZ, singleSpin, Physical.pauli, PauliMatrix.pauliMatrix,
      Complex.real_smul, div_eq_mul_inv, mul_comm]

def manyEmbedding (W : SingleEmbedding) : (n : ℕ) → Matrix (Output n) (Physical.Basis n) ℂ
  | 0 => (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
  | n+1 => W ⊗ₖ manyEmbedding W n

def collectiveReadout (A : Logical) : (n : ℕ) → Matrix (Physical.Basis n) (Physical.Basis n) ℂ
  | 0 => 0
  | n+1 => A ⊗ₖ 1 + 1 ⊗ₖ collectiveReadout A n

def countZ : (n : ℕ) → Matrix (Output n) (Output n) ℂ
  | 0 => 0
  | n+1 => physicalZ ⊗ₖ 1 + 1 ⊗ₖ countZ n

-- ZH 对任意站点数，如果单粒子输出映射等距，其逐站点张量积也等距。
theorem manyIsometry (W : SingleEmbedding) (hw : Wᴴ*W=1) (n : ℕ) :
    (manyEmbedding W n)ᴴ * manyEmbedding W n = 1 := by
  induction n with
  | zero =>
    change (1 : Matrix PUnit.{1} PUnit.{1} ℂ)ᴴ * (1 : Matrix PUnit.{1} PUnit.{1} ℂ) =
      (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
    simp
  | succ n ih =>
    change (W ⊗ₖ manyEmbedding W n)ᴴ * (W ⊗ₖ manyEmbedding W n) = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hw, ih, Matrix.one_kronecker_one]

-- ZH 若单粒子物理数差和逻辑读出通过 W 交织，则任意大小的集体数差与集体逻辑读出由 W 的张量幂交织。
theorem manyIntertwines (W : SingleEmbedding) (A : Logical) (hw : physicalZ*W=W*A) (n : ℕ) :
    countZ n * manyEmbedding W n = manyEmbedding W n * collectiveReadout A n := by
  induction n with
  | zero =>
    change (0 : Matrix PUnit.{1} PUnit.{1} ℂ) * (1 : Matrix PUnit.{1} PUnit.{1} ℂ) =
      (1 : Matrix PUnit.{1} PUnit.{1} ℂ) * (0 : Matrix PUnit.{1} PUnit.{1} ℂ)
    simp
  | succ n ih =>
    exact PulseMeasurement.tensorSumIntertwines W (manyEmbedding W n)
      physicalZ (countZ n) A (collectiveReadout A n) hw ih

-- ZH 对任意站点数，把同一半泡利矩阵在每站点求和恰等于物理模块的集体自旋。
theorem physicalCollective (a : Physical.Axis) (n : ℕ) :
    collectiveReadout (singleSpin a) n = Physical.J a n := by
  induction n with
  | zero => simp [collectiveReadout, Physical.J, Physical.twiceJ]
  | succ n ih =>
    change (singleSpin a) ⊗ₖ _ + _ ⊗ₖ collectiveReadout (singleSpin a) n = Physical.J a (n+1)
    rw [ih]
    simp [singleSpin, Physical.J, Physical.twiceJ, smul_add,
      Matrix.smul_kronecker, Matrix.kronecker_smul]

-- ZH 对任意站点数，翻转局域读出轴符号使集体读出轴同样反号。
theorem collectiveNeg (A : Logical) (n : ℕ) :
    collectiveReadout (-A) n = -(collectiveReadout A n) := by
  induction n with
  | zero => simp [collectiveReadout]
  | succ n ih =>
    simp only [collectiveReadout, ih]
    ext i j
    simp [add_comm]

-- ZH 对任意论文场景和理想时序参数，单粒子生成元算出的输出嵌入第三行全零。
theorem timelineSupport (id : Fin 7) (rate : Rat) (t : Timing) (j : Fin 2) :
    fromGenerators id rate t 2 j = 0 := by
  unfold fromGenerators
  split
  · fin_cases j <;> rfl
  · have hs (r : Dynamics.Modes ℂ) : threeStage (rotation id rate) t r =
        run (rotation id rate) t.firstPhase t.middlePhase t.finalPhase
          (freePhase t.firstRates t.firstGap) (freePhase t.secondRates t.secondGap) r := by
      simp only [threeStage, outerAsSwap, middleAsMix, freeAsDiagonal]
      rfl
    simp only [hs]
    exact PulseBridge.noLeak _ _ _ _ _ _ j

-- ZH 若任意给定场景的单粒子回拉为 A，则对任意站点数与任意非负整数阶，在独立同驱动下的集体计数数差回拉是 A 的逐站点和的同次幂。
theorem collectiveMoments (id : Fin 7) (rate : Rat) (t : Timing) (A : Logical)
    (h : (fromGenerators id rate t)ᴴ * physicalZ * fromGenerators id rate t = A) (n k : ℕ) :
    let W := manyEmbedding (fromGenerators id rate t) n
    Wᴴ * countZ n ^ k * W = collectiveReadout A n ^ k := by
  let W := fromGenerators id rate t
  have hi := PulseIntertwining.timelineIsometry id rate t
  have hs := PulseIntertwining.noLeakIntertwines W hi (timelineSupport id rate t)
  rw [h] at hs
  exact PulseMeasurement.pullbackPower _ _ _ (manyIsometry W hi n)
    (manyIntertwines W A hs n) k

def pulledMoment (id : Fin 7) (rate : Rat) (t : Timing) (n k : ℕ) :
    Matrix (Physical.Basis n) (Physical.Basis n) ℂ :=
  let W := manyEmbedding (fromGenerators id rate t) n
  Wᴴ * countZ n ^ k * W

-- ZH 对任意站点数与任意固定扇区密度矩阵，在理想第二场景下，集体纵向实测模型的一阶、二阶配对导出的方差恰为物理见证使用的 V。
theorem longitudinalPhysical (rate : Rat) (t : Timing) (n : ℕ)
    (ρ : MState (Physical.Basis n)) :
    Physical.expect ρ (pulledMoment 1 rate t n 2) -
      Physical.expect ρ (pulledMoment 1 rate t n 1)^2 = Physical.V ρ := by
  have h1 := collectiveMoments 1 rate t spinZ (longitudinalScenario rate t) n 1
  have h2 := collectiveMoments 1 rate t spinZ (longitudinalScenario rate t) n 2
  change pulledMoment 1 rate t n 1 = _ at h1
  change pulledMoment 1 rate t n 2 = _ at h2
  rw [h1, h2, pauliBasis.2.2, physicalCollective]
  simp [Physical.V, pow_two]

-- ZH 对任意第七组平衡角参数，若有效相对相位是 δ，则回拉是相应赤道轴。δ 为零时是负 x，δ 为 π/2 时是负 y。
theorem balancedAxes (t : Timing) :
    let W := fromGenerators 6 (50000/17) t
    (axisPhase t.firstPhase t.middlePhase t.firstRates t.firstGap = 0 →
      Wᴴ * physicalZ * W = -spinX) ∧
    (axisPhase t.firstPhase t.middlePhase t.firstRates t.firstGap = Real.pi/2 →
      Wᴴ * physicalZ * W = -spinY) := by
  have h := timelineToReadout 6 (50000/17) t
  change (fromGenerators 6 (50000/17) t)ᴴ * physicalZ * fromGenerators 6 (50000/17) t =
    readoutAxis (rotation 6 (50000/17)) (axisPhase t.firstPhase t.middlePhase t.firstRates t.firstGap) at h
  rw [balancedScenarioAngles.2] at h
  exact ⟨fun hx => h.trans (hx.symm ▸ (PulseBridge.referenceAxes 0).2.1),
    fun hy => h.trans (hy.symm ▸ (PulseBridge.referenceAxes 0).2.2)⟩

-- ZH 对任意站点数和同一输入密度矩阵，若各有一次相对相位已证为零及 π/2 的理想平衡读出，则横向两个集体二阶矩之和等于物理见证的 S。
theorem transversePhysical (tx ty : Timing)
    (hx : axisPhase tx.firstPhase tx.middlePhase tx.firstRates tx.firstGap = 0)
    (hy : axisPhase ty.firstPhase ty.middlePhase ty.firstRates ty.firstGap = Real.pi/2)
    (n : ℕ) (ρ : MState (Physical.Basis n)) :
    Physical.expect ρ (pulledMoment 6 (50000/17) tx n 2) +
      Physical.expect ρ (pulledMoment 6 (50000/17) ty n 2) = Physical.S ρ := by
  have sx := collectiveMoments 6 (50000/17) tx (-spinX) ((balancedAxes tx).1 hx) n 2
  have sy := collectiveMoments 6 (50000/17) ty (-spinY) ((balancedAxes ty).2 hy) n 2
  change pulledMoment 6 (50000/17) tx n 2 = _ at sx
  change pulledMoment 6 (50000/17) ty n 2 = _ at sy
  rw [sx, sy, collectiveNeg, collectiveNeg, pauliBasis.1, pauliBasis.2.1,
    physicalCollective, physicalCollective]
  simp [Physical.S, pow_two]

#print axioms pauliBasis
#print axioms manyIsometry
#print axioms manyIntertwines
#print axioms physicalCollective
#print axioms collectiveNeg
#print axioms timelineSupport
#print axioms collectiveMoments
#print axioms longitudinalPhysical
#print axioms balancedAxes
#print axioms transversePhysical
end
end PulseCollective
