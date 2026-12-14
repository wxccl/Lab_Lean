import PulseTimeline
import PulseBridge

namespace PulseEndToEnd
open PulseComplex
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000

structure Timing where
  firstPhase : ℝ
  middlePhase : ℝ
  finalPhase : ℝ
  firstGap : ℝ
  secondGap : ℝ
  firstRates : Dynamics.Modes ℝ
  secondRates : Dynamics.Modes ℝ

def mixingWidth (id : Fin 7) : Rat :=
  (((PulseTimeline.target id).filter (·.gate == .mixing)).map PulseTimeline.Target.effectiveUs).sum

def rotation (id : Fin 7) (middleRabiHz : Rat) : ℝ :=
  (PulseTimeline.angleOverPi middleRabiHz (mixingWidth id) : ℝ) * Real.pi

def outerEvolve (φ : ℝ) (r : Dynamics.Modes ℂ) : Dynamics.Modes ℂ :=
  let q := NormedSpace.exp (PulseGenerator.resonantExponent (Real.pi/2)
    (phase φ) (phase (-φ))) *ᵥ ![r.m,r.a]
  ⟨q 0, r.p, q 1⟩

def middleEvolve (θ φ : ℝ) (r : Dynamics.Modes ℂ) : Dynamics.Modes ℂ :=
  let q := NormedSpace.exp (PulseGenerator.resonantExponent (θ/2)
    (phase φ) (phase (-φ))) *ᵥ ![r.p,r.a]
  ⟨r.m, q 0, q 1⟩

def freeEvolve (f : Dynamics.Modes ℝ) (g : ℝ) (r : Dynamics.Modes ℂ) : Dynamics.Modes ℂ :=
  let q := NormedSpace.exp (Matrix.diagonal ![((-(f.m*g):ℝ):ℂ) * Complex.I,
    ((-(f.p*g):ℝ):ℂ) * Complex.I, ((-(f.a*g):ℝ):ℂ) * Complex.I]) *ᵥ ![r.m,r.p,r.a]
  ⟨q 0,q 1,q 2⟩

-- ZH 对任意实角、门相和输入态，由定义的常值生成元指数求得的外门等于代数交换门。
theorem outerAsSwap (φ : ℝ) (r : Dynamics.Modes ℂ) :
    outerEvolve φ r = Dynamics.outer (u φ) (v φ) r := by
  simp [outerEvolve, PulseBridge.resonantSwap, Dynamics.outer]

-- ZH 对任意实角、门相和输入态，由定义的常值生成元指数求得的中门等于代数混合门。
theorem middleAsMix (θ φ : ℝ) (r : Dynamics.Modes ℂ) :
    middleEvolve θ φ r =
    Dynamics.middle (Real.cos (θ/2) : ℂ) (Real.sin (θ/2) : ℂ) (u φ) (v φ) r := by
  rw [middleEvolve, PulseBridge.resonantMiddle]
  rfl

-- ZH 对任意实各模式角频率、自由持续时间和输入态，自由段指数作用等于各模式乘各自相因子。
theorem freeAsDiagonal (f : Dynamics.Modes ℝ) (g : ℝ) (r : Dynamics.Modes ℂ) :
    freeEvolve f g r = PulseAlgebra.free (freePhase f g) r := by
  rw [freeEvolve, PulseBridge.freeExponent]
  simp [PulseAlgebra.free, Matrix.mulVec_diagonal]

def threeStage (θ : ℝ) (t : Timing) (r : Dynamics.Modes ℂ) :=
  outerEvolve t.finalPhase
    (freeEvolve t.secondRates t.secondGap
      (middleEvolve θ t.middlePhase
        (freeEvolve t.firstRates t.firstGap (outerEvolve t.firstPhase r))))

def baseEmbedding : Matrix (Fin 3) (Fin 2) ℂ := !![1,0;0,1;0,0]

def fromGenerators (id : Fin 7) (middleRabiHz : Rat) (t : Timing) :
    Matrix (Fin 3) (Fin 2) ℂ :=
  if (PulseTimeline.target id).isEmpty then baseEmbedding else
    let p := threeStage (rotation id middleRabiHz) t ⟨1,0,0⟩
    let q := threeStage (rotation id middleRabiHz) t ⟨0,1,0⟩
    !![p.m,q.m;p.p,q.p;p.a,q.a]

-- ZH 对任意一组论文场景、恒定中门拉比频率、各门起相和两段自由传播，按有效宽度取角度后，由各段哈密顿量指数串联并回拉的矩阵等于右侧自旋测量。空序列给纵向自旋，其他序列由实际模型相位与面积决定。
theorem timelineToReadout (id : Fin 7) (middleRabiHz : Rat) (t : Timing) :
    let W := fromGenerators id middleRabiHz t
    Wᴴ * physicalZ * W =
      if (PulseTimeline.target id).isEmpty then spinZ else
        readoutAxis (rotation id middleRabiHz)
          (axisPhase t.firstPhase t.middlePhase t.firstRates t.firstGap) := by
  dsimp only [fromGenerators]
  split
  · ext i j
    fin_cases i <;> fin_cases j <;> rw [pullEntry] <;>
      norm_num [baseEmbedding, spinZ]
  · have h (r : Dynamics.Modes ℂ) : threeStage (rotation id middleRabiHz) t r =
        run (rotation id middleRabiHz) t.firstPhase t.middlePhase t.finalPhase
          (freePhase t.firstRates t.firstGap) (freePhase t.secondRates t.secondGap) r := by
      simp only [threeStage, outerAsSwap, middleAsMix, freeAsDiagonal]
      rfl
    simp only [h]
    exact pullback (rotation id middleRabiHz) t.firstPhase t.middlePhase t.finalPhase
      t.firstRates t.secondRates t.firstGap t.secondGap

-- ZH 第二组目标中没有混合有效宽度，任意中门名义频率及理想外门相位下的输入态数差测量都等于纵向自旋。
theorem longitudinalScenario (middleRabiHz : Rat) (t : Timing) :
    let W := fromGenerators 1 middleRabiHz t
    Wᴴ * physicalZ * W = spinZ := by
  have h := timelineToReadout 1 middleRabiHz t
  have hz : mixingWidth 1 = 0 := by decide +kernel
  simpa [rotation, hz, PulseTimeline.angleOverPi, PulseTimeline.target, readoutAxis] using h

-- ZH 第七组在名义 2940 Hz 下的转角为 2499π/5000；若同一宽度下采用理想平衡所需的 50000/17 Hz，则转角严格为 π/2。
theorem balancedScenarioAngles : rotation 6 2940 = (2499:ℝ)/5000 * Real.pi ∧
    rotation 6 (50000/17) = Real.pi/2 := by
  have hn : PulseTimeline.angleOverPi 2940 (mixingWidth 6) = 2499/5000 := by decide +kernel
  have hb : PulseTimeline.angleOverPi (50000/17) (mixingWidth 6) = 1/2 := by decide +kernel
  constructor
  · rw [rotation, hn]
    norm_num
  · rw [rotation, hb]
    push_cast
    ring

#print axioms outerAsSwap
#print axioms middleAsMix
#print axioms freeAsDiagonal
#print axioms timelineToReadout
#print axioms longitudinalScenario
#print axioms balancedScenarioAngles
end
end PulseEndToEnd
