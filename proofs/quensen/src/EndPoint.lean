import Evidence
import PhysicalAxis
import PulseCollective
noncomputable section
open Physical PulseCollective PulseEndToEnd PulseComplex
namespace EndPoint
set_option maxHeartbeats 1800000
variable {n : ℕ}

-- ZH 计数差算符用显式三能级传播回拉。第二个场景取方差，第七个场景在严格平衡频率下取二阶矩。
def longitudinal (ρ : MState (Basis n)) (t : Timing) :=
  expect ρ (pulledMoment 1 2940 t n 2) - expect ρ (pulledMoment 1 2940 t n 1)^2

def transverse (ρ : MState (Basis n)) (t : Timing) :=
  expect ρ (pulledMoment 6 (50000/17) t n 2)

def phase (t : Timing) := axisPhase t.firstPhase t.middlePhase t.firstRates t.firstGap

-- ZH 在理想平衡及相位零的读出下，负 X 轴的二阶矩与正 X 相同。
theorem readX (ρ : MState (Basis n)) (t : Timing) (h : phase t = 0) :
    transverse ρ t = expect ρ (J .x n * J .x n) := by
  have s := collectiveMoments 6 (50000/17) t (-spinX) ((balancedAxes t).1 h) n 2
  change pulledMoment 6 (50000/17) t n 2 = _ at s
  rw [transverse,s,collectiveNeg,pauliBasis.1,physicalCollective]
  simp [pow_two]

-- ZH 将任意 N 的三个理想读出窗口直接代入线性见证。相位分别为零和 π/2，理论只需完全可分假设。
theorem pulse28 (ρ : MState (Basis n)) (hn : 2 ≤ n) (z x y : Timing)
    (hx : phase x = 0) (hy : phase y = Real.pi/2) (hs : FullySep ρ) :
    0 ≤ ((n:ℝ)-1)*longitudinal ρ z - (transverse ρ x + transverse ρ y) + (n:ℝ)/2 := by
  unfold longitudinal transverse
  rw [longitudinalPhysical,transversePhysical x y hx hy]
  exact sep_bound28 (by omega) hs

-- ZH 对任意 N≥2，若同一态的两个正交赤道读出之和有下界，纵向方差有上界，并且最坏余量严格为正，则排除完全可分。
theorem robust (ρ : MState (Basis n)) (hn : 2 ≤ n) (z x y : Timing)
    (hx : phase x = 0) (hy : phase y = Real.pi/2) (L U : ℝ)
    (lo : L ≤ transverse ρ x + transverse ρ y) (hi : longitudinal ρ z ≤ U)
    (gap : ((n:ℝ)-1)*U < L - (n:ℝ)/2) : ¬ FullySep ρ := by
  intro h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv := mul_le_mul_of_nonneg_left hi (show 0 ≤ (n:ℝ)-1 by linarith)
  linarith [pulse28 ρ hn z x y hx hy h]

-- ZH 只测一横轴时，用额外的四分之一圈旋转对称和明确相位恢复 S。若同一物理态的理想读出等于论文十二粒子点值，则排除完全可分和十可生成。
theorem conditional12 (ρ : MState (Basis n)) (hn : n=12) (z x : Timing)
    (hx : phase x = 0) (hsym : QuarterTurnSymmetric ρ)
    (ht : transverse ρ x = 607/36) (hv : longitudinal ρ z = 27/406)
    (hp : |expect ρ (parity .z n)| = 25/29) :
    0 < D ρ ∧ xi2 ρ = 2673/101297 ∧ ¬ FullySep ρ ∧ ¬ Register.KP 10 ρ := by
  rw [readX ρ x hx] at ht
  rw [longitudinal,longitudinalPhysical] at hv
  have hs := (transverse_double hsym).1
  exact Evidence.conditional12 hn (by linarith) hv hp
end EndPoint
