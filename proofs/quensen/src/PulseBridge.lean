import PulseComplex
import PulseGenerator
import PulseMeasurement

namespace PulseBridge
open PulseComplex
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000

-- ZH 给定任意实脉冲角和相位，常值共振生成元指数作用于受驱动两态时，所得两个分量与旧中门模型完全相同。
theorem resonantMiddle (θ φ : ℝ) (r : Dynamics.Modes ℂ) :
    NormedSpace.exp (PulseGenerator.resonantExponent (θ/2) (phase φ) (phase (-φ))) *ᵥ ![r.p,r.a] =
      let out := Dynamics.middle (Real.cos (θ/2) : ℂ) (Real.sin (θ/2) : ℂ) (u φ) (v φ) r
      ![out.p,out.a] := by
  rw [PulseGenerator.resonantExp _ _ _ (phaseUnitReverse _)]
  have uφ : u φ = Complex.I * phase (-φ) := by
    simp [u,v]
  ext i
  fin_cases i <;>
    simp [uφ, v, Dynamics.middle, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg]

-- ZH 给定任意外门相位，π 脉冲在受驱动两态上的指数作用与旧交换门的两个被驱动分量完全一致。
theorem resonantSwap (φ : ℝ) (r : Dynamics.Modes ℂ) :
    NormedSpace.exp (PulseGenerator.resonantExponent (Real.pi/2) (phase φ) (phase (-φ))) *ᵥ ![r.m,r.a] =
      let out := Dynamics.outer (u φ) (v φ) r
      ![out.m,out.a] := by
  rw [PulseGenerator.resonantExp _ _ _ (phaseUnitReverse _)]
  have uφ : u φ = Complex.I * phase (-φ) := by
    simp [u,v]
  ext i
  fin_cases i <;>
    simp [uφ, v, Dynamics.outer, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- ZH 若各模式自由演化的角频率为所给实数，则其实际常值生成元指数是旧自由段模型中相同的对角相因子。
theorem freeExponent (freq : Dynamics.Modes ℝ) (g : ℝ) :
    NormedSpace.exp (Matrix.diagonal ![((-(freq.m*g):ℝ):ℂ) * Complex.I,
      ((-(freq.p*g):ℝ):ℂ) * Complex.I, ((-(freq.a*g):ℝ):ℂ) * Complex.I]) =
    let d := freePhase freq g
    Matrix.diagonal ![d.m,d.p,d.a] := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [freePhase, phase, ← Complex.exp_eq_exp_ℂ]

-- ZH 在理想角度下，零混合给纵向自旋。平衡混合时相对相位零给负 x 轴，相对相位 π/2 给负 y 轴。
theorem referenceAxes (δ : ℝ) : readoutAxis 0 δ = spinZ ∧
    readoutAxis (Real.pi/2) 0 = -spinX ∧
    readoutAxis (Real.pi/2) (Real.pi/2) = -spinY := by
  simp [readoutAxis]

-- ZH 对任意门角、门相和自由段相因子，理想三门传播的逻辑输入在辅助态上的输出矩阵行全为零。
theorem noLeak (θ first middle last : ℝ) (d e : Dynamics.Modes ℂ) (j : Fin 2) :
    embedRun θ first middle last d e 2 j = 0 := by
  fin_cases j <;> simp [embedRun, run, PulseAlgebra.transfer]

-- ZH 整个理想序列的输出共轭等于用共轭段参数作用于输入态共轭。
theorem runDual (θ first middle last : ℝ) (d e r : Dynamics.Modes ℂ) :
    dual (run θ first middle last d e r) =
    PulseAlgebra.runFree (Real.cos (θ/2) : ℂ) (Real.sin (θ/2) : ℂ)
      (v first) (u first) (v middle) (u middle) (v last) (u last) (dual d) (dual e) (dual r) := by
  unfold run PulseAlgebra.runFree
  rw [outerDual, freeDual, middleDual, freeDual, outerDual]

-- ZH 对任意真实参数化的理想共振门及对角自由传播，三门在逻辑两态上的输出嵌入保持内积。
theorem runIsometry (θ first middle last : ℝ) (freq nextFreq : Dynamics.Modes ℝ) (g h : ℝ) :
    let W := embedRun θ first middle last (freePhase freq g) (freePhase nextFreq h)
    Wᴴ*W = 1 := by
  let d := freePhase freq g
  let e := freePhase nextFreq h
  let W := embedRun θ first middle last d e
  let c := (Real.cos (θ/2) : ℂ)
  let s := (Real.sin (θ/2) : ℂ)
  let input (j : Fin 2) : Dynamics.Modes ℂ := ⟨![1,0] j, ![0,1] j, 0⟩
  change Wᴴ*W = 1
  have dUnit (f : Dynamics.Modes ℝ) (t : ℝ) :
      let z := freePhase f t
      (dual z).m*z.m = 1 ∧ (dual z).p*z.p = 1 ∧ (dual z).a*z.a = 1 := by
    simp [freePhase, dual]
  have hc : c^2+s^2=1 := by
    dsimp [c,s]
    exact_mod_cast Real.cos_sq_add_sin_sq (θ/2)
  obtain ⟨dm,dp,da⟩ := dUnit freq g
  obtain ⟨em,ep,ea⟩ := dUnit nextFreq h
  ext i j
  have pair :
      (Wᴴ*W) i j = Dynamics.dot (dual (run θ first middle last d e (input i)))
        (run θ first middle last d e (input j)) := by
    obtain ⟨mi,pi⟩ := embedEntries θ first middle last d e i
    obtain ⟨mj,pj⟩ := embedEntries θ first middle last d e j
    simp only [W, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      mi, pi, mj, pj, noLeak, star_zero, zero_mul, add_zero]
    simp [input, Dynamics.dot, dual, run, PulseAlgebra.transfer]
  rw [pair, runDual]
  change Dynamics.dot
      (PulseAlgebra.runFree c s (v first) (u first) (v middle) (u middle) (v last) (u last)
        (dual d) (dual e) (dual (input i)))
      (PulseAlgebra.runFree c s (u first) (v first) (u middle) (v middle) (u last) (v last)
        d e (input j)) = _
  rw [PulseAlgebra.runPairing _ _ _ _ _ _ _ _ _ _ _ _ _ _ (uv first) (uv middle) (uv last)
    hc dm dp da em ep ea]
  fin_cases i <;> fin_cases j <;> simp [input, Dynamics.dot, dual]

-- ZH 对两个正交赤道驱动轴，顺序会改变生成元乘积，因而只知累计脉冲面积不足以替代有序乘积。
theorem orthogonalNoncommutation : spinX * spinY ≠ spinY * spinX := by
  intro h
  have diagEq := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  norm_num [spinX, spinY, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply] at diagEq

#print axioms resonantMiddle
#print axioms resonantSwap
#print axioms freeExponent
#print axioms referenceAxes
#print axioms noLeak
#print axioms runDual
#print axioms runIsometry
#print axioms orthogonalNoncommutation
end
end PulseBridge
