import PulseEndToEnd

namespace PulseIntertwining
open PulseComplex PulseEndToEnd
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1200000

-- ZH 对任意三行二列 W，若第三行全零，投影到固定的逻辑子空间后恢复 W。
theorem supportProjection (W : Matrix (Fin 3) (Fin 2) ℂ) (h : ∀ j, W 2 j = 0) :
    baseEmbedding * (baseEmbeddingᴴ*W) = W := by
  ext i j
  fin_cases i <;>
    simp [baseEmbedding, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, h]

-- ZH 物理数差对固定逻辑嵌入的作用等于嵌入前施加逻辑纵向自旋。
theorem projectedZ : physicalZ*baseEmbedding = baseEmbedding*spinZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [physicalZ, spinZ, baseEmbedding, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diagonal_apply]

-- ZH 对任意无辅助泄漏的等距三行二列 W，物理数差与完整回拉通过 W 交织。
theorem noLeakIntertwines (W : Matrix (Fin 3) (Fin 2) ℂ) (hi : Wᴴ*W=1)
    (hz : ∀ j, W 2 j=0) :
    physicalZ*W=W*(Wᴴ*physicalZ*W) := by
  let B := baseEmbeddingᴴ*W
  have support : baseEmbedding*B=W := supportProjection W hz
  have hb : Bᴴ = Wᴴ * baseEmbedding := by simp [B]
  have hb1 : Bᴴ*B=1 := by
    rw [hb, Matrix.mul_assoc, support, hi]
  have hb2 : B*Bᴴ=1 := mul_eq_one_comm.mp hb1
  have mz : physicalZ*W=baseEmbedding*(spinZ*B) := by
    conv_lhs => rw [← support, ← Matrix.mul_assoc, projectedZ, Matrix.mul_assoc]
  have az : Wᴴ * physicalZ * W = Bᴴ*(spinZ*B) := by
    rw [Matrix.mul_assoc, mz, ← Matrix.mul_assoc, ← hb]
  rw [mz, az, ← support]
  rw [Matrix.mul_assoc baseEmbedding B, ← Matrix.mul_assoc B Bᴴ, hb2, Matrix.one_mul]

-- ZH 对任意恒定共振时序参数与任意非负整数次幂，理想三门后的物理数差幂的回拉精确等于逻辑轴算符的同次幂。
theorem noLeakMoments (θ first middle last : ℝ) (freq nextFreq : Dynamics.Modes ℝ)
    (g h : ℝ) (k : ℕ) :
    let W := embedRun θ first middle last (freePhase freq g) (freePhase nextFreq h)
    Wᴴ*physicalZ^k*W=(readoutAxis θ (axisPhase first middle freq g))^k := by
  let W := embedRun θ first middle last (freePhase freq g) (freePhase nextFreq h)
  have hi := PulseBridge.runIsometry θ first middle last freq nextFreq g h
  have hl := noLeakIntertwines W hi (PulseBridge.noLeak _ _ _ _ _ _)
  rw [pullback θ first middle last freq nextFreq g h] at hl
  exact PulseMeasurement.pullbackPower W physicalZ _ hi hl k

-- ZH 对任意一组论文目标以及任意符合所定义恒定共振模型的参数，从生成元得到的逻辑嵌入等距。
theorem timelineIsometry (id : Fin 7) (middleRabiHz : Rat) (t : Timing) :
    let W := fromGenerators id middleRabiHz t
    Wᴴ*W=1 := by
  dsimp only [fromGenerators]
  split
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [baseEmbedding, Matrix.mul_apply, Fin.sum_univ_three]
  · have h (r : Dynamics.Modes ℂ) : threeStage (rotation id middleRabiHz) t r =
        run (rotation id middleRabiHz) t.firstPhase t.middlePhase t.finalPhase
          (freePhase t.firstRates t.firstGap) (freePhase t.secondRates t.secondGap) r := by
      simp only [threeStage, outerAsSwap, middleAsMix, freeAsDiagonal]
      rfl
    simp only [h]
    exact PulseBridge.runIsometry (rotation id middleRabiHz) t.firstPhase t.middlePhase t.finalPhase
      t.firstRates t.secondRates t.firstGap t.secondGap

#print axioms supportProjection
#print axioms projectedZ
#print axioms noLeakIntertwines
#print axioms noLeakMoments
#print axioms timelineIsometry
end
end PulseIntertwining
