import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace PulseBounds
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1000000

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Op" => Matrix ι ι ℂ

-- ZH 对于任意两对同型传播算符，若 A 和 D 的 Hilbert 空间诱导范数至多一，则 AB 与 CD 的差至多为两段误差之和。
theorem step (A B C D : Op) (hA : ‖A‖ ≤ 1) (hD : ‖D‖ ≤ 1) :
    ‖A*B - C*D‖ ≤ ‖A-C‖ + ‖B-D‖ := by
  have split : A*B - C*D = (A-C)*D + A*(B-D) := by noncomm_ring
  rw [split]
  calc
    ‖(A-C)*D + A*(B-D)‖ ≤ ‖(A-C)*D‖ + ‖A*(B-D)‖ := norm_add_le _ _
    _ ≤ ‖A-C‖*‖D‖ + ‖A‖*‖B-D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖A-C‖ + ‖B-D‖ := by
      simpa using add_le_add (mul_le_mul_of_nonneg_left hD (norm_nonneg (A-C)))
        (mul_le_mul_of_nonneg_right hA (norm_nonneg (B-D)))

def realized (steps : List (Op × Op)) : Op := (steps.map Prod.fst).prod
def nominal (steps : List (Op × Op)) : Op := (steps.map Prod.snd).prod
def totalError (steps : List (Op × Op)) : ℝ :=
  (steps.map (fun ab => ‖ab.1 - ab.2‖)).sum

-- ZH 对任意参考分段列表，若每段传播都收缩，则整列参考传播亦收缩。
theorem nominalContraction (steps : List (Op × Op)) (h : ∀ x ∈ steps, ‖x.2‖ ≤ 1) :
    ‖nominal steps‖ ≤ 1 := by
  induction steps with
  | nil =>
    change ‖(1 : Op)‖ ≤ 1
    rw [Matrix.cstar_norm_def (1 : Op), map_one]
    exact ContinuousLinearMap.norm_id_le
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change ‖x.2 * nominal xs‖ ≤ 1
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul hx hs (norm_nonneg _) zero_le_one)

-- ZH 对任意按共同分段组成的两列收缩传播，总传播的诱导范数误差不超过各段误差之和。
theorem telescope (steps : List (Op × Op)) (h : ∀ x ∈ steps, ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1) :
    ‖realized steps - nominal steps‖ ≤ totalError steps := by
  induction steps with
  | nil => simp [realized, nominal, totalError]
  | cons x xs ih =>
    have witness := nominalContraction xs (fun y hy => (h y (List.mem_cons_of_mem _ hy)).2)
    have left : ‖x.1‖ ≤ 1 := (h x List.mem_cons_self).1
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change ‖x.1 * realized xs - x.2 * nominal xs‖ ≤ ‖x.1-x.2‖ + totalError xs
    have step' := step x.1 (realized xs) x.2 (nominal xs) left witness
    exact step'.trans (add_le_add_right tail ‖x.1-x.2‖)

-- ZH 对任意同型收缩传播 U、V 和测量算符 M，回拉误差至多为 2‖M‖‖U−V‖，诱导范数取在 Hilbert 空间上。
theorem pullbackError (U V M : Op) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖Uᴴ*M*U - Vᴴ*M*V‖ ≤ 2*‖M‖*‖U-V‖ := by
  have split : Uᴴ*M*U - Vᴴ*M*V = (U-V)ᴴ*M*U + Vᴴ*M*(U-V) := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [split]
  calc
    _ ≤ ‖(U-V)ᴴ*M*U‖ + ‖Vᴴ*M*(U-V)‖ := norm_add_le _ _
    _ ≤ ‖(U-V)ᴴ‖ * ‖M‖ * ‖U‖ + ‖Vᴴ‖ * ‖M‖ * ‖U-V‖ := by
      refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
      · exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖U-V‖ * ‖M‖ * 1 + 1 * ‖M‖ * ‖U-V‖ := by
      simp only [Matrix.l2_opNorm_conjTranspose]
      gcongr
    _ = _ := by ring
end

-- ZH 对任意真实与近似保留样本，若两保留率均不小于 q>0，分子误差不超过 ηf，保留率误差不超过 ηA，且参考条件均值的绝对值至多 B，则条件均值误差至多 (ηf+BηA)/q。
theorem conditionalError (f r p s q ηf ηA B : ℝ) (qpos : 0 < q)
    (pge : q ≤ p) (sge : q ≤ s) (hf : |f-r| ≤ ηf) (ha : |p-s| ≤ ηA)
    (bound : |r/s| ≤ B) :
    |f/p-r/s| ≤ (ηf+B*ηA)/q := by
  have pp : 0 < p := lt_of_lt_of_le qpos pge
  have sp : 0 < s := lt_of_lt_of_le qpos sge
  have hB : 0 ≤ B := (abs_nonneg _).trans bound
  have hηf : 0 ≤ ηf := (abs_nonneg _).trans hf
  have hηA : 0 ≤ ηA := (abs_nonneg _).trans ha
  have identity : f/p-r/s = ((f-r) - (r/s)*(p-s))/p := by
    field_simp
    ring
  have hn : 0 ≤ ηf + B*ηA := by
    positivity
  rw [identity, abs_div, abs_of_pos pp]
  calc
    _ ≤ (|f-r| + |r/s| * |p-s|)/p := by
      apply (div_le_div_iff_of_pos_right pp).mpr
      simpa [abs_mul] using abs_sub_le (f-r) 0 ((r/s)*(p-s))
    _ ≤ (ηf + B*ηA)/p := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left hn qpos pge

-- ZH 对任意两组一阶、二阶矩，若两均值绝对值不超过 B，则方差差不超过二阶矩差加 2B 倍一阶矩差。
theorem varianceError (x y xx yy B : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |(xx-x^2) - (yy-y^2)| ≤ |xx-yy| + 2*B*|x-y| := by
  rw [show (xx-x^2) - (yy-y^2) = (xx-yy) - (x+y)*(x-y) by ring]
  have hsum : |x+y| ≤ 2*B := (abs_add_le x y).trans (by linarith)
  calc
    _ ≤ |xx-yy| + |(x+y)*(x-y)| := by
      simpa using abs_sub_le (xx-yy) 0 ((x+y)*(x-y))
    _ ≤ _ := by rw [abs_mul]; gcongr

#print axioms step
#print axioms nominalContraction
#print axioms telescope
#print axioms pullbackError
#print axioms conditionalError
#print axioms varianceError
end
end PulseBounds
