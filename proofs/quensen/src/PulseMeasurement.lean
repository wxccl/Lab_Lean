import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PulseMeasurement
open scoped Matrix Kronecker BigOperators ComplexOrder
open Matrix
noncomputable section
set_option maxHeartbeats 1000000

section
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

def remainder (W : Matrix n k ℂ) := 1 - W * Wᴴ

-- ZH 若列嵌入 W 等距，则物理输出空间中其像的正交余投影自伴且幂等。
theorem orthogonalRemainder (W : Matrix n k ℂ) (hW : Wᴴ*W = 1) :
    (remainder W)ᴴ = remainder W ∧ remainder W * remainder W = remainder W := by
  have cancel : (W*Wᴴ)*(W*Wᴴ) = W*Wᴴ := by
    rw [Matrix.mul_assoc W Wᴴ (W*Wᴴ), ← Matrix.mul_assoc Wᴴ W Wᴴ, hW, Matrix.one_mul]
  exact ⟨by simp [remainder], by
    simp only [remainder, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, cancel]
    abel⟩

-- ZH 对任意等距 W 和自伴 M，二阶回拉与回拉后平方之差等于泄漏振幅的伴随乘自身，并因此半正。
theorem secondMomentLeakage (W : Matrix n k ℂ) (M : Matrix n n ℂ)
    (hW : Wᴴ*W = 1) (hM : Mᴴ=M) :
    let L := remainder W * M * W
    Wᴴ*(M*M)*W - (Wᴴ*M*W)*(Wᴴ*M*W) = Lᴴ*L ∧
      (Wᴴ*(M*M)*W - (Wᴴ*M*W)*(Wᴴ*M*W)).PosSemidef := by
  obtain ⟨hs, hi⟩ := orthogonalRemainder W hW
  dsimp only
  have h : Wᴴ*(M*M)*W - (Wᴴ*M*W)*(Wᴴ*M*W) =
      (remainder W * M * W)ᴴ * (remainder W * M * W) := by
    calc
      _ = Wᴴ*M*remainder W*M*W := by
        simp only [remainder, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Wᴴ*M*(remainder W*remainder W)*M*W := by rw [hi]
      _ = _ := by simp only [Matrix.conjTranspose_mul, hM, hs, Matrix.mul_assoc]
  exact ⟨h, h ▸ Matrix.posSemidef_conjTranspose_mul_self _⟩

-- ZH 若 M 与 A 由任意矩形嵌入 W 交织，则它们的每个非负整数次幂也通过 W 交织。
theorem powerIntertwines (W : Matrix n k ℂ) (M : Matrix n n ℂ) (A : Matrix k k ℂ)
    (h : M*W=W*A) (j : ℕ) : M^j*W=W*A^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

-- ZH 对任意等距 W，若 M 与 A 通过 W 交织，则对每个非负整数次幂，先对 M 求幂再回拉等于 A 的该次幂。
theorem pullbackPower (W : Matrix n k ℂ) (M : Matrix n n ℂ) (A : Matrix k k ℂ)
    (hW : Wᴴ*W=1) (h : M*W=W*A) (j : ℕ) : Wᴴ*M^j*W=A^j := by
  rw [Matrix.mul_assoc, powerIntertwines W M A h, ← Matrix.mul_assoc, hW, Matrix.one_mul]
end

/-- Each leaked component has probability 1/2, via an exact Gaussian rational amplitude. -/
def leakyEmbedding : Matrix (Fin 3) (Fin 2) ℂ :=
  let a := (1 + Complex.I)/2
  !![a,0;0,1;a,0]

def zDetector : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![-1/2,1/2,0]

-- ZH 反例中的两列正交且归一。在负逻辑基矢上真实二阶回拉为 1/8，而先回拉再平方为 1/16。
theorem leakyExample :
    leakyEmbeddingᴴ * leakyEmbedding = 1 ∧
    (leakyEmbeddingᴴ * (zDetector*zDetector) * leakyEmbedding) 0 0 = 1/8 ∧
    ((leakyEmbeddingᴴ * zDetector * leakyEmbedding)^ (2 : ℕ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1/16 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [leakyEmbedding, Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]
  · constructor <;>
      norm_num [pow_two, leakyEmbedding, zDetector, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.div_re, Complex.div_im, Complex.normSq_apply]

section
variable {α β x y : Type*}
  [Fintype α] [Fintype β] [Fintype x] [Fintype y]
  [DecidableEq x] [DecidableEq y]

-- ZH 对两部分任意各自交织的输出映射，张量积映射交织两部分观测之和。
theorem tensorSumIntertwines
    (W : Matrix α x ℂ) (V : Matrix β y ℂ)
    (M : Matrix α α ℂ) (S : Matrix β β ℂ) (A : Matrix x x ℂ) (B : Matrix y y ℂ)
    [DecidableEq α] [DecidableEq β]
    (hW : M*W=W*A) (hV : S*V=V*B) :
    (M ⊗ₖ 1 + 1 ⊗ₖ S) * (W ⊗ₖ V) =
      (W ⊗ₖ V) * (A ⊗ₖ 1 + 1 ⊗ₖ B) := by
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hW, hV]
end

#print axioms orthogonalRemainder
#print axioms secondMomentLeakage
#print axioms powerIntertwines
#print axioms pullbackPower
#print axioms leakyExample
#print axioms tensorSumIntertwines
end
end PulseMeasurement
