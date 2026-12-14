import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

namespace PulseTensor
open scoped Matrix Kronecker Matrix.Norms.Operator
open Matrix
noncomputable section
set_option maxHeartbeats 1400000

section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def leftLift : Matrix α α ℂ →+* Matrix (α × β) (α × β) ℂ where
  toFun A := A ⊗ₖ 1
  map_zero' := Matrix.zero_kronecker _
  map_one' := Matrix.one_kronecker_one
  map_add' A B := Matrix.add_kronecker A B _
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

def rightLift : Matrix β β ℂ →+* Matrix (α × β) (α × β) ℂ where
  toFun B := 1 ⊗ₖ B
  map_zero' := Matrix.kronecker_zero _
  map_one' := Matrix.one_kronecker_one
  map_add' A B := Matrix.kronecker_add _ A B
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

-- ZH 对任意两部分的局域生成元，独立提升到两部分张量空间后，左右生成元对易。
theorem commuteLift (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Commute (A ⊗ₖ (1 : Matrix β β ℂ)) ((1 : Matrix α α ℂ) ⊗ₖ B) := by
  show _ * _ = _ * _
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

-- ZH 对任意两个独立有限维系统，局域生成元之和的矩阵指数等于两个局域指数的张量积。
theorem independentExp (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    NormedSpace.exp (A ⊗ₖ 1 + 1 ⊗ₖ B) = NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  have cl : Continuous (leftLift (α := α) (β := β)) := by
    refine continuous_matrix fun i j => ?_
    change Continuous fun M : Matrix α α ℂ =>
      M i.1 j.1 * (1 : Matrix β β ℂ) i.2 j.2
    exact (continuous_apply_apply _ _).mul continuous_const
  have cr : Continuous (rightLift (α := α) (β := β)) := by
    refine continuous_matrix fun i j => ?_
    change Continuous fun M : Matrix β β ℂ =>
      (1 : Matrix α α ℂ) i.1 j.1 * M i.2 j.2
    exact continuous_const.mul (continuous_apply_apply _ _)
  rw [Matrix.exp_add_of_commute _ _ (commuteLift A B)]
  change NormedSpace.exp (leftLift (β := β) A) * NormedSpace.exp (rightLift (α := α) B) = _
  calc
    _ = (NormedSpace.exp A ⊗ₖ 1) * (1 ⊗ₖ NormedSpace.exp B) :=
      congrArg₂ (· * ·)
        (NormedSpace.map_exp (leftLift (α := α) (β := β)) cl A).symm
        (NormedSpace.map_exp (rightLift (α := α) (β := β)) cr B).symm
    _ = _ := by
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end

universe u

def Basis (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => α × Basis α n

instance [Fintype α] (n : ℕ) : Fintype (Basis α n) := by
  induction n with
  | zero => unfold Basis; infer_instance
  | succ k ih => unfold Basis; infer_instance

instance [DecidableEq α] (n : ℕ) : DecidableEq (Basis α n) := by
  induction n with
  | zero => unfold Basis; infer_instance
  | succ k ih => unfold Basis; infer_instance

/-- Independent local generators summed over the sites, in chronological index order. -/
def localSum {α : Type*} [Fintype α] [DecidableEq α] :
    (gs : List (Matrix α α ℂ)) → Matrix (Basis α gs.length) (Basis α gs.length) ℂ
  | [] => 0
  | A :: rest => A ⊗ₖ (1 : Matrix (Basis α rest.length) (Basis α rest.length) ℂ) +
      (1 : Matrix α α ℂ) ⊗ₖ localSum rest

def propagators {α : Type*} [Fintype α] [DecidableEq α] :
    (gs : List (Matrix α α ℂ)) → Matrix (Basis α gs.length) (Basis α gs.length) ℂ
  | [] => 1
  | A :: rest => NormedSpace.exp A ⊗ₖ propagators rest

-- ZH 对任意站点个数及独立局域常值生成元列表，站点生成元之和的传播指数为各站点传播的张量积。
theorem independentManyBody {α : Type*} [Fintype α] [DecidableEq α]
    (gs : List (Matrix α α ℂ)) :
    NormedSpace.exp (localSum gs) = propagators gs := by
  induction gs with
  | nil =>
    change NormedSpace.exp (0 : Matrix (Basis α 0) (Basis α 0) ℂ) = 1
    rw [NormedSpace.exp_zero]
  | cons A rest ih =>
    change NormedSpace.exp (A ⊗ₖ 1 + 1 ⊗ₖ localSum rest) =
      NormedSpace.exp A ⊗ₖ propagators rest
    rw [independentExp, ih]

#print axioms commuteLift
#print axioms independentExp
#print axioms independentManyBody
end
end PulseTensor
