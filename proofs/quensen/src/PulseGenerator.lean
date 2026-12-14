import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace PulseGenerator
open scoped Matrix
open Matrix
noncomputable section
set_option maxHeartbeats 1200000

abbrev Driven := Matrix (Fin 2) (Fin 2) ℂ

/-- In basis (j,a), positive detuning is placed on j. Entries are rates H/ℏ. -/
def hamiltonian (Ω Δ : ℝ) (p : ℂ) : Driven :=
  !![(Δ : ℂ)/2, (Ω : ℂ)*star p/2; (Ω : ℂ)*p/2, -(Δ : ℂ)/2]

-- ZH 给定任意实拉比率、实失谐和复驱动相因子，双态哈密顿量自伴。
theorem hermitian (Ω Δ : ℝ) (p : ℂ) : (hamiltonian Ω Δ p)ᴴ = hamiltonian Ω Δ p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hamiltonian, mul_comm]

-- ZH 若驱动相因子单位归一，双态哈密顿量的平方是 (Ω²+Δ²)/4 乘单位矩阵。
theorem detunedSquare (Ω Δ : ℝ) (p : ℂ) (hp : star p*p = 1) :
    hamiltonian Ω Δ p * hamiltonian Ω Δ p =
      ((((Ω : ℂ)^2 + (Δ : ℂ)^2)/4) : ℂ) • (1 : Driven) := by
  simp only [Complex.star_def] at hp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hamiltonian, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination ((Ω : ℂ)^2/4) * hp

def eigenbasis (p : ℂ) : Driven := !![1,1;p,-p]
def eigenbasisInv (q : ℂ) : Driven := !![1/2,q/2;1/2,-q/2]

-- ZH 若两相因子相乘为一，则共振驱动的两个特征列构成可逆基，并由给出的矩阵取逆。
theorem eigenbasisInverse (p q : ℂ) (hp : p*q = 1) :
    eigenbasis p * eigenbasisInv q = 1 ∧ eigenbasisInv q * eigenbasis p = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eigenbasis, eigenbasisInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination hp | linear_combination hp / 2 | linear_combination -hp / 2

/-- The constant-resonance exponent in the driven block. The parameter is Ωt/2. -/
def resonantExponent (halfAngle : ℝ) (p q : ℂ) : Driven :=
  (-(halfAngle : ℂ) * Complex.I) • !![0,q;p,0]

-- ZH 对任意实半角和两个复线性系数，共振指数等于右侧的三矩阵乘积。系数互逆时给出相似对角化。
theorem resonantDiagonal (t : ℝ) (p q : ℂ) :
    resonantExponent t p q =
      eigenbasis p * diagonal ![-(t : ℂ)*Complex.I, (t : ℂ)*Complex.I] * eigenbasisInv q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resonantExponent, eigenbasis, eigenbasisInv, Matrix.mul_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_two] <;> ring

-- ZH 对任意实共振半角及互为逆元的驱动相因子，常值生成元指数给出对角 cos(t) 和非对角 −i sin(t) 乘对应的相因子。
theorem resonantExp (t : ℝ) (p q : ℂ) (hp : p*q = 1) :
    NormedSpace.exp (resonantExponent t p q) =
    !![(Real.cos t : ℂ), -Complex.I*(Real.sin t : ℂ)*q;
       -Complex.I*(Real.sin t : ℂ)*p, (Real.cos t : ℂ)] := by
  obtain ⟨left, right⟩ := eigenbasisInverse p q hp
  let g : Drivenˣ := ⟨eigenbasis p, eigenbasisInv q, left, right⟩
  have he : NormedSpace.exp (resonantExponent t p q) =
      eigenbasis p *
        NormedSpace.exp (diagonal ![-(t : ℂ)*Complex.I, (t : ℂ)*Complex.I]) * eigenbasisInv q := by
    rw [resonantDiagonal]
    exact Matrix.exp_units_conj g _
  rw [he, Matrix.exp_diagonal]
  have expNeg : Complex.exp (-(↑t * Complex.I)) =
      Complex.cos (t : ℂ) - Complex.sin (t : ℂ) * Complex.I := by
    have id := Complex.exp_mul_I (-(t : ℂ))
    simpa [sub_eq_add_neg] using id
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenbasis, eigenbasisInv, Matrix.mul_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_two, ← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, expNeg] <;>
    first | (ring; done) | linear_combination (Complex.cos (t : ℂ)) * hp

-- ZH 对任意有限维 Hermitian 哈密顿量及实持续时间，常值传播的一侧伴随乘积是单位矩阵。
theorem exponentialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (t : ℝ) (hh : Hᴴ = H) :
    let X := (-(t : ℂ) * Complex.I) • H
    (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 := by
  let X := (-(t : ℂ) * Complex.I) • H
  have hs : Xᴴ = -X := by
    simp [X, Matrix.conjTranspose_smul, hh]
  change (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1
  rw [← Matrix.exp_conjTranspose, hs,
    ← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

-- ZH 当驱动和失谐均为零时，任意持续时间的受驱动双态块传播为单位矩阵。
theorem zeroDrive (p : ℂ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ) * Complex.I) • hamiltonian 0 0 p) = 1 := by
  have h : hamiltonian 0 0 p = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hamiltonian]
  simp [h, NormedSpace.exp_zero]

#print axioms hermitian
#print axioms detunedSquare
#print axioms eigenbasisInverse
#print axioms resonantDiagonal
#print axioms resonantExp
#print axioms exponentialUnitary
#print axioms zeroDrive
end
end PulseGenerator
