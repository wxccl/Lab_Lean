import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel

noncomputable section

namespace Physical

open Matrix
open scoped Matrix Kronecker ComplexOrder PauliMatrix BigOperators

-- ZH：逐个站点排列计算基；零站点的真空基只有一个元素。
@[reducible] def Basis : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin 2 × Basis n

-- ZH：任意站点数的计算基都有限。
instance basisFintype : (n : ℕ) → Fintype (Basis n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => letI := basisFintype n; inferInstanceAs (Fintype (Fin 2 × Basis n))

-- ZH：任意计算基的两个标签是否相同均可判定。
instance basisDecidableEq : (n : ℕ) → DecidableEq (Basis n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => letI := basisDecidableEq n; inferInstanceAs (DecidableEq (Fin 2 × Basis n))

-- ZH：递归计算基与把每个站点映到二能级值的函数基双射。
def basisEquiv : (n : ℕ) → Basis n ≃ (Fin n → Fin 2)
  | 0 =>
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun i => Fin.elim0 i }
  | n + 1 =>
      { toFun := fun p => Fin.cons p.1 (basisEquiv n p.2)
        invFun := fun f => (f 0, (basisEquiv n).symm (Fin.tail f))
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun f => by simp [Fin.cons_self_tail] }

-- ZH：三个无量纲自旋方向。
inductive Axis where
  | x | y | z

-- ZH：实验基序为（负，正）；交换库的两基矢使 X 不变，Y 与 Z 变号。
def pauli : Axis → Matrix (Fin 2) (Fin 2) ℂ
  | .x => σ1
  | .y => -σ2
  | .z => -σ3

-- ZH：Physlib 的三个泡利矩阵使用（正，负）的单比特基序。
def libraryPauli : Axis → Matrix (Fin 2) (Fin 2) ℂ
  | .x => σ1
  | .y => σ2
  | .z => σ3

-- ZH：交换两计算基矢确实把库的泡利矩阵改写为实验约定。
theorem pauli_relabel (a : Axis) :
    pauli a = (libraryPauli a).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, libraryPauli, PauliMatrix.pauliMatrix]

-- ZH：实验基序中的三个泡利算符都是厄米算符。
theorem pauli_hermitian (a : Axis) : (pauli a).IsHermitian := by
  cases a
  · exact PauliMatrix.pauliMatrix_selfAdjoint _
  · exact (show (σ2).IsHermitian from PauliMatrix.pauliMatrix_selfAdjoint _).neg
  · exact (show (σ3).IsHermitian from PauliMatrix.pauliMatrix_selfAdjoint _).neg

-- ZH：每个泡利算符的平方为单位矩阵。
@[simp] theorem pauli_sq (a : Axis) : pauli a * pauli a = 1 := by
  cases a <;> simp [pauli]

-- ZH：在指定站点作用泡利矩阵，其余张量因子作用单位矩阵。
def onSite (a : Axis) : (n : ℕ) → Fin n → Matrix (Basis n) (Basis n) ℂ
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (pauli a ⊗ₖ (1 : Matrix (Basis n) (Basis n) ℂ))
      (fun j => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ onSite a n j) i

-- ZH：首站点对应首张量因子的泡利算符。
@[simp] theorem onSite_zero (a : Axis) (n : ℕ) :
    onSite a (n + 1) 0 = pauli a ⊗ₖ (1 : Matrix (Basis n) (Basis n) ℂ) := rfl

-- ZH：后续站点的作用是在尾端对应自旋上作用泡利算符，首站点作用恒等。
@[simp] theorem onSite_succ (a : Axis) (n : ℕ) (i : Fin n) :
    onSite a (n + 1) i.succ = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ onSite a n i := rfl

-- ZH：两倍集体自旋是各站点泡利作用之和，真空中的和为零。
def twiceJ (a : Axis) : (n : ℕ) → Matrix (Basis n) (Basis n) ℂ
  | 0 => 0
  | n + 1 => pauli a ⊗ₖ (1 : Matrix (Basis n) (Basis n) ℂ) +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ twiceJ a n

-- ZH：递归写出的两倍集体自旋确实等于各站点算符的有限和。
theorem twiceJ_eq_sum (a : Axis) (n : ℕ) : twiceJ a n = ∑ i : Fin n, onSite a n i := by
  induction n with
  | zero => simp [twiceJ]
  | succ n ih =>
      rw [Fin.sum_univ_succ, twiceJ, ih]
      simp only [onSite_zero, onSite_succ]
      congr 1
      let id₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
      change id₂ ⊗ₖ (∑ i : Fin n, onSite a n i) = ∑ i : Fin n, id₂ ⊗ₖ onSite a n i
      exact map_sum (Matrix.kroneckerBilinear (R := ℂ) id₂) _ _

-- ZH：无量纲集体自旋算符为站点泡利和的一半。
def J (a : Axis) (n : ℕ) : Matrix (Basis n) (Basis n) ℂ :=
  (1 / 2 : ℝ) • twiceJ a n

-- ZH：两个厄米算符的张量积也是厄米算符。
theorem hermitian_kronecker {i j : Type*} {A : Matrix i i ℂ} {B : Matrix j j ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  change (A ⊗ₖ B)ᴴ = A ⊗ₖ B
  rw [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

-- ZH：任意站点数的两倍集体自旋为厄米算符。
theorem twiceJ_hermitian (a : Axis) (n : ℕ) : (twiceJ a n).IsHermitian := by
  induction n with
  | zero => exact Matrix.isHermitian_zero
  | succ n ih =>
      exact (hermitian_kronecker (pauli_hermitian a) Matrix.isHermitian_one).add
        (hermitian_kronecker Matrix.isHermitian_one ih)

-- ZH：一轴集体自旋算符是厄米算符。
theorem J_hermitian (a : Axis) (n : ℕ) : (J a n).IsHermitian := by
  change ((1 / 2 : ℝ) • twiceJ a n)ᴴ = (1 / 2 : ℝ) • twiceJ a n
  rw [Matrix.conjTranspose_smul, star_trivial, (twiceJ_hermitian a n).eq]

-- ZH：同轴宇称是该方向泡利矩阵的逐站点张量积，真空宇称为一。
def parity (a : Axis) : (n : ℕ) → Matrix (Basis n) (Basis n) ℂ
  | 0 => 1
  | n + 1 => pauli a ⊗ₖ parity a n

-- ZH：任意站点数的宇称算符为厄米算符。
theorem parity_hermitian (a : Axis) (n : ℕ) : (parity a n).IsHermitian := by
  induction n with
  | zero => exact Matrix.isHermitian_one
  | succ n ih => exact hermitian_kronecker (pauli_hermitian a) ih

-- ZH：每个同轴宇称算符的平方为一。
theorem parity_sq (a : Axis) (n : ℕ) : parity a n * parity a n = 1 := by
  induction n with
  | zero => exact one_mul _
  | succ n ih =>
      change (pauli a ⊗ₖ parity a n) * (pauli a ⊗ₖ parity a n) =
        (1 : Matrix (Fin 2 × Basis n) (Fin 2 × Basis n) ℂ)
      rw [← Matrix.mul_kronecker_mul, pauli_sq, ih, Matrix.one_kronecker_one]

-- ZH：计算基中值为零代表负模式；这里计数负模式粒子数。
def negativeCount : (n : ℕ) → Basis n → ℕ
  | 0, _ => 0
  | n + 1, p => (if p.1 = 0 then 1 else 0) + negativeCount n p.2

-- ZH：Z 在负模式基矢上取 −1，在正模式基矢上取 +1。
theorem pauli_z_eq_diagonal : pauli .z = Matrix.diagonal (fun i : Fin 2 => if i = 0 then -1 else 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, PauliMatrix.pauliMatrix]

-- ZH：纵向宇称在计算基上对角，对角元素为负模式数次方的 −1。
theorem parity_z_eq_diagonal (n : ℕ) :
    parity .z n = Matrix.diagonal (fun p => (-1 : ℂ) ^ negativeCount n p) := by
  induction n with
  | zero => simp [parity, negativeCount]
  | succ n ih =>
      rw [parity, pauli_z_eq_diagonal, ih, Matrix.diagonal_kronecker_diagonal]
      congr 1
      funext p
      rcases p with ⟨b, ps⟩
      by_cases hb : b = 0 <;> simp [negativeCount, hb, pow_add]

-- ZH：纵向两倍集体自旋在计算基上的本征值为 N 减去两倍负模式数。
theorem twiceJ_z_eq_diagonal (n : ℕ) :
    twiceJ .z n = Matrix.diagonal (fun p => (n : ℂ) - 2 * (negativeCount n p : ℂ)) := by
  induction n with
  | zero => simp [twiceJ, negativeCount]
  | succ n ih =>
      change pauli .z ⊗ₖ (1 : Matrix (Basis n) (Basis n) ℂ) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ twiceJ .z n =
          Matrix.diagonal (fun p : Fin 2 × Basis n => ((n + 1 : ℕ) : ℂ) -
            2 * (negativeCount (n + 1) p : ℂ))
      rw [pauli_z_eq_diagonal, ih, ← Matrix.diagonal_one (n := Basis n),
        ← Matrix.diagonal_one (n := Fin 2), Matrix.diagonal_kronecker_diagonal,
        Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_add]
      congr 1
      funext p
      rcases p with ⟨b, ps⟩
      by_cases hb : b = 0 <;> simp [negativeCount, hb, Nat.cast_add] <;> ring

end Physical
