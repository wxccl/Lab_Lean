import PhysicalCore
import Gram
noncomputable section
open Matrix Gram Physical
open scoped Matrix Kronecker ComplexOrder PauliMatrix BigOperators
namespace Collective
set_option maxHeartbeats 1400000
variable {n : ℕ}
-- ZH 每个站点自旋的两倍是厄米算符。
theorem siteH (a : Axis) (n : ℕ) (i : Fin n) : (onSite a n i).IsHermitian := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact hermitian_kronecker (pauli_hermitian a) isHermitian_one
    | succ i => exact hermitian_kronecker isHermitian_one (ih i)

-- ZH 每个站点的泡利算符平方为一。
theorem siteSq (a : Axis) (n : ℕ) (i : Fin n) : onSite a n i * onSite a n i = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change (pauli a ⊗ₖ (1 : Mat (Basis n))) * (pauli a ⊗ₖ (1 : Mat (Basis n))) = (1 : Mat (Fin 2 × Basis n))
      rw [← mul_kronecker_mul,pauli_sq,one_mul,one_kronecker_one]
    | succ i =>
      change ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i) * ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i) = (1 : Mat (Fin 2 × Basis n))
      rw [← mul_kronecker_mul,ih,one_mul,one_kronecker_one]

-- ZH 不同站点上的任意两个泡利算符可交换。
theorem distinct (a b : Axis) (n : ℕ) (i j : Fin n) (hne : i ≠ j) :
    onSite a n i * onSite b n j = onSite b n j * onSite a n i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hne rfl).elim
    · rename_i j
      change (pauli a ⊗ₖ (1 : Mat (Basis n))) * ((1 : Mat (Fin 2)) ⊗ₖ onSite b n j) =
        ((1 : Mat (Fin 2)) ⊗ₖ onSite b n j) * (pauli a ⊗ₖ (1 : Mat (Basis n)))
      rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,mul_one,one_mul]
    · rename_i i
      change ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i) * (pauli b ⊗ₖ (1 : Mat (Basis n))) =
        (pauli b ⊗ₖ (1 : Mat (Basis n))) * ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i)
      rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,mul_one,one_mul]
    · rename_i i j
      change ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i) * ((1 : Mat (Fin 2)) ⊗ₖ onSite b n j) =
        ((1 : Mat (Fin 2)) ⊗ₖ onSite b n j) * ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i)
      rw [← mul_kronecker_mul,← mul_kronecker_mul, ih i j (fun e => hne (congrArg _ e))]

-- ZH 同站点两根不同轴反对易，基序为负、正。
theorem anti (a b : Axis) (h : a ≠ b) : pauli a * pauli b = -(pauli b * pauli a) := by
  cases a <;> cases b <;> first | exact (h rfl).elim | simp [pauli]

-- ZH 单站点两轴反对易在加入旁观站点后仍成立。
theorem antiSite (a b : Axis) (h : a ≠ b) (n : ℕ) (i : Fin n) :
    onSite a n i * onSite b n i = -(onSite b n i * onSite a n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change (pauli a ⊗ₖ (1 : Mat (Basis n))) * (pauli b ⊗ₖ (1 : Mat (Basis n))) =
        -((pauli b ⊗ₖ (1 : Mat (Basis n))) * (pauli a ⊗ₖ (1 : Mat (Basis n))))
      rw [← mul_kronecker_mul,← mul_kronecker_mul,anti a b h]
      ext x y; simp
    | succ i =>
      change ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i) * ((1 : Mat (Fin 2)) ⊗ₖ onSite b n i) =
        -(((1 : Mat (Fin 2)) ⊗ₖ onSite b n i) * ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i))
      rw [← mul_kronecker_mul,← mul_kronecker_mul,ih]
      ext x y; simp

-- ZH 横向任一局域自旋反对易于总纵向宇称。
theorem antiParity (a b : Axis) (h : a ≠ b) (n : ℕ) (i : Fin n) :
    onSite a n i * parity b n = -(parity b n * onSite a n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change (pauli a ⊗ₖ (1 : Mat (Basis n))) * (pauli b ⊗ₖ parity b n) =
        -((pauli b ⊗ₖ parity b n) * (pauli a ⊗ₖ (1 : Mat (Basis n))))
      rw [← mul_kronecker_mul,← mul_kronecker_mul,anti a b h,one_mul,mul_one]
      ext x y; simp
    | succ i =>
      change ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i) * (pauli b ⊗ₖ parity b n) =
        -((pauli b ⊗ₖ parity b n) * ((1 : Mat (Fin 2)) ⊗ₖ onSite a n i))
      rw [← mul_kronecker_mul,← mul_kronecker_mul,ih,one_mul,mul_one]
      ext x y; simp

-- ZH 相同站点 X 乘 Y 为虚数单位乘 Z，固定相位约定。
theorem XY (n : ℕ) (i : Fin n) :
    onSite .x n i * onSite .y n i = Complex.I • onSite .z n i := by
  have h : pauli .x * pauli .y = Complex.I • pauli .z := by
    simp [pauli, PauliMatrix.pauliMatrix]
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change (pauli .x ⊗ₖ (1 : Mat (Basis n))) * (pauli .y ⊗ₖ (1 : Mat (Basis n))) =
        Complex.I • (pauli .z ⊗ₖ (1 : Mat (Basis n)))
      rw [← mul_kronecker_mul,h,one_mul,smul_kronecker]
    | succ i =>
      change ((1 : Mat (Fin 2)) ⊗ₖ onSite .x n i) * ((1 : Mat (Fin 2)) ⊗ₖ onSite .y n i) =
        Complex.I • ((1 : Mat (Fin 2)) ⊗ₖ onSite .z n i)
      rw [← mul_kronecker_mul,ih,one_mul,kronecker_smul]

-- ZH 体态无需为纯态，任意站点的横向分量和全局宇称满足三分量球界。
theorem localBall {ρ : Mat (Basis n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (i : Fin n) :
    ev ρ (onSite .x n i)^2 + ev ρ (onSite .y n i)^2 + ev ρ (parity .z n)^2 ≤ 1 :=
  ball hp ht _ _ _ (siteH .x n i) (siteH .y n i) (parity_hermitian .z n)
    (siteSq _ _ _) (siteSq _ _ _) (parity_sq _ _)
    (antiSite _ _ (by intro h; cases h) n i) (antiParity _ _ (by intro h; cases h) n i)
    (antiParity _ _ (by intro h; cases h) n i)

-- ZH 迹期望对任意有限和线性。
theorem ev_sum {ι d : Type} [Fintype d] [DecidableEq d] [Fintype ι] (ρ : Mat d) (f : ι → Mat d) :
    ev ρ (∑ i, f i) = ∑ i, ev ρ (f i) := by
  simp [ev, Matrix.mul_sum, Matrix.trace_sum]

-- ZH 把单站点球界求和并用柯西不等式，得到式（12）的未约分版。
theorem sumBall {ρ : Mat (Basis n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ev ρ (twiceJ .x n)^2 + ev ρ (twiceJ .y n)^2 + n^2 * ev ρ (parity .z n)^2 ≤ (n:ℝ)^2 := by
  have cs (a : Axis) : ev ρ (twiceJ a n)^2 ≤ (n:ℝ) * ∑ i, ev ρ (onSite a n i)^2 := by
    rw [twiceJ_eq_sum,ev_sum]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
      (fun i => ev ρ (onSite a n i))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBall hp ht i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),cs .x,cs .y]

-- ZH 式（12）对任意粒子数大于零的密度矩阵成立。
theorem eq12 {ρ : Mat (Basis n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hn : 0 < n) :
    (ev ρ (twiceJ .x n) / n)^2 + (ev ρ (twiceJ .y n) / n)^2 + |ev ρ (parity .z n)|^2 ≤ 1 := by
  rw [div_pow,div_pow,← add_div,sq_abs,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith [sumBall hp ht]

end Collective
