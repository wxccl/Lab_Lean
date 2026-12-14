import Casimir
import Physical
noncomputable section
open Matrix Gram Physical
open scoped Matrix Kronecker ComplexOrder BigOperators
namespace Collective
set_option maxHeartbeats 1200000
variable {n : ℕ}
local notation "ι" => Complex.I

-- ZH 单站点反对易和 XY=iZ 给出 XZ=−iY。
theorem XZ (n : ℕ) (i : Fin n) :
    onSite .x n i * onSite .z n i = (-ι) • onSite .y n i := by
  have h := congrArg (fun M => (-ι) • (onSite .x n i * M)) (XY n i)
  rw [← mul_assoc,siteSq,one_mul,mul_smul_comm,smul_smul,neg_mul,Complex.I_mul_I,
    neg_neg,one_smul] at h
  exact h.symm

-- ZH 同一泡利代数给出 YZ=iX。
theorem YZ (n : ℕ) (i : Fin n) :
    onSite .y n i * onSite .z n i = ι • onSite .x n i := by
  have h := congrArg (fun M => (-ι) • (M * onSite .y n i)) (XY n i)
  rw [mul_assoc,siteSq,mul_one,smul_mul_assoc,smul_smul,neg_mul,Complex.I_mul_I,
    neg_neg,one_smul,antiSite .z .y (by intro e;cases e),neg_smul] at h
  exact (neg_inj.mp h).symm

-- ZH 站点对易关系求和时只有同站点项保留，得到两倍集体自旋的对易关系。
theorem total_comm (a b c : Axis) (u : ℂ) (h : a ≠ b)
    (hl : ∀ i : Fin n, onSite a n i * onSite b n i = u • onSite c n i) :
    twiceJ a n * twiceJ b n - twiceJ b n * twiceJ a n = (2*u) • twiceJ c n := by
  rw [twiceJ_eq_sum,twiceJ_eq_sum,twiceJ_eq_sum,Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_sub_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [antiSite b a (Ne.symm h),hl,sub_neg_eq_add,two_mul,add_smul]
  · intro j _ hj
    rw [distinct _ _ _ _ _ (Ne.symm hj),sub_self]
  · simp

-- ZH 按 J=Σσ/2 归一后，得到物理对易关系。
theorem half_comm (a b c : Axis) (u : ℂ)
    (h : twiceJ a n * twiceJ b n - twiceJ b n * twiceJ a n = (2*u) • twiceJ c n) :
    J a n * J b n - J b n * J a n = u • J c n := by
  unfold J
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,← smul_sub,← smul_sub,h]
  rw [two_mul,add_smul,← two_smul ℝ,smul_comm u (1/2:ℝ),smul_smul (1/2:ℝ) (2:ℝ)]
  norm_num

-- ZH 由对易关系而非外加不确定性条件，证明任意密度矩阵下的 Robertson 界。
theorem robertson {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d)
    (A B C : Mat d) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : A*B - B*A = ι • C) :
    expect ρ C ^ 2 / 4 ≤ (expect ρ (A*A) - expect ρ A ^ 2) * (expect ρ (B*B) - expect ρ B ^ 2) := by
  let X := A - expect ρ A • (1 : Mat d)
  let Y := B - expect ρ B • (1 : Mat d)
  have hX : Xᴴ = X := by simp only [X,conjTranspose_sub,ha.eq,conjTranspose_smul,star_trivial,conjTranspose_one]
  have hY : Yᴴ = Y := by simp only [Y,conjTranspose_sub,hb.eq,conjTranspose_smul,star_trivial,conjTranspose_one]
  have hvX : expect ρ (X*X) = expect ρ (A*A) - expect ρ A ^ 2 := by simp [X,variance_center]
  have hvY : expect ρ (Y*Y) = expect ρ (B*B) - expect ρ B ^ 2 := by simp [Y,variance_center]
  have hXY : X*Y-Y*X = ι • C := by
    simp only [X,Y,sub_mul,mul_sub,smul_mul_assoc,Matrix.mul_smul,mul_one,one_mul,smul_smul]
    rw [mul_comm (expect ρ B) (expect ρ A),← hc]; abel
  have pos (s t : ℝ) : 0 ≤ s^2 * expect ρ (X*X) + t^2 * expect ρ (Y*Y) - s*t * expect ρ C := by
    let D := ι • Y
    have hd : Dᴴ = -D := by simp [D,conjTranspose_smul,hY]
    have hd2 : D*D = -(Y*Y) := by
      rw [show D = ι • Y from rfl,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
    have hd3 : X*D-D*X = -C := by
      rw [show D = ι • Y from rfl,mul_smul_comm,smul_mul_assoc,← smul_sub,hXY,
        smul_smul,Complex.I_mul_I,neg_one_smul]
    have h := expect_adjoint_mul_nonneg ρ (s • X + t • D)
    have hx := congrArg (expect ρ) hd3
    rw [expect_sub] at hx
    have e : expect ρ (-C) = -expect ρ C := by simp [expect,expectMatrix]
    rw [e] at hx
    simp only [conjTranspose_add,conjTranspose_smul,star_trivial,hX,hd,smul_neg,← sub_eq_add_neg,
      sub_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,hd2,smul_neg,sub_neg_eq_add,
      expect_sub,expect_add,expect_smul] at h
    have hm := congrArg (fun z : ℝ => s*t*z) hx
    linarith only [h,hm]
  rw [← hvX,← hvY]
  have px := pos 1 0
  have py := pos 0 1
  simp only [zero_pow (by decide : 2 ≠ 0),one_pow,one_mul,zero_mul,add_zero,zero_add,mul_zero,sub_zero] at px py
  rcases px.eq_or_lt with hx|hx
  · rw [← hx,zero_mul]
    have hh := pos (expect ρ C * (expect ρ (Y*Y) + 1)) (expect ρ C ^ 2)
    rw [← hx] at hh
    by_contra! h
    have h2 : 0 < expect ρ C ^ 2 := by linarith
    linarith only [hh,mul_pos h2 h2]
  · apply le_of_mul_le_mul_left _ hx
    linarith only [pos (expect ρ C) (2 * expect ρ (X*X))]

-- ZH 两个对易子合起来给出横向平均长度和纵向方差之间的下界。
theorem spin_uncertainty (ρ : MState (Basis n)) :
    (expect ρ (J .x n)^2 + expect ρ (J .y n)^2)/4 ≤
      V ρ * (S ρ - (expect ρ (J .x n)^2 + expect ρ (J .y n)^2)) := by
  have hx := half_comm .y .z .x ι (total_comm .y .z .x ι (by intro h;cases h) (YZ n))
  have hy := half_comm .x .z .y (-ι) (total_comm .x .z .y (-ι) (by intro h;cases h) (XZ n))
  have hz : J .z n * J .x n - J .x n * J .z n = ι • J .y n := by
    rw [← neg_sub,hy,neg_smul,neg_neg]
  have u := robertson ρ _ _ _ (J_hermitian _ _) (J_hermitian _ _) hx
  have v := robertson ρ _ _ _ (J_hermitian _ _) (J_hermitian _ _) hz
  rw [V,S,expect_add]
  linarith

end Collective
