import Collective
noncomputable section
open Matrix Gram Physical
open scoped Matrix Kronecker ComplexOrder BigOperators
namespace Collective
set_option maxHeartbeats 1500000
variable {n : ℕ}

-- ZH 不同站点同轴相关算符自伴且平方为一。
theorem pairH (a : Axis) (i j : Fin n) (hne : i ≠ j) :
    (onSite a n i * onSite a n j).IsHermitian ∧
    onSite a n i * onSite a n j * (onSite a n i * onSite a n j) = 1 := by
  constructor
  · unfold IsHermitian
    rw [conjTranspose_mul,(siteH _ _ _).eq,(siteH _ _ _).eq,distinct _ _ _ _ _ hne.symm]
  · rw [mul_assoc,← mul_assoc (onSite a n j),distinct _ _ _ _ _ hne.symm,
      mul_assoc (onSite a n i) (onSite a n j),siteSq,mul_one,siteSq]

def corr (a : Axis) (i j : Fin n) := onSite a n i * onSite a n j

-- ZH 两个不同站点的 XX 乘 YY 等于负 ZZ。
theorem corr_prod (i j : Fin n) (hne : i ≠ j) : corr .x i j * corr .y i j = -(corr .z i j) := by
  unfold corr
  rw [mul_assoc,← mul_assoc (onSite .x n j), distinct _ _ _ _ _ hne.symm,
    mul_assoc (onSite .y n i), ← mul_assoc,XY,XY,smul_mul_assoc,mul_smul_comm,smul_smul,
    Complex.I_mul_I, neg_one_smul]

-- ZH 同站点三相关之和为三，异站点则至多为一。只需密度矩阵归一和正半定。
theorem corr_sum {ρ : Mat (Basis n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (i j : Fin n) :
    ev ρ (corr .x i j) + ev ρ (corr .y i j) + ev ρ (corr .z i j) ≤ 1 + if i=j then 2 else 0 := by
  by_cases h : i = j
  · subst j
    simp [corr,siteSq,ev,ht]
    norm_num
  · have hx := pairH .x i j h
    have hy := pairH .y i j h
    have hz := pairH .z i j h
    have c : corr .y i j * corr .x i j = corr .x i j * corr .y i j := by
      have t := congrArg Matrix.conjTranspose (corr_prod i j h)
      unfold corr at *
      rw [conjTranspose_mul,hy.1.eq,hx.1.eq,conjTranspose_neg,hz.1.eq] at t
      exact t.trans (corr_prod i j h).symm
    have a := pair_le hp ht (corr .x i j) (corr .y i j) hx.1 hy.1 hx.2 hy.2 c
    have e : ev ρ (-(corr .z i j)) = -ev ρ (corr .z i j) := by simp [ev]
    rw [corr_prod _ _ h,e,sub_neg_eq_add] at a
    simpa [h] using a

-- ZH 集体自旋平方展开成两个站点指标的相关求和，含自相关项。
theorem ev_sq_sum (ρ : Mat (Basis n)) (a : Axis) :
    ev ρ (twiceJ a n * twiceJ a n) = ∑ i : Fin n, ∑ j : Fin n, ev ρ (corr a i j) := by
  rw [twiceJ_eq_sum,Finset.sum_mul,ev_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum,ev_sum]; rfl

-- ZH 任何 N 自旋混合态的三轴二阶矩总和不超过 N(N+2)/4，未假定最大总自旋扇区。
theorem casimir {ρ : Mat (Basis n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ev ρ (twiceJ .x n * twiceJ .x n) + ev ρ (twiceJ .y n * twiceJ .y n) +
    ev ρ (twiceJ .z n * twiceJ .z n) ≤ (n:ℝ)*(n+2) := by
  simp only [ev_sq_sum,← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => corr_sum hp ht i j))) ?_
  simp [Finset.sum_add_distrib,mul_add]

-- ZH 四倍横向二阶矩之和。
def transverse (ρ : Mat (Basis n)) := ev ρ (twiceJ .x n * twiceJ .x n) + ev ρ (twiceJ .y n * twiceJ .y n)
-- ZH 以一阶矩、宇称和横向二阶矩构造式（4）分块，未加入任何不等式。
def obs (ρ : Mat (Basis n)) : Depth.Block ℝ :=
  ⟨n,ev ρ (twiceJ .x n) / n,ev ρ (twiceJ .y n) / n, |ev ρ (parity .z n)|, transverse ρ⟩

-- ZH 只给态、迹和块大小，就能推出旧证明所需的全部约束。
theorem physicalGood {ρ : Mat (Basis n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) {k : ℕ}
    (hn : 0 < n) (hc : n ≤ k) : Depth.Good (k:ℝ) (obs ρ) := by
  have h := eq12 hp ht hn
  have b := casimir hp ht
  have p := square_pos hp (twiceJ .z n)
  rw [(twiceJ_hermitian _ _).eq] at p
  refine ⟨Nat.cast_nonneg n,Nat.cast_le.mpr hc,abs_nonneg _,?_,h,?_⟩
  · change |ev ρ (parity .z n)| ≤ 1
    nlinarith [sq_nonneg (ev ρ (twiceJ .x n) / n),sq_nonneg (ev ρ (twiceJ .y n) / n)]
  · change transverse ρ ≤ (n:ℝ)*(n+2)
    unfold transverse
    linarith

end Collective
