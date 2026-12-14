import FullSpinReduction

noncomputable section
open Matrix
open Physical Physical.DickeBasis
open scoped BigOperators Matrix ComplexConjugate

namespace OriginalSpin
set_option maxHeartbeats 1700000

def correlation {n : ℕ} (ρ : MState (Basis n)) (e : FlipEdge n) : ℝ :=
  (ρ.m e.1 (flip e.1 e.2)).re

-- ZH 厄米密度矩阵的实相干在翻转边反向后保持。
theorem symmetric_real {n : ℕ} (ρ : MState (Basis n)) (p q : Basis n) :
    (ρ.m p q).re = (ρ.m q p).re := by
  have h : conj (ρ.m q p) = ρ.m p q := congrArg (fun A : Matrix (Basis n) (Basis n) ℂ => A p q) ρ.Hermitian.eq
  simpa only [Complex.conj_re] using (congrArg Complex.re h).symm

theorem correlation_invert {n : ℕ} (ρ : MState (Basis n)) (e : FlipEdge n) :
    correlation ρ (invertEdge e) = correlation ρ e := by
  simp only [correlation,invertEdge,Equiv.coe_fn_mk,DickeBasis.flip_flip]
  exact symmetric_real ρ _ _

-- ZH 全空间的两倍 X 均值正是各有向翻转边的实相干之和。
theorem twice_full_x {n : ℕ} (ρ : MState (Basis n)) :
    2*expect ρ (J .x n) = ∑ e, correlation ρ e := by
  rw [←twiceJ_exp,expect,expectMatrix,Matrix.trace_mul_comm,Fintype.sum_prod_type,Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  change ((twiceJ .x n *ᵥ (fun q => ρ.m q p)) p).re = _
  rw [twiceJ_x_mulVec,Complex.re_sum]
  exact Finset.sum_congr rfl (fun i _ => symmetric_real ρ _ _)

-- ZH 反转边证出只计算上行方向后要乘二，不能把跨磁化层的相干丢弃。
theorem sum_rising {n : ℕ} (ρ : MState (Basis n)) :
    (∑ e, correlation ρ e) = 2 * ∑ e, if rising e then correlation ρ e else 0 := by
  have t : (∑ e, if ¬rising e then correlation ρ e else 0) =
      ∑ e, if rising e then correlation ρ e else 0 := by
    apply Fintype.sum_equiv (invertEdge (n:=n))
    intro e
    simp only [invert_rising,correlation_invert]
  calc
    _ = (∑ e, if rising e then correlation ρ e else 0) +
          ∑ e, if ¬rising e then correlation ρ e else 0 := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => by by_cases h : rising e <;> simp [h])
    _ = _ := by rw [t,two_mul]

-- ZH 按上行边的起始层穷举所有有贡献的边。最末层没有向上的边。
theorem sum_edge_layers {n : ℕ} (f : FlipEdge n → ℝ) :
    (∑ i : Fin n, ∑ e ∈ edgeLayer i.val, f e) =
      ∑ e, if rising e then f e else 0 := by
  simp only [edgeLayer,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hr : rising e
  · have he := (show negativeCount n (flip e.1 e.2) = negativeCount n e.1+1 from hr)
    have hlt : negativeCount n e.1 < n := by have hb := negativeCount_le (flip e.1 e.2); omega
    let j : Fin n := ⟨negativeCount n e.1,hlt⟩
    rw [Finset.sum_eq_single j]
    · simp [j,hr]
    · intro i _ hi
      have h : negativeCount n e.1 ≠ i.val := by
        intro h
        exact hi (Fin.ext h.symm)
      simp [h]
    · simp
  · simp [hr]

-- ZH 由层度的 Cauchy–Schwarz 界，任意多比特密度矩阵的 X 均值不超过同层概率的最大自旋相干。
theorem x_le_symmetric {n : ℕ} (ρ : MState (Basis n)) :
    expect ρ (J .x n) ≤ capacity n (layerAmp ρ) := by
  rw [capacity_chain]
  have eh := twice_full_x ρ
  rw [sum_rising,←sum_edge_layers] at eh
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge_sum_le ρ i)
  change (∑ i : Fin n, ∑ e∈edgeLayer i.val, correlation ρ e) ≤ _ at hs
  linarith

-- ZH 磁化层标签方向反转只翻转纵向均值符号，方差保持不变。
theorem variance_layer {n : ℕ} (ρ : MState (Basis n)) :
    variance n (layerAmp ρ) = V ρ := by
  have m (p : Basis n) : magnetic n (countIndex p) = -magnetization p := by
    unfold magnetic countIndex magnetization angle
    simp only
    ring
  have h1 := layerSum (sourceProb ρ) (magnetic n)
  have h2 := layerSum (sourceProb ρ) (fun i => magnetic n i ^ 2)
  change (∑ i : SpinBasis n, layerProb ρ i.val * magnetic n i) = _ at h1
  change (∑ i : SpinBasis n, layerProb ρ i.val * magnetic n i ^ 2) = _ at h2
  simp only [m, mul_neg, Finset.sum_neg_distrib] at h1
  simp only [m, neg_sq] at h2
  simp only [variance,layerAmp_sq,h1,h2,neg_sq,V,Physical.J_z_sq_diagonal]
  rw [Physical.J_z_eq_diagonal,Physical.expect_real_diagonal,Physical.expect_real_diagonal]
  rfl

-- ZH 真实 n 比特全空间的优化使用与原式同一精确横向均值和分母。
def tensorValues (n : ℕ) (x : ℝ) : Set ℝ :=
  {v | ∃ ρ : MState (Basis n), expect ρ (J .x n) = angle n*x ∧ V ρ / angle n = v}

-- ZH 任意 n，比特全空间和单自旋表示在此目标上的可行值完全相同。无需事先排除较低总自旋。
theorem tensor_values_eq {n : ℕ} {x : ℝ} (hx : 0≤x) : tensorValues n x = values n x := by
  ext v
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    have h := x_le_symmetric ρ
    rw [hρ] at h
    obtain ⟨τ,hτ,hv⟩ := attain_below_capacity (layerAmp ρ) (layerAmp_norm ρ)
      (mul_nonneg (by unfold angle; positivity) hx) h
    exact ⟨τ,hτ,by rw [hv,variance_layer]⟩
  · rintro ⟨τ,hτ,rfl⟩
    have h := liftState_spin_moments τ
    exact ⟨liftState τ,h.1.trans hτ,by rw [h.2]⟩

theorem tensor_inf_eq {n : ℕ} {x : ℝ} (hx : 0≤x) : sInf (tensorValues n x) = F n x := by
  rw [tensor_values_eq hx,F]

#print axioms variance_layer
#print axioms x_le_symmetric
#print axioms tensor_values_eq
end OriginalSpin
