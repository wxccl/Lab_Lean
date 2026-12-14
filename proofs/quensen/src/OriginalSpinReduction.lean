import OriginalSpin
import Mathlib.Tactic.FunProp

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder ComplexConjugate
namespace OriginalSpin
set_option maxHeartbeats 1800000

-- ZH 密度矩阵相干的实部不超过两个对角概率的几何平均。允许退化和零概率。
theorem realCoherence_le {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (i j : d) :
    (ρ.m i j).re ≤ Real.sqrt (ρ.m i i).re * Real.sqrt (ρ.m j j).re := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ρ.psd.nonneg
  rw [star_eq_conjTranspose] at hA
  have hnorm (s : d) : ∑ l, ‖A l s‖ ^ 2 = (ρ.m s s).re := by
    rw [hA,Matrix.mul_apply,Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Matrix.conjTranspose_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  let b := ∑ l, ‖A l i‖ * ‖A l j‖
  have h0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : b^2 ≤ (ρ.m i i).re * (ρ.m j j).re := by
    have t := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => ‖A l i‖) (fun l => ‖A l j‖)
    rw [hnorm,hnorm] at t
    exact t
  have hcoh : (ρ.m i j).re ≤ b := by
    rw [hA,Matrix.mul_apply,Complex.re_sum]
    apply Finset.sum_le_sum
    intro l _
    simpa only [Matrix.conjTranspose_apply,Complex.star_def,norm_mul,Complex.norm_conj] using
      (Complex.re_le_norm (conj (A l i) * A l j))
  refine hcoh.trans ?_
  have hr0 : 0 ≤ (ρ.m i i).re := Physical.diagonal_weight_nonneg ρ i
  have hr1 : 0 ≤ (ρ.m j j).re := Physical.diagonal_weight_nonneg ρ j
  rw [← Real.sqrt_mul hr0]
  exact (Real.le_sqrt h0 (mul_nonneg hr0 hr1)).mpr hsq

-- ZH 用非负实振幅 a_i 表示概率 a_i²。横向最大相干和纵向方差分别是二次及四次多项式。
def capacity (k : ℕ) (a : SpinBasis k → ℝ) : ℝ :=
  ∑ i, ∑ j, entryX k i j * (a i * a j)

def variance (k : ℕ) (a : SpinBasis k → ℝ) : ℝ :=
  (∑ i, a i ^ 2 * magnetic k i ^ 2) - (∑ i, a i ^ 2 * magnetic k i)^2

def amplitudes {k : ℕ} (ρ : SpinState k) (i : SpinBasis k) : ℝ := Real.sqrt (prob ρ i)

theorem amplitudes_nonneg {k : ℕ} (ρ : SpinState k) (i : SpinBasis k) :
    0 ≤ amplitudes ρ i := Real.sqrt_nonneg _

theorem amplitudes_sq {k : ℕ} (ρ : SpinState k) (i : SpinBasis k) :
    amplitudes ρ i ^ 2 = prob ρ i := Real.sq_sqrt (Physical.diagonal_weight_nonneg ρ i)

theorem amplitudes_norm {k : ℕ} (ρ : SpinState k) :
    (∑ i, amplitudes ρ i ^ 2) = 1 := by
  simp only [amplitudes_sq]
  exact Physical.diagonal_weight_sum ρ

theorem variance_eq {k : ℕ} (ρ : SpinState k) :
    variance k (amplitudes ρ) = zVar ρ := by
  simp only [variance,amplitudes_sq,zVar,zMean_prob,zSecond_prob]

-- ZH 任意密度矩阵的横向均值在固定对角概率下不超过最大相干值。
theorem xMean_le_capacity {k : ℕ} (ρ : SpinState k) :
    xMean ρ ≤ capacity k (amplitudes ρ) := by
  rw [xMean_entries,capacity]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (realCoherence_le ρ i j) (xEntry_nonneg k i j)

-- ZH 选择相反奇偶格点的相位实部为指定 η。相邻格均异奇偶，振幅模保持不变。
def phase (η : ℝ) : ℂ := ⟨η,Real.sqrt (1-η^2)⟩

def staggered {k : ℕ} (η : ℝ) (i : SpinBasis k) : ℂ :=
  if i.val % 2 = 0 then 1 else phase η

-- ZH η 在零和一之间时，相位模长为一。
theorem staggered_norm {k : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (i : SpinBasis k) :
    ‖staggered η i‖ ^ 2 = 1 := by
  unfold staggered
  rw [← Complex.normSq_eq_norm_sq]
  split
  · simp
  · simp only [phase,Complex.normSq_apply]
    rw [show Real.sqrt (1 - η^2) * Real.sqrt (1 - η^2) = 1 - η^2 by
      rw [← pow_two, Real.sq_sqrt (by nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hη1)])]]
    ring

-- ZH 将给定的单位长度实振幅和交错相位构造成物理纯态。
def staggeredKet {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i ^ 2)=1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Ket (SpinBasis k) where
  vec i := (a i : ℂ) * staggered η i
  normalized' := by
    simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,staggered_norm hη0 hη1,
      mul_one,ha]

def staggeredState {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i ^ 2)=1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : SpinState k :=
  MState.pure (staggeredKet a ha η hη0 hη1)

-- ZH 交错相位不改变任何纵向矩。
theorem staggered_prob {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i ^ 2)=1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (i : SpinBasis k) :
    prob (staggeredState a ha η hη0 hη1) i = a i ^ 2 := by
  unfold prob staggeredState
  rw [MState.pure_apply,mul_comm,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  simp [staggeredKet,Ket.apply,mul_pow,staggered_norm hη0 hη1]

theorem staggered_variance {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i ^ 2)=1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    zVar (staggeredState a ha η hη0 hη1) = variance k a := by
  simp [zVar,zSecond_prob,zMean_prob,staggered_prob,variance]

-- ZH 对每对相邻谱态，交错相位将横向矩阵元的实贡献乘 η。
theorem adjacent_phase {k : ℕ} (η : ℝ) (i j : SpinBasis k)
    (adj : i.val+1=j.val ∨ j.val+1=i.val) :
    (staggered η i * conj (staggered η j)).re = η := by
  have mismatch : ¬ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by omega
  by_cases h : i.val%2=0
  · have h' : j.val%2≠0 := by omega
    simp [staggered,phase,h,h']
  · have h' : j.val%2=0 := by omega
    simp [staggered,phase,h,h']

theorem staggered_x {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i ^ 2)=1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    xMean (staggeredState a ha η hη0 hη1) = η*capacity k a := by
  rw [xMean_entries,capacity,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i.val+1=j.val ∨ j.val+1=i.val
  · have hp := adjacent_phase η i j h
    unfold staggeredState
    rw [MState.pure_apply]
    simp only [staggeredKet,Ket.apply,map_mul,Complex.conj_ofReal]
    rw [show (a i : ℂ) * staggered η i * ((a j : ℂ) * conj (staggered η j)) =
      ((a i*a j : ℝ) : ℂ) * (staggered η i * conj (staggered η j)) by
      push_cast; ring,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hp]
    ring
  · have h0 : entryX k i j = 0 := by simp [entryX,not_or.mp h]
    simp [h0]

-- ZH 对任意实振幅，各相邻相干可统一缩减到目标 μ。构造保持全部纵向矩。
theorem attain_below_capacity {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i ^ 2)=1)
    {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ capacity k a) :
    ∃ ρ : SpinState k, xMean ρ = μ ∧ zVar ρ = variance k a := by
  by_cases h : capacity k a = 0
  · have e : μ = 0 := by linarith
    exact ⟨staggeredState a ha 0 le_rfl (by norm_num), by simp [staggered_x,e],
      staggered_variance a ha 0 le_rfl (by norm_num)⟩
  · have H : 0 < capacity k a := lt_of_le_of_ne (h0.trans hμ) (Ne.symm h)
    let η := μ / capacity k a
    have hη0 : 0 ≤ η := div_nonneg h0 H.le
    have hη1 : η ≤ 1 := (div_le_one H).mpr hμ
    refine ⟨staggeredState a ha η hη0 hη1,?_,staggered_variance a ha η hη0 hη1⟩
    rw [staggered_x,show η * capacity k a = μ from div_mul_cancel₀ μ h]

-- ZH 在 x≥0 的物理域，F 的可行值集与非负单位实振幅的多项式可行值集精确相同。
theorem exact_polynomial_values {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    values k x =
      {v | ∃ a : SpinBasis k → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i^2)=1 ∧
        angle k*x ≤ capacity k a ∧ variance k a / angle k = v} := by
  ext v
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    exact ⟨amplitudes ρ,amplitudes_nonneg ρ,amplitudes_norm ρ,hρ ▸ xMean_le_capacity ρ,
      by rw [variance_eq]⟩
  · rintro ⟨a,_,ha,hcap,rfl⟩
    obtain ⟨ρ,hρ,hvar⟩ := attain_below_capacity a ha (mul_nonneg (by unfold angle; positivity) hx) hcap
    exact ⟨ρ,hρ,by rw [hvar]⟩

-- ZH 降低横向极化时，可保持同一个纵向方差。因此最小方差随非负 x 单调。
theorem values_antitone {k : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    values k y ⊆ values k x := by
  rw [exact_polynomial_values (hx.trans hxy),exact_polynomial_values hx]
  rintro v ⟨a,ha,h1,hcap,he⟩
  exact ⟨a,ha,h1,(mul_le_mul_of_nonneg_left hxy (by unfold angle; positivity)).trans hcap,he⟩

theorem F_mono {k : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : (values k y).Nonempty) :
    F k x ≤ F k y :=
  csInf_le_csInf (values_bdd k x) hy (values_antitone hx hxy)

#print axioms exact_polynomial_values
#print axioms F_mono
end OriginalSpin
