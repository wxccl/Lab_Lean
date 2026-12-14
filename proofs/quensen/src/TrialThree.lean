import OriginalSpinDomain

noncomputable section
open scoped BigOperators
namespace OriginalSpin
set_option maxHeartbeats 1800000

def tripletProb (K : ℕ) (v : ℝ) (i : Fin (2*K+1)) : ℝ :=
  (if i.val=K then 1-v else 0) + (if i.val=K-1 then v/2 else 0) + (if i.val=K+1 then v/2 else 0)

def tripletAmp (K : ℕ) (v : ℝ) (i : Fin (2*K+1)) : ℝ := Real.sqrt (tripletProb K v i)

theorem triplet_nonneg (K : ℕ) {v : ℝ} (h0 : 0≤v) (h1 : v≤1) (i : Fin (2*K+1)) :
    0 ≤ tripletProb K v i := by
  unfold tripletProb
  exact add_nonneg (add_nonneg (by split <;> linarith) (by split <;> linarith)) (by split <;> linarith)

theorem triplet_sq (K : ℕ) {v : ℝ} (h0 : 0≤v) (h1 : v≤1) (i : Fin (2*K+1)) :
    tripletAmp K v i ^ 2 = tripletProb K v i := Real.sq_sqrt (triplet_nonneg K h0 h1 i)

theorem sum_at_index {n r : ℕ} (h : r<n) (c : ℝ) (f : Fin n → ℝ) :
    (∑ i, (if i.val=r then c else 0)*f i) = c * f ⟨r,h⟩ := by
  rw [Finset.sum_eq_single (⟨r,h⟩ : Fin n)]
  · simp
  · intro i _ hn
    have hu : i.val≠r := fun he => hn (Fin.ext he)
    simp [hu]
  · simp

-- ZH 三个中心谱态权重为 v/2、1−v、v/2，对应纵向本征值 −1、0、1。
theorem triplet_expected {K : ℕ} (hK : 0<K) (v : ℝ) (f : Fin (2*K+1) → ℝ) :
    (∑ i, tripletProb K v i * f i) = (1-v)*f ⟨K,by omega⟩
      + v/2*f ⟨K-1,by omega⟩ + v/2*f ⟨K+1,by omega⟩ := by
  simp only [tripletProb,add_mul,Finset.sum_add_distrib]
  rw [sum_at_index (r:=K) (by omega),sum_at_index (r:=K-1) (by omega),
    sum_at_index (r:=K+1) (by omega)]

theorem triplet_norm {K : ℕ} (hK : 0<K) {v : ℝ} (h0 : 0≤v) (h1 : v≤1) :
    (∑ i, tripletAmp K v i^2)=1 := by
  simp only [triplet_sq K h0 h1]
  have h := triplet_expected hK v (fun _ => 1)
  simp only [mul_one] at h
  linarith

theorem triplet_var {K : ℕ} (hK : 0<K) {v : ℝ} (h0 : 0≤v) (h1 : v≤1) :
    variance (2*K) (tripletAmp K v) = v := by
  have left : magnetic (2*K) ⟨K-1,by omega⟩ = -1 := by
    have h := Nat.cast_sub (R:=ℝ) (show 1≤K by omega)
    unfold magnetic angle
    simp only [h,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  have mid : magnetic (2*K) ⟨K,by omega⟩ = 0 := by
    unfold magnetic angle
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    ring
  have right : magnetic (2*K) ⟨K+1,by omega⟩ = 1 := by
    unfold magnetic angle
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    ring
  have e1 := triplet_expected hK v (magnetic (2*K))
  have e2 := triplet_expected hK v (fun i => magnetic (2*K) i ^ 2)
  simp only [left,mid,right] at e1 e2
  simp only [variance,triplet_sq K h0 h1]
  rw [e1,e2]
  ring

-- ZH 两条中心相邻跃迁的矩阵元完全相同。
theorem triplet_edges {K : ℕ} (hK : 0<K) :
    2*edge (2*K) (K-1) = Real.sqrt ((K:ℝ)*(K+1)) ∧
    2*edge (2*K) K = Real.sqrt ((K:ℝ)*(K+1)) := by
  have hp := Nat.cast_sub (R:=ℝ) (show 1≤K by omega)
  constructor <;> unfold edge
  · simp only [Nat.cast_mul,Nat.cast_ofNat,hp,Nat.cast_one]
    rw [show (2*(K:ℝ)-(K-1))*((K:ℝ)-1+1) = (K:ℝ)*(K+1) by ring]
    ring
  · simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [show (2*(K:ℝ)-K)*((K:ℝ)+1) = (K:ℝ)*(K+1) by ring]
    ring

-- ZH 中心三态的横向相干至少达到两条相邻跃迁之和。
theorem triplet_capacity {K : ℕ} (hK : 0<K) {v : ℝ} (h0 : 0≤v) (h1 : v≤1) :
    2*Real.sqrt ((K:ℝ)*(K+1))*Real.sqrt (1-v)*Real.sqrt (v/2) ≤
      capacity (2*K) (tripletAmp K v) := by
  let l : Fin (2*K) := ⟨K-1,by omega⟩
  let c : Fin (2*K) := ⟨K,by omega⟩
  have hne : l≠c := by
    intro h
    have s := congrArg Fin.val h
    change K-1=K at s
    omega
  let g (i : Fin (2*K)) :=
    2 * edge (2*K) i.val * tripletAmp K v i.castSucc * tripletAmp K v i.succ
  have hsum : (∑ i ∈ ({l,c}:Finset _), g i) ≤ (∑ i, g i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by
      unfold g edge tripletAmp; positivity)
  rw [capacity_chain]
  change _ ≤ ∑ i, g i
  apply le_trans _ hsum
  rw [Finset.sum_pair hne]
  have hP0 : tripletProb K v l.castSucc = v/2 := by
    simp [tripletProb,l,show K-1≠K by omega,show K-1≠K+1 by omega]
  have hP1 : tripletProb K v l.succ = 1-v := by
    simp [tripletProb,l,show K-1+1=K by omega,show K≠K-1 by omega]
  have hP2 : tripletProb K v c.castSucc = 1-v := by
    simp [tripletProb,c,show K≠K-1 by omega]
  have hP3 : tripletProb K v c.succ = v/2 := by
    simp [tripletProb,c,show K+1≠K-1 by omega]
  unfold g tripletAmp
  rw [hP0,hP1,hP2,hP3]
  change _ ≤ (2*edge (2*K) (K-1))*_ * _ + (2*edge (2*K) K)*_ * _
  rw [(triplet_edges hK).1,(triplet_edges hK).2]
  linarith only [show 2*Real.sqrt ((K:ℝ)*(K+1))*Real.sqrt (1-v)*Real.sqrt (v/2) =
    Real.sqrt ((K:ℝ)*(K+1))*Real.sqrt (v/2)*Real.sqrt (1-v)
      + Real.sqrt ((K:ℝ)*(K+1))*Real.sqrt (1-v)*Real.sqrt (v/2) by ring]

-- ZH 若所需 a 的横向均值平方在中心三态容量内，就得到原函数的真可行上界。
theorem G_trial {K : ℕ} (hK : 0<K) {u v : ℝ} (hu : 0≤u) (hv0 : 0≤v) (hv1 : v≤1)
    (hvariance : (K:ℝ)^2*u ≤ 2*(K:ℝ)*(K+1)*v*(1-v)) :
    G (2*K) u ≤ v/(K:ℝ) := by
  have hangle : angle (2*K)=(K:ℝ) := by unfold angle; push_cast; ring
  let H := 2*Real.sqrt ((K:ℝ)*(K+1))*Real.sqrt (1-v)*Real.sqrt (v/2)
  have hnonneg : 0≤H := by unfold H; positivity
  have hnorm : H^2 = 2*(K:ℝ)*(K+1)*v*(1-v) := by
    unfold H
    simp only [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ (K:ℝ)*(K+1)),
      Real.sq_sqrt (sub_nonneg.mpr hv1),Real.sq_sqrt (by positivity : 0≤v/2)]
    ring
  have hcap : angle (2*K)*Real.sqrt u ≤ H := by
    rw [hangle]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) hnonneg
    rw [mul_pow,Real.sq_sqrt hu,hnorm]
    exact hvariance
  obtain ⟨ρ,hρ,hv⟩ := attain_below_capacity (tripletAmp K v) (triplet_norm hK hv0 hv1)
    (mul_nonneg (by rw [hangle]; positivity) (Real.sqrt_nonneg _)) (hcap.trans (triplet_capacity hK hv0 hv1))
  have a := F_le_state ρ hρ
  rw [hv,triplet_var hK hv0 hv1,hangle] at a
  exact a

#print axioms triplet_var
#print axioms triplet_capacity
#print axioms G_trial
end OriginalSpin
