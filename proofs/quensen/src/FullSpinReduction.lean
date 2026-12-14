import DickeBasis
import OriginalSpinReduction
import SpinChain

noncomputable section
open Matrix
open Physical Physical.DickeBasis
open scoped BigOperators Matrix ComplexConjugate

namespace OriginalSpin
set_option maxHeartbeats 1800000

abbrev FlipEdge (n : ℕ) := Basis n × Fin n

def invertEdge {n : ℕ} : Equiv.Perm (FlipEdge n) where
  toFun e := (flip e.1 e.2,e.2)
  invFun e := (flip e.1 e.2,e.2)
  left_inv e := by simp only [DickeBasis.flip_flip]
  right_inv e := by simp only [DickeBasis.flip_flip]

def countIndex {n : ℕ} (p : Basis n) : Fin (n+1) :=
  ⟨negativeCount n p,Nat.lt_succ_of_le (negativeCount_le p)⟩

def sourceProb {n : ℕ} (ρ : MState (Basis n)) (p : Basis n) : ℝ := (ρ.m p p).re

def layerProb {n : ℕ} (ρ : MState (Basis n)) (r : ℕ) : ℝ :=
  ∑ p ∈ layer n r, sourceProb ρ p

def layerAmp {n : ℕ} (ρ : MState (Basis n)) (i : SpinBasis n) : ℝ :=
  Real.sqrt (layerProb ρ i.val)

def rising {n : ℕ} (e : FlipEdge n) : Prop :=
  negativeCount n (flip e.1 e.2) = negativeCount n e.1 + 1

instance risingDec {n : ℕ} (e : FlipEdge n) : Decidable (rising e) :=
  inferInstanceAs (Decidable (_ = _))

def edgeLayer {n : ℕ} (r : ℕ) : Finset (FlipEdge n) :=
  Finset.univ.filter (fun e => negativeCount n e.1 = r ∧ rising e)

def reverseLayer {n : ℕ} (r : ℕ) : Finset (FlipEdge n) :=
  Finset.univ.filter (fun e => negativeCount n e.1 = r+1 ∧
    negativeCount n (flip e.1 e.2)+1 = negativeCount n e.1)

-- ZH 反转有向边给出相邻磁化层间的严格双射。
theorem invert_mem {n r : ℕ} {e : FlipEdge n} :
    invertEdge e ∈ reverseLayer r ↔ e ∈ edgeLayer r := by
  unfold reverseLayer edgeLayer
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change ((negativeCount n (flip e.1 e.2)=r+1) ∧
    negativeCount n (flip (flip e.1 e.2) e.2)+1=negativeCount n (flip e.1 e.2)) ↔
    (negativeCount n e.1=r ∧ negativeCount n (flip e.1 e.2)=negativeCount n e.1+1)
  rw [DickeBasis.flip_flip]
  omega

-- ZH 每条有向边恰有一个方向使负模式数增加。
theorem invert_rising {n : ℕ} (e : FlipEdge n) : rising (invertEdge e) ↔ ¬ rising e := by
  have h := Physical.negativeCount_flip n e.2 e.1
  change (negativeCount n (flip e.1 e.2):ℤ) = _ at h
  simp only [rising,invertEdge,Equiv.coe_fn_mk,DickeBasis.flip_flip]
  by_cases x : bitAt n e.2 e.1 = 0 <;> simp [x] at h <;> omega

-- ZH 每层概率非负且平方根振幅保持该概率。
theorem layerAmp_sq {n : ℕ} (ρ : MState (Basis n)) (i : Fin (n+1)) :
    layerAmp ρ i ^ 2 = layerProb ρ i.val := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun p _ => Physical.diagonal_weight_nonneg ρ p

-- ZH 按磁化层求和与枚举全部基矢一致。权重函数只读取层标签。
theorem layerSum {n : ℕ} (f : Basis n → ℝ) (g : SpinBasis n → ℝ) :
    (∑ i : SpinBasis n, (∑ p ∈ layer n i.val, f p) * g i) =
      ∑ p, f p * g (countIndex p) := by
  simp only [Finset.sum_mul,layer,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have he (i : Fin (n+1)) : negativeCount n p = i.val ↔ countIndex p = i :=
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [he]
  rw [Finset.sum_eq_single (countIndex p)]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem layerAmp_norm {n : ℕ} (ρ : MState (Basis n)) : (∑ i, layerAmp ρ i ^ 2)=1 := by
  simpa only [layerAmp_sq,layerProb,mul_one,sourceProb,Physical.diagonal_weight_sum] using
    layerSum (sourceProb ρ) (fun _ => 1)

-- ZH 相邻的上行边对每个源点恰重复 n−r 次。
theorem edge_source_sum {n r : ℕ} (f : Basis n → ℝ) :
    (∑ e ∈ (edgeLayer r : Finset (FlipEdge n)), f e.1) =
      ((n-r : ℕ):ℝ) * (∑ p ∈ layer n r, f p) := by
  simp only [edgeLayer,Finset.sum_filter,Fintype.sum_prod_type,layer,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : negativeCount n p = r
  · simp only [h,true_and,ite_true]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have c := flip_up_card p
    rw [h] at c
    rw [show (Finset.univ.filter (fun i : Fin n => rising (p,i))).card = n-r by
      simpa [rising,h] using c]
  · simp [h]

-- ZH 相邻的下行边对每个目标点恰重复 r+1 次。
theorem edge_destination_sum {n r : ℕ} (f : Basis n → ℝ) :
    (∑ e ∈ (edgeLayer r : Finset (FlipEdge n)), f (flip e.1 e.2)) =
      ((r+1 : ℕ):ℝ) * (∑ p ∈ layer n (r+1), f p) := by
  have hi : (∑ e ∈ (edgeLayer r : Finset (FlipEdge n)), f (flip e.1 e.2)) =
      ∑ e ∈ (reverseLayer r : Finset (FlipEdge n)), f e.1 := by
    simp only [edgeLayer,reverseLayer,Finset.sum_filter]
    apply Fintype.sum_equiv (invertEdge (n:=n))
    intro e
    have h : (negativeCount n (invertEdge e).1 = r+1 ∧
        negativeCount n (flip (invertEdge e).1 (invertEdge e).2)+1 = negativeCount n (invertEdge e).1) ↔
        (negativeCount n e.1 = r ∧ rising e) := by
      simpa only [reverseLayer,edgeLayer,Finset.mem_filter,Finset.mem_univ,true_and] using
        (invert_mem (n:=n) (r:=r) (e:=e))
    simp only [h]
    rfl
  rw [hi]
  simp only [reverseLayer,Finset.sum_filter,Fintype.sum_prod_type,layer,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : negativeCount n p = r+1
  · simp only [h,true_and,ite_true]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have c := flip_down_card p
    rw [h] at c
    rw [c]
  · simp [h]

-- ZH 不要求全对称的密度矩阵中，相邻层之间的相干总和受真实图度与层概率约束。
theorem edge_sum_le {n : ℕ} (ρ : MState (Basis n)) (i : Fin n) :
    (∑ e ∈ edgeLayer i.val, (ρ.m e.1 (flip e.1 e.2)).re) ≤
      2 * edge n i.val * layerAmp ρ i.castSucc * layerAmp ρ i.succ := by
  let a := fun p : Basis n => Real.sqrt ((ρ.m p p).re)
  let r := ∑ e ∈ (edgeLayer i.val : Finset (FlipEdge n)), a e.1 * a (flip e.1 e.2)
  have h0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => by unfold a; positivity
  have hp (p : Basis n) : a p^2 = sourceProb ρ p :=
    Real.sq_sqrt (Physical.diagonal_weight_nonneg ρ p)
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (edgeLayer i.val)
    (fun e : FlipEdge n => a e.1) (fun e => a (flip e.1 e.2))
  simp only [hp,edge_source_sum,edge_destination_sum] at hC
  change r^2 ≤ ((n-i.val : ℕ):ℝ) * layerProb ρ i.val *
    (((i.val+1 : ℕ):ℝ)*layerProb ρ (i.val+1)) at hC
  have hL : (∑ e ∈ edgeLayer i.val, (ρ.m e.1 (flip e.1 e.2)).re) ≤ r :=
    Finset.sum_le_sum fun e _ => realCoherence_le ρ e.1 (flip e.1 e.2)
  refine hL.trans ?_
  have hmean (m : ℕ) : 0 ≤ layerProb ρ m :=
    Finset.sum_nonneg fun p _ => Physical.diagonal_weight_nonneg ρ p
  have hmean0 := hmean i.val
  have hmean1 := hmean (i.val+1)
  have hW : 0 ≤ (n:ℝ)-i.val := by exact sub_nonneg.mpr (by exact_mod_cast i.isLt.le)
  have hI : 0 ≤ (i.val:ℝ)+1 := by positivity
  have scale := mul_nonneg hW hI
  have probabilities := mul_nonneg hmean0 hmean1
  have hs : r^2 ≤ (((n:ℝ)-i.val)*((i.val:ℝ)+1))*(layerProb ρ i.val*layerProb ρ (i.val+1)) := by
    rw [Nat.cast_sub i.isLt.le,Nat.cast_add,Nat.cast_one] at hC
    calc
      _ ≤ (((n:ℝ)-i.val)*layerProb ρ i.val)*(((i.val:ℝ)+1)*layerProb ρ (i.val+1)) := hC
      _ = _ := by ring
  have h := (Real.le_sqrt h0 (mul_nonneg scale probabilities)).mpr hs
  rw [Real.sqrt_mul scale,Real.sqrt_mul hmean0] at h
  refine h.trans_eq ?_
  unfold edge layerAmp
  simp only [Fin.val_castSucc,Fin.val_succ]
  ring

#print axioms layerAmp_norm
#print axioms edge_sum_le
end OriginalSpin
