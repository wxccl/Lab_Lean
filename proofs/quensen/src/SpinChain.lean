import OriginalSpinReduction
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators Matrix
namespace OriginalSpin

set_option maxHeartbeats 1800000

-- ZH 有限自旋表的横向期望上限按相邻谱值求和，每条边计两个方向。
theorem capacity_chain {k : ℕ} (a : SpinBasis k → ℝ) :
    capacity k a = ∑ i : Fin k, 2 * edge k i.val * a i.castSucc * a i.succ := by
  let C (i j : SpinBasis k) := if i.val+1=j.val then edge k i.val*(a i*a j) else 0
  have hC (i j : SpinBasis k) : entryX k i j * (a i*a j) = C i j+C j i := by
    unfold entryX C
    by_cases h : i.val+1=j.val
    · have h' : j.val+1≠i.val := by omega
      simp [h,h']
    · by_cases h' : j.val+1=i.val
      · simp [h,h',mul_comm (a i) (a j)]
      · simp [h,h']
  rw [capacity]
  simp only [hC,Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, C j i) = ∑ i, ∑ j, C i j from Finset.sum_comm]
  have hlast : (∑ j, C (Fin.last k) j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h : k+1≠j.val := by omega
    simp [C,h]
  rw [Fin.sum_univ_castSucc,hlast,add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have t : ∑ j, C i.castSucc j = edge k i.val*(a i.castSucc*a i.succ) := by
    rw [Finset.sum_eq_single i.succ]
    · simp [C,Fin.val_succ]
    · intro j _ hj
      have hv : i.val+1 ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [C,hv]
    · simp
  rw [t]
  ring

-- ZH 二项式系数去掉自旋链的根号。结论连接归一化谱基和含整数权重的二次型。
theorem binomial_edge (k i : ℕ) (hi : i<k) :
    2*edge k i * Real.sqrt ((k.choose i:ℕ):ℝ) * Real.sqrt ((k.choose (i+1):ℕ):ℝ) =
      ((k:ℝ)-i)*((k.choose i:ℕ):ℝ) := by
  have h : (k-i)*k.choose i = (i+1)*k.choose (i+1) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    calc
      (m+1-i)*(m+1).choose i = (m+1)*m.choose i := by
        simpa only [Nat.mul_comm] using (Nat.choose_mul_succ_eq m i).symm
      _ = (i+1)*(m+1).choose (i+1) := by rw [Nat.add_one_mul_choose_eq,mul_comm]
  have hcast := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast [Nat.cast_sub hi.le] at hcast
  let w : ℝ := (k:ℝ) - i
  let b : ℝ := i+1
  let c : ℝ := k.choose i
  let d : ℝ := k.choose (i+1)
  have hW : 0 ≤ w := by unfold w; exact sub_nonneg.mpr (by exact_mod_cast hi.le)
  have hB : 0 ≤ b := by unfold b; positivity
  have hC : 0 ≤ c := by unfold c; positivity
  have hD : 0 ≤ d := by unfold d; positivity
  have hbc : w*c = b*d := hcast
  have e : (w*b)*(c*d) = (w*c)^2 := by
    calc
      (w*b)*(c*d) = (w*c)*(b*d) := by ring
      _ = _ := by rw [← hbc,pow_two]
  change 2*(Real.sqrt (w*b)/2)*Real.sqrt c*Real.sqrt d = w*c
  rw [show 2*(Real.sqrt (w*b)/2)=Real.sqrt (w*b) by ring,mul_assoc,
    ← Real.sqrt_mul hC, ← Real.sqrt_mul (mul_nonneg hW hB),e,
    Real.sqrt_sq (mul_nonneg hW hC)]

-- ZH 相邻权重均可用有理数计算的三对角二次型。
def chainForm (k : ℕ) (d e a : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k+1), d i * a i ^ 2) +
    ∑ i ∈ Finset.range k, 2 * e i * a i * a (i+1)

def pivots {R : Type} [Field R] (d e : ℕ → R) : ℕ → R
  | 0 => d 0
  | i+1 => d (i+1)-(e i)^2/pivots d e i

-- ZH LDL 正主元证明对任意实向量的二次型非负。零或负主元不能通过此判定。
theorem chain_of_pivots (k : ℕ) (d e a : ℕ → ℝ)
    (hp : ∀ i ≤ k, 0 < pivots d e i) : 0 ≤ chainForm k d e a := by
  have hStrong (n : ℕ) (h : ∀ i ≤ n, 0 < pivots d e i) :
      0 ≤ chainForm n d e a - pivots d e n * a n ^ 2 := by
    induction n with
    | zero => simp [chainForm,pivots]
    | succ n ih =>
      have p := h n (Nat.le_succ n)
      have hprev := ih fun i hi => h i (Nat.le_trans hi (Nat.le_succ n))
      unfold chainForm at hprev ⊢
      rw [Finset.sum_range_succ (fun i => d i * a i ^ 2) (n+1),
        Finset.sum_range_succ (fun i => 2 * e i * a i * a (i+1)) n,pivots]
      have hsq := mul_nonneg p.le (sq_nonneg (a n + e n / pivots d e n * a (n+1)))
      have he : pivots d e n * (a n + e n / pivots d e n * a (n+1))^2 =
          pivots d e n * a n ^ 2 + (2*e n*a n*a (n+1)) +
            (e n)^2 / pivots d e n * a (n+1)^2 := by
        field_simp [p.ne']
        ring
      rw [he] at hsq
      linarith only [hprev,hsq]
  linarith only [hStrong k hp,mul_nonneg (hp k le_rfl).le (sq_nonneg (a k))]

#print axioms capacity_chain
#print axioms binomial_edge
#print axioms chain_of_pivots
end OriginalSpin
