import SpinChain

noncomputable section
open scoped BigOperators
namespace OriginalSpin
set_option maxHeartbeats 1800000

-- ZH 沿 x 极化的振幅是根号二项式在 2^k 下的归一化，适用于任意正 k。
def polarized (k : ℕ) (i : SpinBasis k) : ℝ :=
  Real.sqrt (((k.choose i.val:ℕ):ℝ)) / Real.sqrt ((2:ℝ)^k)

theorem polarized_norm (k : ℕ) : (∑ i, polarized k i ^ 2) = 1 := by
  have sums : (∑ i : SpinBasis k, (k.choose i.val:ℝ)) = (2:ℝ)^k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (k.choose i:ℝ))]
    exact_mod_cast Nat.sum_range_choose k
  simp only [polarized,div_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^k),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [←Finset.sum_div,sums,div_self (by positivity)]

-- ZH 二项式连接恒等式证明最大相邻相干达到 j，而无需引入外加极化命题。
theorem polarized_capacity (k : ℕ) : capacity k (polarized k) = angle k := by
  cases k with
  | zero => simp [capacity_chain,angle]
  | succ k =>
    rw [capacity_chain]
    have p : 0 < Real.sqrt ((2:ℝ)^(k+1)) := Real.sqrt_pos.mpr (by positivity)
    have term (i : Fin (k+1)) :
        2 * edge (k+1) i.val * polarized (k+1) i.castSucc * polarized (k+1) i.succ =
        ((k:ℝ)+1) * ((k.choose i.val:ℕ):ℝ)/2^(k+1) := by
      have e := binomial_edge (k+1) i.val i.isLt
      have g := Nat.choose_mul_succ_eq k i.val
      have gg := congrArg (fun n : ℕ => (n:ℝ)) g
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.le_of_lt i.isLt),Nat.cast_add,Nat.cast_one] at gg
      calc
        _ = (2 * edge (k+1) i.val * Real.sqrt (((k+1).choose i.val:ℕ):ℝ) *
            Real.sqrt (((k+1).choose (i.val+1):ℕ):ℝ)) / (Real.sqrt ((2:ℝ)^(k+1)))^2 := by
          unfold polarized
          simp only [Fin.val_castSucc,Fin.val_succ]
          field_simp [p.ne']
        _ = _ := by
          rw [e,Real.sq_sqrt (by positivity)]
          push_cast
          congr 1
          linarith only [gg]
    simp_rw [term]
    have sum : (∑ i : Fin (k+1), (k.choose i.val:ℝ)) = (2:ℝ)^k := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (k.choose i:ℝ))]
      exact_mod_cast Nat.sum_range_choose k
    rw [←Finset.sum_div,←Finset.mul_sum,sum,angle,Nat.cast_succ,pow_succ]
    field_simp [show (2:ℝ)^k ≠ 0 by positivity]
    <;> ring

-- ZH 对每个正自旋的合法归一均值，约束至少包含一个物理纯态。
theorem values_nonempty {k : ℕ} {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    (values k x).Nonempty := by
  have ha : angle k*x ≤ capacity k (polarized k) := by
    rw [polarized_capacity]
    linarith only [mul_le_mul_of_nonneg_left hx1 (show 0≤angle k by unfold angle; positivity)]
  obtain ⟨ρ,hρ,_⟩ := attain_below_capacity (polarized k) (polarized_norm k)
    (mul_nonneg (by unfold angle; positivity) hx) ha
  exact ⟨zVar ρ/angle k,ρ,hρ,rfl⟩

-- ZH 利用有限维闭有界实振幅域和连续方差函数，证明原函数的最小值确实取到。
theorem F_isLeast {k : ℕ} {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    IsLeast (values k x) (F k x) := by
  let P := {a : SpinBasis k → ℝ | (∀ i, 0 ≤ a i) ∧ (∑ i, a i^2)=1 ∧ angle k*x ≤ capacity k a}
  let B := Set.Icc (fun _ : SpinBasis k => (0:ℝ)) (fun _ => (1:ℝ))
  let H := {a : SpinBasis k → ℝ | (∑ i, a i ^ 2)=1}
  let C := {a : SpinBasis k → ℝ | angle k*x ≤ capacity k a}
  have hCont : Continuous (capacity k) := by unfold capacity; fun_prop
  have hPC : P = (B ∩ H) ∩ C := by
    ext a
    constructor
    · rintro ⟨h0,h1,hX⟩
      have h2 (i : SpinBasis k) : a i ≤ 1 := by
        have hsq := Finset.single_le_sum (s := Finset.univ) (f:=fun j => a j^2)
          (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
        rw [h1] at hsq
        nlinarith [h0 i]
      exact ⟨⟨⟨h0,h2⟩,h1⟩,hX⟩
    · rintro ⟨⟨hB,hN⟩,hC⟩
      exact ⟨hB.1,hN,hC⟩
  have comp : IsCompact P := by
    rw [hPC]
    exact (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)).inter_right
      (isClosed_le continuous_const hCont)
  have hVal : values k x = (fun a => variance k a / angle k) '' P := by
    rw [exact_polynomial_values hx]
    ext v
    constructor
    · rintro ⟨a,ha,hn,hcap,rfl⟩
      exact ⟨a,⟨ha,hn,hcap⟩,rfl⟩
    · rintro ⟨a,⟨ha,hn,hcap⟩,rfl⟩
      exact ⟨a,ha,hn,hcap,rfl⟩
  have vComp : IsCompact (values k x) := by
    rw [hVal]
    exact comp.image (by unfold variance; fun_prop)
  exact vComp.isLeast_sInf (values_nonempty hx hx1)

-- ZH 合法物理域上 G 随平方极化单调。该结论未使用凸性。
theorem G_mono {k : ℕ} {u v : ℝ} (huv : u≤v) (hv : v≤1) : G k u ≤ G k v := by
  unfold G
  apply F_mono (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt huv)
  exact values_nonempty (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hv)

#print axioms polarized_capacity
#print axioms F_isLeast
#print axioms G_mono
end OriginalSpin
