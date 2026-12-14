import Std

namespace Quensen.Extreme
open Std Lean.Grind

/-- Four times the discrete transverse extremum, equation (25). -/
def r4 (n : Nat) : Int := (n : Int) * ((n : Int) + 2) - (n % 2 : Nat)

-- ZH 对每个自然数 n，R(n+1)−R(n)=(⌊(n+1)/2⌋+1/2)。这里以四倍整数形式证明。
theorem r4_step (n : Nat) : r4 (n + 1) - r4 n = 4 * (((n + 1) / 2 : Nat) : Int) + 2 := by
  unfold r4
  simp only [Int.natCast_add, Int.cast_ofNat_Int]
  have h : ((n : Int) + 1) * ((n : Int) + 1 + 2) - (n : Int) * ((n : Int) + 2) = 2 * n + 3 := by
    grind
  omega
#print axioms r4_step

-- ZH 若 a≤b，则任意 d 步内，R 在 b 起算的总增量至少等于在 a 起算的总增量。
theorem r4_increment_le {a b : Nat} (hab : a ≤ b) (d : Nat) :
    r4 (a + d) - r4 a ≤ r4 (b + d) - r4 b := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := r4_step (a + d)
    have h₂ := r4_step (b + d)
    have h₃ : (a + d + 1) / 2 ≤ (b + d + 1) / 2 := by omega
    change r4 (a + (d + 1)) - r4 a ≤ r4 (b + (d + 1)) - r4 b
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    omega
#print axioms r4_increment_le

-- ZH 正块上限 k 的商余分解成立，且余数等于无截断的自然数差（式（26））。
theorem euclidean_partition {N k : Nat} (hk : 0 < k) :
    N = (N / k) * k + N % k ∧ N % k < k ∧ N % k = N - (N / k) * k := by
  refine ⟨?_, Nat.mod_lt _ hk, Nat.mod_eq_sub_div_mul⟩
  simpa [Nat.mul_comm] using (Nat.div_add_mod N k).symm
#print axioms euclidean_partition

/-- Four times the candidate partition extremum in equation (24). -/
def x4 (N k : Nat) : Int := (N / k : Nat) * r4 k + r4 (N % k)

-- ZH 对任意合法块 a 与余块 b，若和小于 k 可合并，否则填满 k 并留下一个余块。
theorem r4_pair_pack {a b k : Nat} (hk : 0 < k) (ha : a ≤ k) (hb : b < k) :
    r4 a + r4 b ≤ x4 (a + b) k := by
  unfold x4
  by_cases small : a + b < k
  · have inc := r4_increment_le (Nat.zero_le b) a
    simp only [Nat.zero_add] at inc
    rw [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
    have h₀ : r4 0 = 0 := rfl
    rw [h₀] at inc
    rw [Nat.add_comm b a] at inc
    omega
  · let d := k - b
    let c := a + b - k
    have hcab : c ≤ b := by dsimp [c]; omega
    have hc : c < k := by omega
    have h₁ : c + d = a := by dsimp [c, d]; omega
    have h₂ : b + d = k := by dsimp [d]; omega
    have h₃ : a + b = c + k := by dsimp [c]; omega
    have inc := r4_increment_le hcab d
    rw [h₁, h₂] at inc
    rw [h₃, Nat.add_div_right _ hk, Nat.div_eq_of_lt hc, Nat.add_mod_right,
      Nat.mod_eq_of_lt hc]
    omega
#print axioms r4_pair_pack

-- ZH 对总长 N、上限 k>0 的任意有限块长列表，R 之和不超过式（24）的 X。
theorem discrete_partition_bound {k : Nat} (hk : 0 < k) (ns : List Nat)
    (hcap : ∀ n ∈ ns, n ≤ k) : (ns.map r4).sum ≤ x4 ns.sum k := by
  induction ns with
  | nil => simp [x4, r4]
  | cons a ns ih =>
    simp only [List.forall_mem_cons] at hcap
    have htail := ih hcap.2
    have pair := r4_pair_pack hk hcap.1 (Nat.mod_lt ns.sum hk)
    have hsum : a + ns.sum = a + ns.sum % k + k * (ns.sum / k) := by
      have h := Nat.mod_add_div ns.sum k
      omega
    simp only [List.map_cons, List.sum_cons]
    rw [hsum]
    unfold x4 at *
    rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_left]
    simp only [Int.natCast_add, Int.add_mul]
    omega
#print axioms discrete_partition_bound

/-- The packing uses no zero-sized block when the remainder vanishes. -/
def packedSizes (N k : Nat) : List Nat :=
  List.replicate (N / k) k ++ if N % k = 0 then [] else [N % k]

-- ZH 满块及非零余块构成总长 N 的合法块列表，且其 R 和恰取 X（离散取等）。
theorem packed_extremizer {N k : Nat} (hk : 0 < k) :
    (packedSizes N k).sum = N ∧
    (∀ n ∈ packedSizes N k, 0 < n ∧ n ≤ k) ∧
    ((packedSizes N k).map r4).sum = x4 N k := by
  have rem := Nat.mod_lt N hk
  have div := Nat.div_add_mod N k
  unfold packedSizes x4
  by_cases h : N % k = 0
  · simp [h, r4, Nat.mul_comm, hk] at *
    grind
  · simp [h, Nat.mul_comm, div]
    intro n hn
    rcases hn with ⟨_, rfl⟩ | rfl
    · exact ⟨hk, Nat.le_refl _⟩
    · exact ⟨Nat.pos_of_ne_zero h, Nat.le_of_lt rem⟩
#print axioms packed_extremizer

-- ZH R(0)、R(1)、R(2)、R(3) 的四倍依次等于 0、2、8、14。
theorem discrete_small : r4 0 = 0 ∧ r4 1 = 2 ∧ r4 2 = 8 ∧ r4 3 = 14 := by decide +kernel
#print axioms discrete_small

-- ZH N=8、k=4 恰好两满块，N=11、k=4 另有一块余数 3，且一般上界包含 2+2+2 的情形。
theorem discrete_regressions : packedSizes 8 4 = [4, 4] ∧ packedSizes 11 4 = [4, 4, 3] ∧
    ([2, 2, 2].map r4).sum ≤ x4 6 3 := by decide +kernel
#print axioms discrete_regressions

end Quensen.Extreme
