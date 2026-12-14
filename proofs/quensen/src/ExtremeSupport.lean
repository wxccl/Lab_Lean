import ExtremeAnalytic

namespace Quensen.Extreme
open Std Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

-- ZH 合法分块的纵向方差和非负，且和为零时每个实际块的方差都为零。
theorem zero_variance_blocks {k : Nat} (bs : List (Block R)) (h : ∀ b ∈ bs, BlockConditions k b) :
    0 ≤ totalV bs ∧ (totalV bs=0 → ∀ b ∈ bs, b.v=0) := by
  induction bs with
  | nil => simp [totalV]
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨h0, hs⟩ := ih h.2
    have hb := h.1.variance
    refine ⟨?_, ?_⟩
    · change 0 ≤ b.v+totalV bs
      grind
    · intro hz
      change b.v+totalV bs=0 at hz
      have hbz : b.v=0 := by grind
      have htz : totalV bs=0 := by grind
      simp only [List.forall_mem_cons]
      exact ⟨hbz, hs htz⟩
#print axioms zero_variance_blocks

-- ZH 非空块若满足 Robertson 且纵向方差为零，则横向两个一阶矩均为零。
theorem robertson_zero_means {k : Nat} {b : Block R} (h : BlockConditions k b)
    (hR : RobertsonData b) (hz : b.v=0) : b.x=0 ∧ b.y=0 := by
  have hJ₀ : (spinLength 0 : R)=0 := by unfold spinLength; grind
  have hJ' := spinLength_lt (R := R) h.pos
  rw [hJ₀] at hJ'
  have hJ : 0 < b.j := hJ'
  have hJ2 : 0 < b.j^2 := by have g := OrderedRing.mul_pos hJ hJ; grind
  have hx := OrderedRing.sq_nonneg (a := b.x)
  have hy := OrderedRing.sq_nonneg (a := b.y)
  obtain ⟨Vy, hr, _⟩ := hR
  rw [hz] at hr
  have hp := OrderedRing.mul_lt_mul_of_pos_left (a := 0) (b := b.t) (c := b.j^2)
  have ht : b.t ≤ 0 := by
    by_cases ht : b.t ≤ 0
    · exact ht
    · have hmul := hp (by grind : 0 < b.t) hJ2
      grind
  unfold Block.t at ht
  have ex : b.x*b.x = 0 := by grind
  have ey : b.y*b.y = 0 := by grind
  grind
#print axioms robertson_zero_means

-- ZH 纵向二阶矩为零且局域满足 Robertson 时，纯分块的两个横向总均值都为零。
theorem product_support_robertson {k : Nat} (bs : List (Block R))
    (hp : ∀ b ∈ bs, BlockConditions k b) (hr : ∀ b ∈ bs, RobertsonData b)
    (hz : (productOutcome bs).z2=0) : sumX bs=0 ∧ sumY bs=0 := by
  have h := zero_variance_blocks bs hp
  have hsq := OrderedRing.sq_nonneg (a := totalZ bs)
  change totalV bs+(totalZ bs)^2=0 at hz
  have hv : totalV bs=0 := by grind
  have hm : ∀ b ∈ bs, b.x=0 ∧ b.y=0 :=
    fun b hb => robertson_zero_means (hp b hb) (hr b hb) (h.2 hv b hb)
  clear hz hv h hp hr hsq
  induction bs with
  | nil => simp [sumX, sumY]
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at hm
    obtain ⟨hX, hY⟩ := ih hm.2
    change b.j*b.x+sumX bs=0 ∧ b.j*b.y+sumY bs=0
    rw [hX, hY, hm.1.1, hm.1.2]
    grind
#print axioms product_support_robertson

-- ZH 在满足局域 Robertson 输入的有限 k-分块混合矩模型中，E(Jz²)=0 推出式（27）。
theorem support27_robertson {N k : Nat} {m : Outcome R}
    (hk : 0 < k) (h : Produced RobertsonData N k m) (hz : m.z2=0) : m.s ≤ xBound N k := by
  exact support27 hk h (fun bs _ hp hr hzero => product_support_robertson bs hp hr hzero) hz
#print axioms support27_robertson

end Quensen.Extreme
