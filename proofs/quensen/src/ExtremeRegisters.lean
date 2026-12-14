import ExtremePhysical
import Registers

noncomputable section

namespace Quensen.Extreme

open Matrix Physical Register
open scoped Matrix Kronecker ComplexOrder BigOperators
set_option maxHeartbeats 1500000

-- ZH 任意非空、至多一比特的真实块密度矩阵给出单比特方差输入。
theorem physicalQubit_chunk (b : Chunk) (hc : b.n ≤ 1) : QubitData b.m := by
  rcases b with ⟨n, hp, ρ⟩
  have hn : n=1 := by dsimp at hc; omega
  subst n
  have hz := twiceJ_sq_exp .z ρ
  have hsq : twiceJ .z 1 * twiceJ .z 1 = 1 := by
    rw [twiceJ_sq_succ .z 0]
    simp [twiceJ]
  have hpar : parity .z 1 = twiceJ .z 1 := by simp [parity, twiceJ]
  rw [hsq, expect_one] at hz
  have h := Collective.eq12 ρ.psd ρ.tr' hp
  change (expect ρ (twiceJ .x 1)/(1 : ℕ))^2+
    (expect ρ (twiceJ .y 1)/(1 : ℕ))^2+|expect ρ (parity .z 1)|^2 ≤ 1 at h
  rw [hpar, twiceJ_exp .z ρ, sq_abs] at h
  change expect ρ (J .z 1 * J .z 1)=1/4 ∧
      (expect ρ (twiceJ .x 1)/(1 : ℕ))^2+(expect ρ (twiceJ .y 1)/(1 : ℕ))^2+
        4*(expect ρ (J .z 1))^2 ≤ 1
  exact ⟨by linarith, by nlinarith only [h]⟩
#print axioms physicalQubit_chunk

-- ZH 任意真实非空块大小至多为二时，归一纵向方差满足自旋一闭式下界。
theorem physicalSpinTwo_chunk (b : Chunk) (hc : b.n ≤ 2) :
    b.m.j*spinOneG realRoots b.m.t ≤ b.m.v := by
  have hsize : b.n=1 ∨ b.n=2 := by have := b.pos; omega
  rcases hsize with h₁ | h₂
  · have ⟨hz, ht⟩ := physicalQubit_chunk b (by omega)
    have hj : b.m.j=(1:ℝ)/2 := by
      change (b.n:ℝ)/2=(1:ℝ)/2
      rw [h₁]
      norm_num
    have ht0 : 0 ≤ b.m.t := by unfold Block.t; positivity
    have ht1 : b.m.t ≤ 1 := by nlinarith only [ht, sq_nonneg b.m.z]
    have hq := qubit_above_spinOne realRoots ht0 ht1
    rw [hj]
    unfold Block.v
    rw [hz]
    linarith only [hq, ht]
  · rcases b with ⟨n, hp, ρ⟩
    change n=2 at h₂
    subst n
    let q : Chunk := ⟨2, hp, ρ⟩
    have hj : q.m.j=(1:ℝ) := by change (2:ℕ)/((2:ℝ))=1; norm_num
    have hx := mx q
    have hy := my q
    rw [hj, one_mul] at hx hy
    change q.m.x = expect ρ (J .x 2) at hx
    change q.m.y = expect ρ (J .y 2) at hy
    have hs : q.m.s = S ρ := (expect_add _ _ _).symm
    have heq : q.m = densitySpinTwoBlock ρ := by
      change (⟨2,q.m.x,q.m.y,q.m.s,expect ρ (J .z 2),expect ρ (J .z 2 * J .z 2)⟩ : Block ℝ) =
        densitySpinTwoBlock ρ
      rw [hx,hy,hs]
      rfl
    change q.m.j*spinOneG realRoots q.m.t ≤ q.m.v
    rw [hj, one_mul, heq]
    exact (physicalSpinTwo_mixed ρ).2
#print axioms physicalSpinTwo_chunk

end Quensen.Extreme
