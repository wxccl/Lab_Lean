import ExtremeMixture

namespace Quensen.Extreme
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

-- ZH 单比特的 Bloch 球给出 V(Lz)/(1/2)≥t/2，且纯态 Bloch 球边界达到等号。
theorem qubit_lower {x y z : R} (h : x^2+y^2+z^2 ≤ 1) :
    (x^2+y^2)/2 ≤ (1-z^2)/2 := by grind
#print axioms qubit_lower

-- ZH 对任意 0≤t≤1，若 z≥0 且 z²=1−t，则 Bloch 球边界 (x,0,z) 给出 V/(1/2)=t/2。
theorem qubit_attainment {t x z : R} (hx : x^2=t) (hz : z^2=1-t) :
    x^2+z^2=1 ∧ (1-z^2)/2=t/2 := by grind
#print axioms qubit_attainment

-- ZH 在 k=1、N>1 时，印刷式（22）代入 G(t)=t/2 后的右侧仍含 3N/4，式（28）则含 N/2。
theorem k1_eq22_formula {N : Nat} (hN : 1 < N) (S : R) :
    (spinLength N : R) * (u22 N 1 S/2) = (S-3*Nat.cast N/4)/(Nat.cast N-1) := by
  obtain ⟨hp, _⟩ := denominators (R := R) (by decide : 0 < 1) hN
  have hn : (1 : R) < Nat.cast N := by
    have h := OrderedRing.natCast_lt_natCast_of_lt (R := R) _ _ hN
    simpa only [Semiring.natCast_one] using h
  unfold u22 spinLength at *
  simp only [Semiring.natCast_one] at *
  have hne : ((Nat.cast N : R)-1) ≠ 0 := by grind
  have hp' : ((Nat.cast N : R)/2)*(Nat.cast N/2-1/2) ≠ 0 := by grind
  have hcancel := Field.div_mul_cancel (x := S-Nat.cast N/2*(1/2+1)) hp'
  have hd := Field.div_mul_cancel (x := S-3*Nat.cast N/4) hne
  have hd' : (Nat.cast N : R)/2 * (Nat.cast N/2-1/2) = (Nat.cast N)*(Nat.cast N-1)/4 := by grind
  have heq : ((Nat.cast N : R)/2 * ((S - Nat.cast N/2*(1/2+1)) /
      (Nat.cast N/2*(Nat.cast N/2-1/2)) / 2)) * (Nat.cast N-1) = S-3*Nat.cast N/4 := by
    grind
  rw [← hd] at heq
  have hc := congrArg (fun v : R => v * ((Nat.cast N : R)-1)⁻¹) heq
  simpa only [Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.mul_one] using hc
#print axioms k1_eq22_formula

-- ZH N=4、S=5 的确切回归，式（22）在 k=1 给 2/3，式（28）给 1，二者不等价。
theorem k1_eq22_ne_eq28 :
    (spinLength 4 : Rat) * (u22 4 1 (5 : Rat)/2) = 2/3 ∧
    ((5 : Rat)-spinLength 4)/(4-1) = 1 ∧ 0 ≤ u22 4 1 (5 : Rat) ∧ u22 4 1 (5 : Rat) ≤ 1 := by
  decide +kernel
#print axioms k1_eq22_ne_eq28

/-- Transverse polarization eigenstates of one qubit, with J=σ/2. -/
def xPolarized (positive : Bool) : Block Rat :=
  ⟨1, if positive then 1 else -1, 0, 1/2, 0, 1/4⟩

-- ZH 两个单比特纯态的横轴本征样例合法，其 S=1/2，Z²=1/4，纵向方差 1/4。
theorem polarized_conditions (positive : Bool) : BlockConditions 1 (xPolarized positive) := by
  cases positive <;> constructor <;> decide +kernel
#print axioms polarized_conditions

-- ZH 同向四比特 +x 纯直积确实给上面回归的 S=5，纵向方差为 1。
theorem polarized_four : transverse (List.replicate 4 (xPolarized true))=5 ∧
    totalV (List.replicate 4 (xPolarized true))=1 := by decide +kernel
#print axioms polarized_four

-- ZH 两个同向 ±x 二粒子纯直积等混后，三个均值都为零，S=3/2>X=1，而 E(Jz²)=1/2。
theorem weakened_support_counterexample : ∃ m : Outcome Rat,
    Produced (fun _ => True) 2 1 m ∧ m.x=0 ∧ m.y=0 ∧ m.z=0 ∧
    m.z2=1/2 ∧ xBound 2 1 < m.s := by
  let left := List.replicate 2 (xPolarized true)
  let right := List.replicate 2 (xPolarized false)
  refine ⟨weightedOutcome (1/2) (1/2) (productOutcome left) (productOutcome right), ?_, by decide +kernel⟩
  apply Produced.mix (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Produced.tensor (hN := by decide +kernel)
    · intro b hb
      have he := (List.mem_replicate.mp hb).2
      rw [he]
      exact polarized_conditions true
    · simp
  · apply Produced.tensor (hN := by decide +kernel)
    · intro b hb
      have he := (List.mem_replicate.mp hb).2
      rw [he]
      exact polarized_conditions false
    · simp
#print axioms weakened_support_counterexample

-- ZH Robertson 不等式及横向正交方差上界联合给通用的二次不等式，要求 j>0。
theorem robertson_quadratic {j t V Vy : R} (hj : 0 < j) (hv : 0 ≤ V)
    (hR : j^2*t/4 ≤ V*Vy) (hY : Vy ≤ j*(j+1)-j^2*t-V) :
    t/4 ≤ (V/j)*((j+1)-j*t-V/j) := by
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hY hv
  have hcancel := Field.div_mul_cancel (x := V) (show j ≠ 0 by grind)
  have hj2 := OrderedRing.mul_pos hj hj
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hj2).mp
  have hnorm : (V / j * (j + 1 - j * t - V / j)) * (j*j) = V*(j*(j+1)-j^2*t-V) := by grind
  rw [hnorm]
  grind
#print axioms robertson_quadratic

-- ZH 保留原分母：若 0<j≤K、0≤t≤1，则归一方差 v 至少为 t/[4(K+1−Kt)]。
theorem robertson_rational {K j t v : R} (hj : 0 < j) (hcap : j ≤ K) (ht : t ≤ 1)
    (hv : 0 ≤ v) (hR : t/4 ≤ v*((j+1)-j*t-v)) : t/(4*(K+1-K*t)) ≤ v := by
  have gap := OrderedRing.mul_nonneg (show 0 ≤ K-j by grind) (show 0 ≤ 1-t by grind)
  have hvar := OrderedRing.sq_nonneg (a := v)
  have hd := OrderedRing.mul_nonneg (show 0 ≤ K by grind) (show 0 ≤ 1-t by grind)
  have hm := OrderedRing.mul_le_mul_of_nonneg_left (show j+1-j*t-v ≤ K+1-K*t by grind) hv
  have hpos : 0 < 4*(K+1-K*t) := by grind
  rw [Field.div_eq_mul_inv]
  have he := Field.IsOrdered.le_mul_inv_iff_mul_le t v (Field.IsOrdered.inv_pos_iff.mpr hpos)
  rw [Field.inv_inv] at he
  exact he.mp (by grind)
#print axioms robertson_rational

def tangentA (K u : R) : R := (K+1)/(4*(K+1-K*u)^2)
def tangentB (K u : R) : R := -K*u^2/(4*(K+1-K*u)^2)
def tangent (K u t : R) : R := tangentA K u*t+tangentB K u

-- ZH 在任意接触点 u₀∈[0,1]，解析有理下界的切线仍是全域下界，差额由 (t−u₀)² 证明。
theorem tangent_under {K u t : R} (hK : 0 ≤ K) (hu : u ≤ 1) (ht : t ≤ 1) :
    tangent K u t ≤ t/(4*(K+1-K*t)) := by
  let D := K+1-K*u
  let E := K+1-K*t
  have dpos : 0 < D := by
    have g := OrderedRing.mul_nonneg hK (show 0 ≤ 1-u by grind)
    dsimp [D]
    grind
  have epos : 0 < E := by
    have g := OrderedRing.mul_nonneg hK (show 0 ≤ 1-t by grind)
    dsimp [E]
    grind
  have d2pos : 0 < D^2 := by have h := OrderedRing.mul_pos dpos dpos; grind
  have d4pos : 0 < 4*D^2 := by grind
  have e4pos : 0 < 4*E := by grind
  have hh := OrderedRing.mul_nonneg (show 0 ≤ K*(K+1) by
    exact OrderedRing.mul_nonneg hK (by grind)) (OrderedRing.sq_nonneg (a := t-u))
  have ident : t*D^2 - E*((K+1)*t-K*u^2) = K*(K+1)*(t-u)^2 := by
    dsimp [D, E]
    grind
  have hn : t/(4*E)*(4*E)=t := Field.div_mul_cancel (by grind)
  have hA : ((K+1)/(4*D^2))*(4*D^2)=K+1 := Field.div_mul_cancel (by grind)
  have hB : (-K*u^2/(4*D^2))*(4*D^2) = -K*u^2 := Field.div_mul_cancel (by grind)
  change ((K+1)/(4*D^2))*t+(-K*u^2/(4*D^2)) ≤ t/(4*E)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right d4pos).mp
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right e4pos).mp
  calc
    _ = 4 * E * ((K+1)*t-K*u^2) := by grind
    _ ≤ 4 * (t*D^2) := by grind
    _ = _ := by grind
#print axioms tangent_under

-- ZH 保守切线的斜率非负，且它对任意凸混合精确仿射。
theorem tangent_shape {K u : R} (hK : 0 ≤ K) (hu : u ≤ 1) :
    0 ≤ tangentA K u ∧ UnitConvex (tangent K u) ∧ UnitMonotone (tangent K u) := by
  have hD : 0 < K+1-K*u := by
    have h := OrderedRing.mul_nonneg hK (show 0 ≤ 1-u by grind)
    grind
  have hd := OrderedRing.mul_pos hD hD
  have hD4 : 0 < 4*(K+1-K*u)^2 := by grind
  have hp := Field.IsOrdered.inv_pos_iff.mpr hD4
  have ha : 0 ≤ tangentA K u := by
    unfold tangentA
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (by grind) (by grind)
  refine ⟨ha, ?_, ?_⟩
  · intro a b x y _ _ hn _ _ _ _
    have hb : b=1-a := by grind
    subst b
    unfold tangent
    grind
  · intro x y _ hxy _
    have g := OrderedRing.mul_le_mul_of_nonneg_left hxy ha
    unfold tangent
    grind
#print axioms tangent_shape

/-- Dimensional Robertson bound and Casimir/mean subtraction for the
orthogonal variance, after choosing x along the transverse mean. -/
def RobertsonData (b : Block R) : Prop :=
  ∃ Vy : R, b.j^2*b.t/4 ≤ b.v*Vy ∧ Vy ≤ b.j*(b.j+1)-b.j^2*b.t-b.v

-- ZH 对任意 1≤k<N 与接触点 u₀≤1，满足 Robertson 与 Casimir 输入的任意分块有限混合皆满足两套仿射保守界。
theorem robertson_mixed {N k : Nat} {m : Outcome R} (hk : 0 < k) (hkn : k < N)
    (u : R) (hu : u ≤ 1) (h : Produced RobertsonData N k m) :
    (spinLength N : R)*tangent (spinLength k) u (u22 N k m.s) ≤ m.v ∧
    (spinLength N : R)*tangent (spinLength k) u (u23 N k m.s) ≤ m.v := by
  have spinPos : ∀ n : Nat, 0 < n → 0 < (spinLength n : R) := by
    intro n hn
    have g := spinLength_lt (R := R) hn
    have hz : (spinLength 0 : R) = 0 := by unfold spinLength; grind
    grind
  have hK : 0 ≤ (spinLength k : R) := by have g := spinPos k hk; grind
  let G : R → R := tangent (spinLength k) u
  have shape := tangent_shape hK hu
  have hlocal : ∀ b : Block R, BlockConditions k b → RobertsonData b → b.j*G b.t ≤ b.v := by
    intro b hb hr
    obtain ⟨Vy, hR, hY⟩ := hr
    have hj : 0 < b.j := spinPos b.n hb.pos
    have hcap : b.j ≤ (spinLength k : R) := spinLength_le hb.cap
    have hq := robertson_quadratic hj hb.variance hR hY
    have hv : 0 ≤ b.v/b.j := by
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg hb.variance (by have hi := Field.IsOrdered.inv_pos_iff.mpr hj; grind)
    have hr := robertson_rational hj hcap hb.bloch hv hq
    have ht := tangent_under hK hu hb.bloch
    have hl : G b.t ≤ b.v/b.j := by dsimp [G]; grind
    have hm := OrderedRing.mul_le_mul_of_nonneg_right hl (show 0 ≤ b.j by grind)
    rw [Field.div_mul_cancel (show b.j ≠ 0 by grind)] at hm
    grind
  obtain ⟨T, _, _, t22, t23, hV⟩ := mixed_bridges hk hkn shape.2.1 hlocal h
  have hJ : 0 ≤ (spinLength N : R) := by have g := spinPos N (Nat.lt_trans hk hkn); grind
  have a22 := OrderedRing.mul_le_mul_of_nonneg_left t22 shape.1
  have a23 := OrderedRing.mul_le_mul_of_nonneg_left t23 shape.1
  have m22 : G (u22 N k m.s) ≤ G T := by dsimp [G, tangent]; grind
  have m23 : G (u23 N k m.s) ≤ G T := by dsimp [G, tangent]; grind
  have v22 := OrderedRing.mul_le_mul_of_nonneg_left m22 hJ
  have v23 := OrderedRing.mul_le_mul_of_nonneg_left m23 hJ
  exact ⟨by grind, by grind⟩
#print axioms robertson_mixed

/-- Moments of a qubit, with z in units of physical spin. -/
def QubitData (b : Block R) : Prop := b.z2=1/4 ∧ b.t+4*b.z^2 ≤ 1

-- ZH 按印刷归一化，k=1 时，式（22）和式（23）均由单比特 Bloch 方差界推出。
theorem qubit_mixed {N : Nat} {m : Outcome R} (hN : 1 < N)
    (h : Produced QubitData N 1 m) :
    (0 ≤ u22 N 1 m.s → u22 N 1 m.s ≤ 1 ∧ ((spinLength N : R) * (u22 N 1 m.s/2)) ≤ m.v) ∧
    (0 ≤ u23 N 1 m.s → u23 N 1 m.s ≤ 1 ∧ ((spinLength N : R) * (u23 N 1 m.s/2)) ≤ m.v) := by
  let G : R → R := fun t => t/2
  have hc : UnitConvex G := by intro a b x y _ _ _ _ _ _ _; dsimp [G]; grind
  have hm : UnitMonotone G := by intro x y _ hxy _; dsimp [G]; grind
  have hl : ∀ b : Block R, BlockConditions 1 b → QubitData b → b.j*G b.t ≤ b.v := by
    intro b hb hq
    obtain ⟨hz2, ht⟩ := hq
    have hn : b.n=1 := by have p := hb.pos; have c := hb.cap; omega
    have hj : b.j = (1 : R)/2 := by
      unfold Block.j spinLength
      rw [hn]
      have h1 := Semiring.natCast_one (α := R)
      grind
    unfold Block.v
    rw [hj, hz2]
    dsimp [G]
    grind
  exact mixed_bound (by decide) hN hc hm hl h
#print axioms qubit_mixed

end Quensen.Extreme
