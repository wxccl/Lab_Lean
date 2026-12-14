import ExtremeSpinOne

namespace Quensen.Extreme
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

/-- Real and imaginary parts of two-qubit amplitudes in the orthonormal
basis (m=0 triplet, bright triplet, dark triplet, singlet). -/
structure BrightDark (R : Type) where
  ar : R
  ai : R
  br : R
  bi : R
  dr : R
  di : R
  sr : R
  si : R

def BrightDark.p (q : BrightDark R) : R := q.ar^2+q.ai^2
def BrightDark.d (q : BrightDark R) : R := q.br^2+q.bi^2+q.dr^2+q.di^2
def BrightDark.singlet (q : BrightDark R) : R := q.sr^2+q.si^2
def BrightDark.norm (q : BrightDark R) : R := q.p+q.d+q.singlet
def BrightDark.x (q : BrightDark R) : R := q.ar*q.br+q.ai*q.bi
def BrightDark.y (q : BrightDark R) : R := q.ar*q.di-q.ai*q.dr
def BrightDark.u (q : BrightDark R) : R := q.ar*q.bi-q.ai*q.br
def BrightDark.w (q : BrightDark R) : R := q.ar*q.dr+q.ai*q.di
def BrightDark.z (q : BrightDark R) : R := q.br*q.dr+q.bi*q.di

/-- In this basis X couples the first and second coordinates, Y the first
and third with a phase, and Z the second and third. All annihilate the singlet. -/
def BrightDark.block (q : BrightDark R) : Block R :=
  ⟨2, 2*q.x, -2*q.y, 2*q.p+q.d, 2*q.z, q.d⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
-- ZH 亮暗基使两比特总自旋的横向矩与纵向矩由三重态坐标给出，单态只进入归一化。
theorem brightDark_geometry (q : BrightDark R) :
    q.x^2+q.y^2+q.u^2+q.w^2 = q.p*q.d ∧
    q.x*q.w+q.u*q.y = q.p*q.z ∧
    (q.x^2+q.y^2)*(q.u^2+q.w^2)-(q.p*q.z)^2=(q.x*q.u-q.y*q.w)^2 := by
  have hx : q.x^2+q.y^2+q.u^2+q.w^2 = q.p*q.d := by
    unfold BrightDark.x BrightDark.y BrightDark.u BrightDark.w BrightDark.p BrightDark.d
    grind
  have hz : q.x*q.w+q.u*q.y = q.p*q.z := by
    unfold BrightDark.x BrightDark.y BrightDark.u BrightDark.w BrightDark.p BrightDark.z
    grind
  refine ⟨hx, hz, ?_⟩
  rw [← hz]
  grind
#print axioms brightDark_geometry

-- ZH 明确包含任意单态幅度。两比特纯态在亮暗基的全空间上满足 G₁ 方差界与 Bloch 域条件。
theorem brightDark_bound (s : Roots R) (q : BrightDark R) (hn : q.norm=1) :
    q.block.t ≤ 1 ∧ spinOneG s q.block.t ≤ q.block.v := by
  have pxr := OrderedRing.sq_nonneg (a := q.ar)
  have pxi := OrderedRing.sq_nonneg (a := q.ai)
  have psr := OrderedRing.sq_nonneg (a := q.sr)
  have psi := OrderedRing.sq_nonneg (a := q.si)
  have pbr := OrderedRing.sq_nonneg (a := q.br)
  have pbi := OrderedRing.sq_nonneg (a := q.bi)
  have pdr := OrderedRing.sq_nonneg (a := q.dr)
  have pdi := OrderedRing.sq_nonneg (a := q.di)
  have pwx := OrderedRing.sq_nonneg (a := q.x)
  have pwy := OrderedRing.sq_nonneg (a := q.y)
  have pwu := OrderedRing.sq_nonneg (a := q.u)
  have pww := OrderedRing.sq_nonneg (a := q.w)
  have hP : 0 ≤ q.p := by unfold BrightDark.p; grind
  have hS : 0 ≤ q.singlet := by unfold BrightDark.singlet; grind
  have hD : 0 ≤ q.d := by unfold BrightDark.d; grind
  have hnorm : q.p+q.d+q.singlet=1 := hn
  have ht0 : 0 ≤ q.block.t := by unfold BrightDark.block Block.t; dsimp; grind
  have ht : q.block.t=4*(q.x^2+q.y^2) := by unfold BrightDark.block Block.t; dsimp; grind
  have hv : q.block.v=q.d-4*q.z^2 := by unfold BrightDark.block Block.v; dsimp; grind
  by_cases zero : q.p=0
  · have hz : q.ar^2+q.ai^2=0 := zero
    have hb : q.ar=0 ∧ q.ai=0 := by
      have hs₁ : q.ar^2=0 := by grind
      have hs₂ : q.ai^2=0 := by grind
      have e₁ : q.ar*q.ar=0 := by grind
      have e₂ : q.ai*q.ai=0 := by grind
      exact ⟨by grind, by grind⟩
    have hx : q.x=0 := by unfold BrightDark.x; rw [hb.1, hb.2]; grind
    have hy : q.y=0 := by unfold BrightDark.y; rw [hb.1, hb.2]; grind
    have htd : q.block.t=0 := by rw [ht, hx, hy]; grind
    have hcs : (q.d)^2-4*q.z^2 =
        (q.br^2+q.bi^2-q.dr^2-q.di^2)^2+4*(q.br*q.di-q.bi*q.dr)^2 := by
      unfold BrightDark.d BrightDark.z
      grind
    have hs₁ := OrderedRing.sq_nonneg (a := q.br^2+q.bi^2-q.dr^2-q.di^2)
    have hs₂ := OrderedRing.sq_nonneg (a := q.br*q.di-q.bi*q.dr)
    have hp := OrderedRing.mul_le_mul_of_nonneg_right (show q.d ≤ 1 by grind) hD
    have hzero := (spinOne_regression s).1
    rw [htd, hzero, hv]
    grind
  · have hpos : 0 < q.p := by grind
    have hInv := Field.IsOrdered.inv_pos_iff.mpr hpos
    let B := (q.x^2+q.y^2)/q.p
    let C := (q.u^2+q.w^2)/q.p
    let A := 1-B-C
    have hB : 0 ≤ B := by
      unfold B
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg (by grind) (by grind)
    have hC : 0 ≤ C := by
      unfold C
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg (by grind) (by grind)
    have lB : B*q.p=q.x^2+q.y^2 := Field.div_mul_cancel zero
    have lC : C*q.p=q.u^2+q.w^2 := Field.div_mul_cancel zero
    have geom := brightDark_geometry q
    have sum : B+C=q.d := by
      have he : (B+C)*q.p = q.d*q.p := by grind
      have he' := congrArg (fun a : R => a*q.p⁻¹) he
      simpa only [Semiring.mul_assoc, Field.mul_inv_cancel zero, Semiring.mul_one] using he'
    have hA : q.p ≤ A := by dsimp [A]; grind
    have hAB := OrderedRing.mul_le_mul_of_nonneg_right hA hB
    have tAB : q.block.t ≤ 4*A*B := by rw [ht, ← lB]; grind
    have hV : B+C-4*B*C ≤ q.block.v := by
      have hPos := OrderedRing.mul_pos hpos hpos
      have hs := OrderedRing.sq_nonneg (a := q.x*q.u-q.y*q.w)
      rw [← geom.2.2] at hs
      have hab : q.z^2 ≤ B*C := by
        apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hPos).mp
        calc
          _ = (q.p*q.z)^2 := by grind
          _ ≤ (q.x^2+q.y^2)*(q.u^2+q.w^2) := by grind
          _ = _ := by rw [← lB, ← lC]; grind
      rw [hv, sum]
      grind
    have anorm : A+B+C=1 := by dsimp [A]; grind
    have poly := spinOne_polynomial (show 0 ≤ A by grind) hB hC anorm
    dsimp at poly
    have hsq := OrderedRing.sq_nonneg (a := 1-2*(B+C-4*B*C))
    exact ⟨by grind, spinOne_ab_lower s (by grind) hB hC anorm ht0 tAB hV⟩
#print axioms brightDark_bound

-- ZH 任意单位范数亮暗基向量，含单态，给出合法的两比特矩块，Casimir 为 2 倍三重态权重。
theorem brightDark_conditions (s : Roots R) (q : BrightDark R) (hn : q.norm=1) :
    BlockConditions 2 q.block := by
  have hb := brightDark_bound s q hn
  have ht0 : 0 ≤ q.block.t := by
    have hx := OrderedRing.sq_nonneg (a := q.block.x)
    have hy := OrderedRing.sq_nonneg (a := q.block.y)
    unfold Block.t
    grind
  have hg := (spinOne_relation s ht0 hb.1).1
  refine ⟨by change 0 < 2; decide, by change 2 ≤ 2; decide, hb.1, ?_, ?_, by grind⟩
  · have hS : 0 ≤ q.singlet := by
      have hr := OrderedRing.sq_nonneg (a := q.sr)
      have hi := OrderedRing.sq_nonneg (a := q.si)
      unfold BrightDark.singlet
      grind
    have hnorm : q.p+q.d+q.singlet=1 := hn
    change 2*q.p+q.d+q.d ≤ (spinLength 2 : R)*(spinLength 2+1)
    have h2 := Semiring.natCast_eq_ofNat (α := R) 2
    unfold spinLength
    grind
  · have h₁ := OrderedRing.sq_nonneg (a := q.br)
    have h₂ := OrderedRing.sq_nonneg (a := q.bi)
    have h₃ := OrderedRing.sq_nonneg (a := q.dr)
    have h₄ := OrderedRing.sq_nonneg (a := q.di)
    change (NatCast.natCast (2 % 2 : Nat) : R)/4 ≤ q.d
    rw [show 2 % 2 = 0 by decide]
    have hz := Semiring.natCast_zero (α := R)
    unfold BrightDark.d
    grind
#print axioms brightDark_conditions

-- ZH 对每个 t∈[0,1]，没有暗态和单态的同相叠加同时达到 t 及 G₁(t)；因此单一自旋一扇区和两比特全空间在纯态上的优化值相同。
theorem brightDark_sharp (s : Roots R) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ q : BrightDark R, q.norm=1 ∧ q.singlet=0 ∧ q.block.t=t ∧ q.block.v=spinOneG s t ∧
      0 ≤ q.block.x ∧ q.block.y=0 := by
  let g := spinOneG s t
  obtain ⟨g0, g1, ge⟩ := spinOne_relation s ht0 ht1
  have hg0 : 0 ≤ g := g0
  have hg1 : g ≤ 1/2 := g1
  have hge : 4*g*(1-g)=t := ge
  let a := s.root (1-g)
  let b := s.root g
  have ha : a^2=1-g := s.square _ (by grind)
  have hb : b^2=g := s.square _ hg0
  let q : BrightDark R := ⟨a,0,b,0,0,0,0,0⟩
  refine ⟨q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a^2+0^2+(b^2+0^2+0^2+0^2)+(0^2+0^2)=1
    grind
  · change (0 : R)^2+0^2=0
    grind
  · change (2*(a*b+0*0))^2+(-2*(a*0-0*0))^2=t
    have he : (2*(a*b+0*0))^2+(-2*(a*0-0*0))^2=4*a^2*b^2 := by grind
    rw [he, ha, hb]
    grind
  · change b^2+0^2+0^2+0^2-(2*(b*0+0*0))^2=g
    grind
  · have ha0 : 0 ≤ a := s.nonneg _ (by grind)
    have hb0 : 0 ≤ b := s.nonneg _ hg0
    have hab := OrderedRing.mul_nonneg ha0 hb0
    change 0 ≤ 2*(a*b+0*0)
    grind
  · change -2*(a*0-0*0)=0
    grind
#print axioms brightDark_sharp

def SpinTwoData (b : Block R) : Prop :=
  (b.n=1 ∧ QubitData b) ∨ ∃ q : BrightDark R, q.norm=1 ∧ b=q.block

-- ZH k=2、N≥3，在这里明示的单比特及双比特亮暗基矩模型下，任意分块和有限混合均满足两条 G₁ 原式。
theorem spinTwo_mixed (s : Roots R) {N : Nat} (hN : 2 < N) {m : Outcome R}
    (h : Produced SpinTwoData N 2 m) :
    (0 ≤ u22 N 2 m.s → u22 N 2 m.s ≤ 1 ∧ (spinLength N : R)*spinOneG s (u22 N 2 m.s) ≤ m.v) ∧
    (0 ≤ u23 N 2 m.s → u23 N 2 m.s ≤ 1 ∧ (spinLength N : R)*spinOneG s (u23 N 2 m.s) ≤ m.v) := by
  have shape := spinOne_shape s
  apply mixed_bound (by decide) hN shape.2 shape.1 _ h
  intro b hb ht
  rcases ht with ⟨h1, hz, ht⟩ | ⟨q, hq, rfl⟩
  · have hj : b.j=(1 : R)/2 := by
      unfold Block.j spinLength
      rw [h1]
      have h := Semiring.natCast_one (α := R)
      grind
    have ht0 : 0 ≤ b.t := by
      have hx := OrderedRing.sq_nonneg (a := b.x)
      have hy := OrderedRing.sq_nonneg (a := b.y)
      unfold Block.t
      grind
    have hq := qubit_above_spinOne s ht0 hb.bloch
    rw [hj]
    unfold Block.v
    rw [hz]
    grind
  · have hv := (brightDark_bound s q hq).2
    have hj : q.block.j=(1 : R) := by
      change (spinLength 2 : R)=1
      unfold spinLength
      have h := Semiring.natCast_eq_ofNat (α := R) 2
      grind
    rw [hj]
    simpa only [Semiring.one_mul] using hv
#print axioms spinTwo_mixed

end Quensen.Extreme
