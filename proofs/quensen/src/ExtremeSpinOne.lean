import ExtremeAnalytic

namespace Quensen.Extreme
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

/-- Square roots are needed only for nonnegative arguments. This interface
applies to the real field with its nonnegative square root. -/
structure Roots (R : Type) [Field R] [LE R] where
  root : R → R
  nonneg : ∀ x, 0 ≤ x → 0 ≤ root x
  square : ∀ x, 0 ≤ x → (root x)^2=x

def spinOneG (s : Roots R) (t : R) : R := (1-s.root (1-t))/2

-- ZH 对两个非负数，平方保留严格次序；因此可从平方比较退回原非负数比较。
theorem nonnegative_of_square_le {x y : R} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hp := OrderedRing.mul_pos (show 0 < x-y by grind) (show 0 < x+y by grind)
    grind
#print axioms nonnegative_of_square_le

-- ZH 对 t∈[0,1]，G₁(t) 在 [0,1/2]，且 4G₁(t)(1−G₁(t))=t。
theorem spinOne_relation (s : Roots R) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ spinOneG s t ∧ spinOneG s t ≤ 1/2 ∧ 4*spinOneG s t*(1-spinOneG s t)=t := by
  have h0 := s.nonneg (1-t) (by grind)
  have hsq := s.square (1-t) (by grind)
  have h1 := nonnegative_of_square_le h0 (show (0 : R) ≤ 1 by grind) (by grind : (s.root (1-t))^2 ≤ 1^2)
  unfold spinOneG
  grind
#print axioms spinOne_relation

-- ZH 若 0≤v≤1、t≤4v(1−v) 且 0≤t≤1，则 v≥G₁(t)。
theorem spinOne_root_lower (s : Roots R) {t v : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : t ≤ 4*v*(1-v)) : spinOneG s t ≤ v := by
  by_cases hhalf : 1/2 ≤ v
  · have k := (spinOne_relation s ht0 ht1).2.1
    grind
  · have h0 := s.nonneg (1-t) (by grind)
    have hsq := s.square (1-t) (by grind)
    have hs := nonnegative_of_square_le (show 0 ≤ 1-2*v by grind) h0
      (by grind : (1-2*v)^2 ≤ (s.root (1-t))^2)
    unfold spinOneG
    grind
#print axioms spinOne_root_lower

-- ZH 对 A+B+C=1 的非负权重，亮暗基中的 v=B+C−4BC 在单位区间，且 4v(1−v)≥4AB。
theorem spinOne_polynomial {A B C : R} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hn : A+B+C=1) :
    let v := B+C-4*B*C
    0 ≤ v ∧ v ≤ 1 ∧ 4*A*B ≤ 4*v*(1-v) := by
  dsimp
  have hs := OrderedRing.sq_nonneg (a := B-C)
  have pb := OrderedRing.mul_nonneg hb hc
  have hb2 := OrderedRing.mul_le_mul_of_nonneg_left (show B+C ≤ 1 by grind) (show 0 ≤ B+C by grind)
  have sB := OrderedRing.sq_nonneg (a := 1-4*B)
  have sC := OrderedRing.sq_nonneg (a := 1-2*B)
  have pA := OrderedRing.mul_nonneg ha sB
  have pB := OrderedRing.mul_nonneg (show 0 ≤ 4*B by grind) sC
  have pC := OrderedRing.mul_nonneg hc (show 0 ≤ A*(1-4*B)^2+4*B*(1-2*B)^2 by grind)
  have identity : (B+C-4*B*C)*(1-(B+C-4*B*C))-A*B =
      C*(A*(1-4*B)^2+4*B*(1-2*B)^2) := by
    rw [show A=1-B-C by grind]
    grind
  grind
#print axioms spinOne_polynomial

-- ZH 若横向均值平方 t≤4AB 且纵向方差 V≥B+C−4BC，则 V≥G₁(t)。
theorem spinOne_ab_lower (s : Roots R) {A B C t V : R}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hn : A+B+C=1)
    (ht0 : 0 ≤ t) (ht : t ≤ 4*A*B) (hv : B+C-4*B*C ≤ V) : spinOneG s t ≤ V := by
  have p := spinOne_polynomial ha hb hc hn
  dsimp at p
  have sq := OrderedRing.sq_nonneg (a := 1-2*(B+C-4*B*C))
  have ht1 : t ≤ 1 := by grind
  have g := spinOne_root_lower s ht0 ht1 (by grind : t ≤ 4*(B+C-4*B*C)*(1-(B+C-4*B*C)))
  grind
#print axioms spinOne_ab_lower

-- ZH G₁ 在整个闭区间 [0,1] 单调且凸，端点无需导数。
theorem spinOne_shape (s : Roots R) : UnitMonotone (spinOneG s) ∧ UnitConvex (spinOneG s) := by
  constructor
  · intro x y hx hxy hy
    have xr := s.nonneg (1-x) (by grind)
    have yr := s.nonneg (1-y) (by grind)
    have xs := s.square (1-x) (by grind)
    have ys := s.square (1-y) (by grind)
    have h := nonnegative_of_square_le yr xr (by grind : (s.root (1-y))^2 ≤ (s.root (1-x))^2)
    unfold spinOneG
    grind
  · intro a b x y ha hb hn hx0 hx1 hy0 hy1
    have hax := OrderedRing.mul_le_mul_of_nonneg_left hx1 ha
    have hby := OrderedRing.mul_le_mul_of_nonneg_left hy1 hb
    let r := s.root (1-x)
    let q := s.root (1-y)
    let p := s.root (1-(a*x+b*y))
    have h0 : 0 ≤ r := s.nonneg _ (by grind)
    have h1 : 0 ≤ q := s.nonneg _ (by grind)
    have h2 : 0 ≤ p := s.nonneg _ (by grind)
    have e0 : r^2 = 1-x := s.square _ (by grind)
    have e1 : q^2 = 1-y := s.square _ (by grind)
    have e2 : p^2 = 1-(a*x+b*y) := s.square _ (by grind)
    have e3 : (a*r+b*q)^2 = a*r^2+b*q^2-a*b*(r-q)^2 := by
      rw [show b=1-a by grind]
      grind
    have gap := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) (OrderedRing.sq_nonneg (a := r-q))
    have lo := OrderedRing.mul_nonneg ha h0
    have hi := OrderedRing.mul_nonneg hb h1
    have esq : (a*r+b*q)^2 ≤ p^2 := by rw [e3, e0, e1, e2]; grind [Semiring.mul_assoc]
    have h := nonnegative_of_square_le (show 0 ≤ a*r+b*q by grind) h2 esq
    change (1-p)/2 ≤ a*((1-r)/2)+b*((1-q)/2)
    have heq : a*((1-r)/2)+b*((1-q)/2) = (1-(a*r+b*q))/2 := by rw [show b=1-a by grind]; grind
    grind
#print axioms spinOne_shape

-- ZH 在单位区间，单比特线性函数 t/2 不低于自旋一函数 G₁(t)。
theorem qubit_above_spinOne (s : Roots R) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : spinOneG s t ≤ t/2 := by
  have p := OrderedRing.mul_nonneg ht0 (show 0 ≤ 1-t by grind)
  exact spinOne_root_lower s ht0 ht1 (by grind)
#print axioms qubit_above_spinOne

-- ZH G₁(0)=0 且 G₁(1)=1/2，并给出有理可核对内点 G₁(3/4)=1/4。
theorem spinOne_regression (s : Roots R) : spinOneG s 0=0 ∧ spinOneG s 1=1/2 ∧ spinOneG s (3/4)=1/4 := by
  have h1 := s.nonneg 1 (by grind)
  have h0 := s.nonneg 0 (by grind)
  have hq := s.nonneg (1/4) (by grind)
  have e1 := s.square 1 (by grind)
  have e0 := s.square 0 (by grind)
  have eq := s.square (1/4) (by grind)
  have hr1 : s.root 1=1 := by
    have x := nonnegative_of_square_le h1 (show (0 : R) ≤ 1 by grind) (by grind : (s.root 1)^2 ≤ 1^2)
    have y := nonnegative_of_square_le (show (0 : R) ≤ 1 by grind) h1 (by grind : (1 : R)^2 ≤ (s.root 1)^2)
    grind
  have hr0 : s.root 0=0 := by
    have x := nonnegative_of_square_le h0 (show (0 : R) ≤ 0 by grind) (by grind : (s.root 0)^2 ≤ 0^2)
    grind
  have hrq : s.root (1/4)=1/2 := by
    have hc : ((1 : R)/2)^2=1/4 := by grind
    have x := nonnegative_of_square_le hq (show (0 : R) ≤ 1/2 by grind) (by rw [eq, hc]; grind)
    have y := nonnegative_of_square_le (show (0 : R) ≤ 1/2 by grind) hq (by rw [eq, hc]; grind)
    grind
  unfold spinOneG
  rw [show (1 : R)-0=1 by grind, show (1 : R)-1=0 by grind, show (1 : R)-3/4=1/4 by grind, hr1, hr0, hrq]
  grind
#print axioms spinOne_regression

end Quensen.Extreme
