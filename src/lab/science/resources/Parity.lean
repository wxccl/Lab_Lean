import Std

namespace LabLean.Parity

/-- Conditional parity for a nonempty group, stored as num / den.
The number of possible signal-parity misclassifications is bounded by flips. -/
def CountClaim (even odd num den flips : Int) : Prop :=
  0 ≤ even ∧ 0 ≤ odd ∧ 0 < den ∧ den = even + odd ∧
    num = even - odd ∧ 0 ≤ flips ∧ flips ≤ den

instance (even odd num den flips : Int) : Decidable (CountClaim even odd num den flips) := by
  unfold CountClaim
  infer_instance

theorem range (even odd num den flips : Int)
    (claim : CountClaim even odd num den flips) : -den ≤ num ∧ num ≤ den := by
  rcases claim with ⟨he,ho,_,hd,hn,_,_⟩
  omega

/-- Under same-population signal-only flips, the difference of parity
numerators is bounded by 2 * flips. Both means use denominator den. -/
theorem flip_bound (even odd num den flips correctedEven correctedOdd : Int)
    (claim : CountClaim even odd num den flips)
    (sameGroup : correctedEven + correctedOdd = den)
    (left : even - correctedEven ≤ flips)
    (right : correctedEven - even ≤ flips) :
    -(2 * flips) ≤ num - (correctedEven - correctedOdd) ∧
      num - (correctedEven - correctedOdd) ≤ 2 * flips := by
  rcases claim with ⟨_,_,_,hd,hn,_,_⟩
  omega

example : CountClaim 2 3 (-1) 5 1 := by decide
example : ¬ CountClaim 0 0 0 0 0 := by decide

end LabLean.Parity
