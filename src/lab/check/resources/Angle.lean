import Std

/-! Exact integer tick specification for one calibrated resonant, square,
fixed-axis pulse. The physical model assumes θ/π equals w/p. -/
namespace LabLean.Angle

def inBudget (w p : Int) : Prop :=
  0 ≤ w ∧ 0 < p ∧ 59 * p ≤ 200 * w ∧ 200 * w ≤ 61 * p

instance (w p : Int) : Decidable (inBudget w p) := by
  unfold inBudget
  infer_instance

/-- Quantification over the full inclusive integer calibration window. -/
def Valid (w lo hi : Int) : Prop :=
  0 ≤ w ∧ 0 < lo ∧ lo ≤ hi ∧
    ∀ p : Int, lo ≤ p → p ≤ hi → inBudget w p

/-- The lower inequality is tightest at hi and the upper at lo. -/
def check (w lo hi : Int) : Bool :=
  decide (0 ≤ w ∧ 0 < lo ∧ lo ≤ hi ∧
    59 * hi ≤ 200 * w ∧ 200 * w ≤ 61 * lo)

theorem check_sound (w lo hi : Int) (accepted : check w lo hi = true) :
    Valid w lo hi := by
  unfold check at accepted
  have endpoint := of_decide_eq_true accepted
  rcases endpoint with ⟨hw, hl, lh, hlo, hhi⟩
  refine ⟨hw, hl, lh, ?_⟩
  intro p hp hp'
  unfold inBudget
  omega

theorem check_complete (w lo hi : Int) (valid : Valid w lo hi) :
    check w lo hi = true := by
  rcases valid with ⟨hw, hl, lh, all⟩
  have lower := (all hi lh (Int.le_refl hi)).2.2.1
  have upper := (all lo (Int.le_refl lo) lh).2.2.2
  unfold check
  exact decide_eq_true ⟨hw, hl, lh, lower, upper⟩

theorem check_iff (w lo hi : Int) : check w lo hi = true ↔ Valid w lo hi :=
  ⟨check_sound w lo hi, check_complete w lo hi⟩

theorem reject (w lo hi p : Int) (lp : lo ≤ p) (ph : p ≤ hi)
    (violates : ¬ inBudget w p) : ¬ Valid w lo hi := by
  intro valid
  exact violates (valid.2.2.2 p lp ph)

theorem example_pass : Valid 30 99 101 := check_sound 30 99 101 (by decide)

theorem counterexample : ¬ Valid 31 99 101 :=
  reject 31 99 101 100 (by decide) (by decide) (by decide)

/-- Exact cross-products for the target interval [a/b, c/d].
The caller supplies positive denominators and a well-ordered interval. -/
def inRationalBudget (a b c d w p : Int) : Prop :=
  0 ≤ w ∧ 0 < p ∧ a * p ≤ b * w ∧ d * w ≤ c * p

instance (a b c d w p : Int) : Decidable (inRationalBudget a b c d w p) := by
  unfold inRationalBudget
  infer_instance

def RationalValid (a b c d w lo hi : Int) : Prop :=
  0 ≤ w ∧ 0 < lo ∧ lo ≤ hi ∧
    ∀ p : Int, lo ≤ p → p ≤ hi → inRationalBudget a b c d w p

/-- Check both endpoints, so the rule applies even to signed target bounds. -/
def rationalCheck (a b c d w lo hi : Int) : Bool :=
  decide (0 ≤ w ∧ 0 < lo ∧ lo ≤ hi ∧
    a * lo ≤ b * w ∧ a * hi ≤ b * w ∧ d * w ≤ c * lo ∧ d * w ≤ c * hi)

theorem rational_sound (a b c d w lo hi : Int)
    (accepted : rationalCheck a b c d w lo hi = true) :
    RationalValid a b c d w lo hi := by
  unfold rationalCheck at accepted
  rcases of_decide_eq_true accepted with ⟨hw, hl, lh, all, alh, cl, ch⟩
  refine ⟨hw, hl, lh, ?_⟩
  intro p lp ph
  refine ⟨hw, Int.lt_of_lt_of_le hl lp, ?_, ?_⟩
  · by_cases ha : 0 ≤ a
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left ph ha) alh
    · exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) lp) all
  · by_cases hc : 0 ≤ c
    · exact Int.le_trans cl (Int.mul_le_mul_of_nonneg_left lp hc)
    · exact Int.le_trans ch (Int.mul_le_mul_of_nonpos_left (by omega) ph)

theorem rational_complete (a b c d w lo hi : Int)
    (valid : RationalValid a b c d w lo hi) :
    rationalCheck a b c d w lo hi = true := by
  rcases valid with ⟨hw, hl, lh, all⟩
  have left := all lo (Int.le_refl lo) lh
  have right := all hi lh (Int.le_refl hi)
  unfold rationalCheck
  exact decide_eq_true ⟨hw, hl, lh, left.2.2.1, right.2.2.1, left.2.2.2, right.2.2.2⟩

theorem rational_reject (a b c d w lo hi p : Int) (lp : lo ≤ p) (ph : p ≤ hi)
    (violates : ¬ inRationalBudget a b c d w p) : ¬ RationalValid a b c d w lo hi := by
  intro valid
  exact violates (valid.2.2.2 p lp ph)

end LabLean.Angle
