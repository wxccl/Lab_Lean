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

end LabLean.Angle
