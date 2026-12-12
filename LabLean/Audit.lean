import LabLean

open LabLean

/- Keep the requested proposition independent from the checked declarations.
   Assigning the wrong numeral, domain, or quantifier will fail elaboration. -/
example : ∀ w lo hi : Int, Angle.check w lo hi = true →
    0 ≤ w ∧ 0 < lo ∧ lo ≤ hi ∧
    ∀ p : Int, lo ≤ p → p ≤ hi →
      0 ≤ w ∧ 0 < p ∧ 59 * p ≤ 200 * w ∧ 200 * w ≤ 61 * p :=
  Angle.check_sound

example : ¬ (0 ≤ (31 : Int) ∧ 0 < (99 : Int) ∧ (99 : Int) ≤ 101 ∧
    ∀ p : Int, 99 ≤ p → p ≤ 101 →
      0 ≤ (31 : Int) ∧ 0 < p ∧ 59 * p ≤ 200 * 31 ∧ 200 * 31 ≤ 61 * p) :=
  Angle.counterexample

#print axioms Angle.check_sound
#print axioms Angle.check_iff
#print axioms Angle.counterexample
#print axioms Rounding.time_round_nearest
#print axioms Suite.flatten_preserves
#print axioms Suite.schedule_sound
#print axioms Calibration.valid_at
