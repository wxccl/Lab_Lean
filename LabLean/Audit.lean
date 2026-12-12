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
#print axioms Certificates.check_sound
#print axioms Certificates.checked_domain
#print axioms Certificates.outward_sound
#print axioms Certificates.threshold_from_outward
#print axioms Certificates.compose_integer_bounds
#print axioms Certificates.relative_outward_sound
#print axioms Certificates.relative_outward_encloses
#print axioms Certificates.check_relative_sound
#print axioms Certificates.check_relative_domain_sound
#print axioms Certificates.geometric_tail_cap_sound
#print axioms Science.pair_keeps_number_magnetization
#print axioms Science.matched_same_phase_peak
#print axioms Drive.phaseNormalized
#print axioms Drive.phaseExample
#print axioms Drive.phaseWrongSign
#print axioms Drive.rabiExposureExample
#print axioms Parity.range
#print axioms Parity.flip_bound
