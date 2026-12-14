import LabLean
import Lean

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

example : ∀ a b c d w lo hi : Int, Angle.rationalCheck a b c d w lo hi = true →
    0 ≤ w ∧ 0 < lo ∧ lo ≤ hi ∧
    ∀ p : Int, lo ≤ p → p ≤ hi →
      0 ≤ w ∧ 0 < p ∧ a * p ≤ b * w ∧ d * w ≤ c * p :=
  Angle.rational_sound

example : ¬ (0 ≤ (51 : Int) ∧ 0 < (100 : Int) ∧ (100 : Int) ≤ 100 ∧
    ∀ p : Int, 100 ≤ p → p ≤ 100 →
      0 ≤ (51 : Int) ∧ 0 < p ∧ 1 * p ≤ 2 * 51 ∧ 2 * 51 ≤ 1 * p) :=
  Angle.rational_reject 1 2 1 2 51 100 100 100 (by decide) (by decide) (by decide)

-- Resolve every name at elaboration time and reject unapproved transitive
-- dependencies, including sorryAx, even when the theorem itself elaborates.
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``Angle.check_sound,
    ``Angle.check_complete,
    ``Angle.check_iff,
    ``Angle.reject,
    ``Angle.example_pass,
    ``Angle.counterexample,
    ``Angle.rational_sound,
    ``Angle.rational_complete,
    ``Angle.rational_reject,
    ``Rounding.time_round_nearest,
    ``Suite.flatten_preserves,
    ``Suite.schedule_sound,
    ``Calibration.calibration_valid,
    ``Calibration.valid_at,
    ``Certificates.check_sound,
    ``Certificates.coverage,
    ``Certificates.checked_domain,
    ``Certificates.outward_sound,
    ``Certificates.threshold_from_outward,
    ``Certificates.compose_integer_bounds,
    ``Certificates.relative_outward_sound,
    ``Certificates.relative_outward_encloses,
    ``Certificates.check_relative_sound,
    ``Certificates.check_relative_domain_sound,
    ``Certificates.geometric_tail_cap_sound,
    ``Science.pair_keeps_number_magnetization,
    ``Science.pair_blocked_at_boundary,
    ``Science.matched_same_phase_peak,
    ``Drive.phaseNormalized,
    ``Drive.phaseExample,
    ``Drive.phaseWrongSign,
    ``Drive.rabiExposureExample,
    ``Parity.range,
    ``Parity.flip_bound
  ]
  for decl in declarations do
    let dependencies ← Lean.collectAxioms decl
    let unexpected := dependencies.filter fun dep => !allowed.contains dep
    if !unexpected.isEmpty then
      throwError "{decl} has unapproved axioms {unexpected}"
    Lean.logInfo m!"{decl} depends on {dependencies}"
