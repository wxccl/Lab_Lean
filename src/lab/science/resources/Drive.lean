import Std

namespace LabLean.Drive

/-- With a common positive denominator, compare relative phases modulo one turn.
The atomic phase accumulates through free and WAIT intervals; the final reference
offset is added only to the second ideal kick. -/
def PhaseAgreement (den atom p₁ p₂ reference expected : Int) : Prop :=
  0 < den ∧ (p₂ + reference - p₁ - atom - expected) % den = 0

instance (den atom p₁ p₂ reference expected : Int) :
    Decidable (PhaseAgreement den atom p₁ p₂ reference expected) := by
  unfold PhaseAgreement
  infer_instance

theorem phaseNormalized (den atom p₁ p₂ reference : Int) (valid : 0 < den) :
    PhaseAgreement den atom p₁ p₂ reference (p₂ + reference - p₁ - atom) := by
  simp [PhaseAgreement, valid]

theorem phaseExample : PhaseAgreement 20 2 0 5 0 3 := by decide

theorem phaseWrongSign : ¬ PhaseAgreement 20 2 0 5 0 7 := by decide

/-- The rational square of the effective rotation measured in turns.
This identity defines the trigonometric argument's squared scale. It is
independent of the floating-point evaluation of sine or square root. -/
def RabiExposure (fn fd tn td dn dd en ed : Int) : Prop :=
  0 ≤ fn ∧ 0 ≤ tn ∧ 0 < fd ∧ 0 < td ∧ 0 < dd ∧ 0 < ed ∧
    ((fn * dd)^2 + (dn * fd)^2) * tn^2 * ed = en * (fd * dd * td)^2

instance (fn fd tn td dn dd en ed : Int) :
    Decidable (RabiExposure fn fd tn td dn dd en ed) := by
  unfold RabiExposure
  infer_instance

theorem rabiExposureExample : RabiExposure 300 1 1 2000 400 1 1 16 := by decide

end LabLean.Drive
