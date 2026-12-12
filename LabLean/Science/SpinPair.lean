import Std

namespace LabLean.Science

/-- One algebraic pair-creation step in one closed spinor population sector.
    Pump has at least two particles. No dynamics/transition probability is assumed. -/
theorem pair_keeps_number_magnetization (plus pump minus : Int) (available : 2 ≤ pump) :
    ((plus + 1) + (pump - 2) + (minus + 1) = plus + pump + minus) ∧
    ((plus + 1) - (minus + 1) = plus - minus) ∧ 0 ≤ pump - 2 := by omega

/-- Stopping at a pump occupation of 0 or 1 blocks this operation. -/
theorem pair_blocked_at_boundary (pump : Int) (h : pump < 2) :
    ¬ (2 ≤ pump) := by omega

/-- Algebraic part of the ideal SU(1,1) peak identity. The symbols
    c, s denote squared gain coefficients in a common exact scale.
    Here c=s+1 is already established by the ideal gain model. -/
theorem matched_same_phase_peak (c s : Int) (given : c = s + 1) :
    8 * c * s = 2 * (2 * s) * (2 * s + 2) := by
  rw [given]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_one]
  have h : s * (2 * s) = 2 * (s * s) := by
    rw [← Int.mul_assoc, Int.mul_comm s (2 : Int), Int.mul_assoc]
  omega

end LabLean.Science
