import Std

namespace LabLean

structure Clock where
  id : String
  periodNs : Nat
  positive : 0 < periodNs

/-- Device ticks carry their clock in the type. -/
structure TimePoint (_ : Clock) where
  tick : Nat
  deriving DecidableEq, Repr

/-- A duration cannot be passed where a point is expected. -/
structure Duration (_ : Clock) where
  ticks : Nat
  deriving DecidableEq, Repr

def TimePoint.advance {clock : Clock} (t : TimePoint clock)
    (duration : Duration clock) : TimePoint clock :=
  ⟨t.tick + duration.ticks⟩

namespace Rounding

/-- Signed nanoseconds are rounded to the nearest tick. A tie rounds
to the greater tick. Lean's integer division is Euclidean. -/
def nearest (time period : Int) : Int :=
  time / period + if 2 * (time % period) < period then 0 else 1

/-- The doubled signed error is bounded on both sides by the period. -/
theorem time_round_nearest (time period : Int) (positive : 0 < period) :
    -period ≤ 2 * (nearest time period * period - time) ∧
    2 * (nearest time period * period - time) ≤ period := by
  have decomposition := Int.emod_add_mul_ediv time period
  have nonnegative := Int.emod_nonneg time (by omega : period ≠ 0)
  have smaller := Int.emod_lt_of_pos time positive
  unfold nearest
  by_cases side : 2 * (time % period) < period
  · rw [ite_eq_left side, Int.add_zero, Int.mul_comm (time / period) period]
    constructor <;> omega
  · rw [ite_eq_right side, Int.add_mul, Int.one_mul, Int.mul_comm (time / period) period]
    constructor <;> omega

example : nearest (-15) 10 = -1 := by decide
example : nearest 15 10 = 2 := by decide
example : nearest 14 10 = 1 := by decide

end Rounding
end LabLean
