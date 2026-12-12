import Std

namespace LabLean.Calibration

structure Context where
  device : String
  mode : String
  revision : String
  deriving DecidableEq, Repr

structure Window where
  first : Nat
  last : Nat
  deriving Repr

structure Record where
  context : Context
  window : Window
  deriving Repr

/-- All times here are already normalized to the same clock and origin. -/
def Valid (cal : Record) (requested : Context) (operation : Window) : Prop :=
  cal.context = requested ∧ cal.window.first ≤ operation.first ∧
    operation.first < operation.last ∧ operation.last ≤ cal.window.last

def check (cal : Record) (requested : Context) (operation : Window) : Bool :=
  decide (cal.context = requested ∧ cal.window.first ≤ operation.first ∧
    operation.first < operation.last ∧ operation.last ≤ cal.window.last)

theorem calibration_valid (cal : Record) (requested : Context) (operation : Window)
    (accepted : check cal requested operation = true) : Valid cal requested operation := by
  unfold Valid
  exact of_decide_eq_true accepted

theorem valid_at (cal : Record) (requested : Context) (operation : Window)
    (valid : Valid cal requested operation) (t : Nat)
    (on : operation.first ≤ t) (off : t < operation.last) :
    cal.window.first ≤ t ∧ t < cal.window.last := by
  rcases valid with ⟨_, beginIncluded, _, endIncluded⟩
  constructor <;> omega

private def setup : Context := ⟨"demo-clock", "buffered", "1"⟩
private def cal : Record := ⟨setup, ⟨4, 18⟩⟩

example : check cal setup ⟨4, 18⟩ = true := by decide
example : check cal setup ⟨4, 19⟩ = false := by decide
example : check cal { setup with mode := "manual" } ⟨4, 18⟩ = false := by decide

end LabLean.Calibration
