import Std

namespace LabLean.Suite

/-- All endpoints are on one shared clock. An event occupies [start, stop). -/
structure Event where
  resource : String
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def Event.shift (offset : Nat) (e : Event) : Event :=
  { e with start := offset + e.start, stop := offset + e.stop }

/-- Finite trees with single resource events, parallel composition and explicit
relative delays. A sequential composition must supply the second branch offset. -/
inductive Schedule where
  | empty
  | event (e : Event)
  | parallel (first second : Schedule)
  | delay (offset : Nat) (child : Schedule)
  deriving Repr

def flatten : Schedule → List Event
  | .empty => []
  | .event e => [e]
  | .parallel first second => flatten first ++ flatten second
  | .delay offset child => (flatten child).map (Event.shift offset)

/-- Reference denotation of a tree as a predicate over timestamped events. -/
def Denotes : Schedule → Event → Prop
  | .empty, _ => False
  | .event e, actual => actual = e
  | .parallel first second, actual => Denotes first actual ∨ Denotes second actual
  | .delay offset child, actual =>
      ∃ source, Denotes child source ∧ source.shift offset = actual

theorem flatten_preserves (schedule : Schedule) (actual : Event) :
    actual ∈ flatten schedule ↔ Denotes schedule actual := by
  induction schedule generalizing actual with
  | empty => simp [flatten, Denotes]
  | event e => simp [flatten, Denotes]
  | parallel first second ihFirst ihSecond =>
      simp [flatten, Denotes, ihFirst, ihSecond]
  | delay offset child ih =>
      simp only [flatten, Denotes, List.mem_map, ih]

/-- Exclusivity with guard time. Distinct resources do not compete. -/
def Compatible (guard : Nat) (a b : Event) : Prop :=
  a.resource ≠ b.resource ∨ a.stop + guard ≤ b.start ∨
    b.stop + guard ≤ a.start

def compatible (guard : Nat) (a b : Event) : Bool :=
  decide (a.resource ≠ b.resource ∨ a.stop + guard ≤ b.start ∨
    b.stop + guard ≤ a.start)

def wellFormed (resources : List String) (e : Event) : Bool :=
  decide (e.resource ∈ resources ∧ e.start < e.stop)

def check (resources : List String) (guard : Nat) : List Event → Bool
  | [] => true
  | a :: rest => (wellFormed resources a &&
      (rest.all fun b => compatible guard a b)) && check resources guard rest

/-- Resource names must resolve, all events have positive duration, and each
pair of occurrences must meet the exclusive-resource guard constraint. -/
def Safe (resources : List String) (guard : Nat) (events : List Event) : Prop :=
  (∀ e ∈ events, e.resource ∈ resources ∧ e.start < e.stop) ∧
    events.Pairwise (Compatible guard)

theorem schedule_sound (resources : List String) (guard : Nat) (events : List Event)
    (accepted : check resources guard events = true) : Safe resources guard events := by
  induction events with
  | nil => simp [Safe]
  | cons head tail ih =>
      simp only [check, Bool.and_eq_true] at accepted
      rcases accepted with ⟨⟨ok, compatibleWithTail⟩, rest⟩
      have clean := ih rest
      refine ⟨?_, .cons ?_ clean.2⟩
      · intro e member
        rcases List.mem_cons.mp member with same | tailMember
        · subst e
          exact of_decide_eq_true ok
        · exact clean.1 e tailMember
      · intro b member
        unfold Compatible
        exact of_decide_eq_true (List.all_eq_true.mp compatibleWithTail b member)

example : check ["gate"] 0
    [⟨"gate", 0, 10⟩, ⟨"gate", 10, 20⟩] = true := by decide
example : check ["gate"] 0
    [⟨"gate", 0, 10⟩, ⟨"gate", 9, 20⟩] = false := by decide
example : check ["gate"] 1
    [⟨"gate", 0, 10⟩, ⟨"gate", 10, 20⟩] = false := by decide
example : check ["gate"] 0 [⟨"missing", 0, 10⟩] = false := by decide
example : flatten (.delay 5 (.parallel (.event ⟨"a", 0, 7⟩)
    (.delay 4 (.event ⟨"b", 0, 7⟩)))) = [⟨"a", 5, 12⟩, ⟨"b", 9, 16⟩] :=
  by decide

end LabLean.Suite
