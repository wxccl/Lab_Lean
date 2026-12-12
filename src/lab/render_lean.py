"""Render a reviewable Lean model from the same frozen source facts."""
from fractions import Fraction


def _interval(lo, hi):
    return f"some ({lo}, {hi})"


def _ratio(num):
    return f"({num.numerator}, {num.denominator})"


def render_model(project):
    pulse, cal, goal = (project[key] for key in ("pulse", "calibration", "goal"))
    lines = [
        "import Std",
        "",
        "-- Derived from frozen source facts. Re-run formalize to change this model.",
        "-- Times are integer ticks; ratios are exact (numerator, positive denominator).",
        "namespace LabLeanProject",
        "",
        "def requestedEdges : Option (Int × Int) := "
        + (_interval(pulse["start"], pulse["end"]) if pulse else "none"),
        "def calibratedPiTicks : Option (Int × Int) := "
        + (_interval(cal["lo"], cal["hi"]) if cal else "none"),
    ]
    if goal:
        central, tol = Fraction(goal["nominal"]), Fraction(goal["tolerance"])
        lo, hi = central - tol, central + tol
        lines.append("def goalRatio : Option ((Int × Int) × (Int × Int)) := "
                     f"some ({_ratio(lo)}, {_ratio(hi)})")
        if pulse and cal:
            width = pulse["end"] - pulse["start"]
            lines += [
                "",
                "-- Requirement for the stated resonant, fixed-axis square-pulse model.",
                "-- Missing empirical and device-output obligations are tracked separately.",
                "def RequestedAngleWithinBudget : Prop :=",
                f"  let w : Int := {width}",
                f"  let lo : Int := {cal['lo']}",
                f"  let hi : Int := {cal['hi']}",
                "  0 ≤ w ∧ 0 < lo ∧ lo ≤ hi ∧",
                "    ∀ p : Int, lo ≤ p → p ≤ hi →",
                "      0 ≤ w ∧ 0 < p ∧",
                f"      {lo.numerator} * p ≤ {lo.denominator} * w ∧",
                f"      {hi.denominator} * w ≤ {hi.numerator} * p",
            ]
    else:
        lines.append("def goalRatio : Option ((Int × Int) × (Int × Int)) := none")
    lines += ["", "end LabLeanProject", ""]
    return "\n".join(lines)
