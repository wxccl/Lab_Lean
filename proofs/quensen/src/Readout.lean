import Spin
import Depth
import Dynamics

namespace Readout
open Std Lean.Grind
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

-- N=12, bins indexed by N_+ from 0 to 12. Counts are empirical inputs.
def z12 : List Nat := [0, 0, 0, 0, 0, 0, 27, 2, 0, 0, 0, 0, 0]
def x12 : List Nat := [6, 0, 5, 3, 4, 2, 4, 0, 2, 0, 4, 2, 4]

def sumM (k : Nat) : List Nat → Int → Int
  | [],_ => 0
  | a::as,m => (a:Int)*m^k+sumM k as (m+1)

def moment (c : List Nat) (k : Nat) : Rat :=
  (sumM k c (-6) : Rat)/(c.sum:Rat)
def v : Rat := (moment z12 2-(moment z12 1)^2)*z12.sum/((z12.sum:Rat)-1)
def s : Rat := 2*moment x12 2
def d : Rat := s-6
def alt : List Nat → Int
  | [] => 0
  | a::as => (a:Int) - alt as
def p : Rat := (alt z12 : Rat) / (z12.sum:Rat)

theorem moments : z12.sum=29 ∧ x12.sum=36 ∧ moment z12 1=2/29 ∧
    v=27/406 ∧ s=607/18 ∧ d=499/18 ∧ 0<d := by decide +kernel

theorem point : 0 < 11*v/d ∧ 11*v/d < 1 := by decide +kernel

-- This statement concerns the plugged-in moment tuple, not the unknown true state.
theorem incompatible : ∀ z t : Rat, t-z^2=4*v → ¬ Spin.Sep (12:Rat) (4*d) z t := by
  intro z t hv
  apply Spin.squeezing (by decide +kernel) (by decide +kernel)
  unfold Spin.xi2
  rw [hv]
  decide +kernel

theorem parity_depth : ¬ Depth.Produced (10:Rat) 12 (4*s) p := by
  rw [show s=607/18 by decide +kernel,show p=25/29 by decide +kernel]
  exact Depth.witness12

-- An uncertainty guard. All inputs scaled by four as in Spin. No confidence
-- interval follows unless an external procedure certifies the premises.
theorem robust {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (n d0 z t dMin vMax : R)
    (hn : 1 ≤ n) (hd : dMin ≤ d0) (hv : t-z^2 ≤ vMax)
    (gap : (n-1)*vMax < dMin) : ¬ Spin.Sep n d0 z t := by
  intro h
  have a := Spin.eq28 h hn
  have b := OrderedRing.mul_le_mul_of_nonneg_left hv (show 0 ≤ n-1 by grind)
  grind

#print axioms moments
#print axioms point
#print axioms incompatible
#print axioms parity_depth
#print axioms robust
end Readout
