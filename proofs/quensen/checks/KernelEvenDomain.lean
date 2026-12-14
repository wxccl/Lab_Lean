import ExactNearTotal

set_option warningAsError true

namespace IndependentEvenDomain
noncomputable section

open Quensen.Extreme

local instance : DecidableEq (Physical.Basis 12) := Physical.basisDecidableEq 12

theorem physical23_even_near_total {N K : ℕ} {ρ : MState (Physical.Basis N)}
    (hn : 10 ≤ N) (hlo : 2*K < N) (hhi : N ≤ 2*K+2) (hkp : Register.KP (2*K) ρ)
    (hphysical : 0 ≤ u23 N (2*K) (Physical.S ρ)) :
    u23 N (2*K) (Physical.S ρ) ≤ 1 ∧
      ((N : ℝ) / 2) * OriginalSpin.F (2*K) (Real.sqrt (u23 N (2*K) (Physical.S ρ))) ≤ Physical.V ρ :=
  Quensen.ExactNear.original23_even_near_total hn hlo hhi hkp hphysical

theorem physical23_twelve_ten {ρ : MState (Physical.Basis 12)} (hkp : Register.KP 10 ρ)
    (hphysical : 32 ≤ Physical.S ρ) :
    (Physical.S ρ - 32) / 36 ≤ 1 ∧
      6 * OriginalSpin.F 10 (Real.sqrt ((Physical.S ρ - 32) / 36)) ≤ Physical.V ρ := by
  have coefficient : x4 12 10 = 128 := by decide +kernel
  have h23 : u23 12 10 (Physical.S ρ) = (Physical.S ρ - 32) / 36 := by
    norm_num [u23, spinLength, xBound, coefficient]
  have result := Quensen.ExactNear.original23_twelve_ten hkp (by rw [h23]; linarith)
  simpa only [h23, OriginalSpin.G] using result

theorem physical22_twelve_ten_low {ρ : MState (Physical.Basis 12)} (hkp : Register.KP 10 ρ)
    (hlo : 36 ≤ Physical.S ρ) (hhi : Physical.S ρ ≤ 184 / 5) :
    6 * OriginalSpin.F 10 (Real.sqrt ((Physical.S ρ - 36) / 6)) ≤ Physical.V ρ := by
  have h22 : u22 12 10 (Physical.S ρ) = (Physical.S ρ - 36) / 6 := by
    norm_num [u22, spinLength]
  have result := Quensen.ExactNear.original22_twelve_ten_low hkp
    (by rw [h22]; linarith) (by rw [h22]; linarith)
  simpa only [h22, OriginalSpin.G] using result

#print axioms physical23_even_near_total
#print axioms physical23_twelve_ten
#print axioms physical22_twelve_ten_low

end
end IndependentEvenDomain
