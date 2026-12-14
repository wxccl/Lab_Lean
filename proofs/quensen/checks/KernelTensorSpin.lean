import FullSpinEquality

set_option warningAsError true

namespace IndependentTensorSpin
noncomputable section

open Physical OriginalSpin

def fullPhysicalValues (n : ℕ) (x : ℝ) : Set ℝ :=
  {v | ∃ ρ : MState (Physical.Basis n),
    Physical.expect ρ (Physical.J .x n) = ((n : ℝ) / 2) * x ∧
    (Physical.expect ρ (Physical.J .z n * Physical.J .z n) - (Physical.expect ρ (Physical.J .z n))^2) / ((n : ℝ) / 2) = v}

def irrepPhysicalValues (n : ℕ) (x : ℝ) : Set ℝ :=
  {v | ∃ ρ : MState (Fin (n + 1)),
    Physical.expect ρ (OriginalSpin.X n) = ((n : ℝ) / 2) * x ∧
    (Physical.expect ρ (OriginalSpin.Z n * OriginalSpin.Z n) - (Physical.expect ρ (OriginalSpin.Z n))^2) / ((n : ℝ) / 2) = v}

theorem full_irrep_values_same {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    fullPhysicalValues n x = irrepPhysicalValues n x :=
  OriginalSpin.tensor_values_eq hx

theorem full_inf_same {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    sInf (fullPhysicalValues n x) = OriginalSpin.F n x :=
  OriginalSpin.tensor_inf_eq hx

#print axioms OriginalSpin.edge_sum_le
#print axioms OriginalSpin.variance_layer
#print axioms Physical.DickeBasis.W_isometry
#print axioms Physical.DickeBasis.W_intertwines_X
#print axioms Physical.DickeBasis.W_intertwines_Z
#print axioms Physical.DickeBasis.liftState_spin_moments
#print axioms full_irrep_values_same
#print axioms full_inf_same

end
end IndependentTensorSpin
