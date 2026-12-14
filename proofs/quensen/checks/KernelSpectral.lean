import GeneralCurve

set_option warningAsError true

namespace IndependentSpectral
noncomputable section
open Matrix Physical Quensen.Extreme
open scoped Matrix ComplexOrder

theorem exact_affine_gate {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (j a b : ℝ) (positive : 0 < j) (slope : 0 ≤ a) :
    (∀ ρ : MState d, a * ((Matrix.trace (ρ.m * B)).re / j)^2 + b ≤
      ((Matrix.trace (ρ.m * (A * A))).re - (Matrix.trace (ρ.m * A)).re ^ 2) / j) ↔
    (∀ z r : ℝ, ((A - z • 1) * (A - z • 1) - (2 * a * r) • B + (j * (a * r^2 - b)) • 1).PosSemidef) :=
  Quensen.Extreme.affine_iff_spectral hA hB positive slope

theorem actual_mean_bridge {N k : ℕ} (positive : 0 < k) (proper : k < N)
    (bs : List (Block ℝ)) (size : (sizes bs).sum = N) (legal : ∀ b ∈ bs, BlockConditions k b) :
    let t := ((sumX bs)^2 + (sumY bs)^2) / ((N : ℝ) / 2)^2
    u22 N k (transverse bs) ≤ t ∧ u23 N k (transverse bs) ≤ t :=
  Quensen.Extreme.pure_both_radicands positive proper bs size legal

theorem complete_rectangle_gate {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (j a b z0 z1 r0 r1 : ℝ) (positive : 0 < j) (slope : 0 ≤ a)
    (centers : ∀ ρ : MState d, z0 ≤ (Matrix.trace (ρ.m * A)).re ∧
      (Matrix.trace (ρ.m * A)).re ≤ z1 ∧ r0 ≤ (Matrix.trace (ρ.m * B)).re / j ∧
      (Matrix.trace (ρ.m * B)).re / j ≤ r1) :
    (∀ ρ : MState d, a * ((Matrix.trace (ρ.m * B)).re / j)^2 + b ≤
      ((Matrix.trace (ρ.m * (A * A))).re - (Matrix.trace (ρ.m * A)).re ^ 2) / j) ↔
    (∀ z r : ℝ, z0 ≤ z → z ≤ z1 → r0 ≤ r → r ≤ r1 →
      ((A - z • 1) * (A - z • 1) - (2 * a * r) • B + (j * (a * r^2 - b)) • 1).PosSemidef) :=
  Quensen.Extreme.affine_iff_spectral_rectangle hA hB positive slope z0 z1 r0 r1 centers

theorem square_argument_not_free :
    UnitConvex (fun x : ℝ => x) ∧ UnitMonotone (fun x : ℝ => x) ∧
      ¬ UnitConvex (fun x : ℝ => Real.sqrt x) :=
  Quensen.Extreme.square_root_composition_not_automatic

theorem merely_necessary_convexity (eq23 : Bool) {k : ℕ} {g : ℝ → ℝ} {L : Block ℝ → Prop}
    (k_pos : 0 < k) (continuous : ContinuousOn g (Set.Ioo 0 1))
    (tight : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ b : Block ℝ,
      b.n = k ∧ BlockConditions k b ∧ L b ∧ L (reverseZ b) ∧ b.t = t ∧ b.v = b.j * g t)
    (globally_valid : ∀ N : ℕ, k < N → ∀ p : Outcome ℝ, Produced L N k p →
      0 ≤ (if eq23 then u23 N k p.s else u22 N k p.s) →
      ((N : ℝ) / 2) * g (if eq23 then u23 N k p.s else u22 N k p.s) ≤ p.v) :
    UnitConvex g :=
  Quensen.Extreme.necessary_convexity eq23 k_pos continuous tight globally_valid

#print axioms exact_affine_gate
#print axioms actual_mean_bridge
#print axioms complete_rectangle_gate
#print axioms square_argument_not_free
#print axioms merely_necessary_convexity

end
end IndependentSpectral
