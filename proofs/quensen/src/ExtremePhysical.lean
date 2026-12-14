import ExtremeBrightDark
import Physical
import Mathlib.Analysis.Real.Sqrt

noncomputable section

namespace Quensen.Extreme

open Matrix
open scoped Matrix BigOperators Kronecker PauliMatrix ComplexConjugate

/-- The concrete square roots used by the real-valued witnesses. -/
def realRoots : Roots ℝ :=
  ⟨Real.sqrt, fun _ _ => Real.sqrt_nonneg _, fun _ h => Real.sq_sqrt h⟩

section TwoQubits

open Physical

def sitePair (i j : Fin 2) : Basis 2 := (i, j, PUnit.unit)

def brightDarkFactor : ℝ := Real.sqrt (1/2)

-- ZH 亮暗变换的实系数为 1/√2，其平方等于 1/2。
theorem brightDarkFactor_sq : brightDarkFactor^2 = 1/2 := Real.sq_sqrt (by norm_num)
#print axioms brightDarkFactor_sq

/-- In the laboratory order `|−⟩, |+⟩`, the dark amplitude is the scaled
difference of `|++⟩` and `|−−⟩`. -/
def toBrightDark (v : Basis 2 → ℂ) : BrightDark ℝ :=
  ⟨brightDarkFactor*((v (sitePair 0 1)).re+(v (sitePair 1 0)).re),
   brightDarkFactor*((v (sitePair 0 1)).im+(v (sitePair 1 0)).im),
   brightDarkFactor*((v (sitePair 1 1)).re+(v (sitePair 0 0)).re),
   brightDarkFactor*((v (sitePair 1 1)).im+(v (sitePair 0 0)).im),
   brightDarkFactor*((v (sitePair 1 1)).re-(v (sitePair 0 0)).re),
   brightDarkFactor*((v (sitePair 1 1)).im-(v (sitePair 0 0)).im),
   brightDarkFactor*((v (sitePair 0 1)).re-(v (sitePair 1 0)).re),
   brightDarkFactor*((v (sitePair 0 1)).im-(v (sitePair 1 0)).im)⟩

-- ZH 亮暗基变换保持双比特向量范数，任意归一双比特纯态均被覆盖。
theorem brightDark_norm_eq (v : Basis 2 → ℂ) :
    (toBrightDark v).norm = ∑ i : Basis 2, Complex.normSq (v i) := by
  simp only [toBrightDark, BrightDark.norm, BrightDark.p, BrightDark.d, BrightDark.singlet,
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
    Complex.normSq_apply]
  unfold sitePair
  have hc := brightDarkFactor_sq
  grind
#print axioms brightDark_norm_eq

/-- The block uses physical spin units because n/2=1. -/
def densitySpinTwoBlock (ρ : MState (Basis 2)) : Block ℝ :=
  ⟨2, expect ρ (J .x 2), expect ρ (J .y 2), S ρ, expect ρ (J .z 2),
   expect ρ (J .z 2 * J .z 2)⟩

/-- The four computational-basis spin moments extracted directly from a ket density matrix. -/
def physicalSpinTwoBlock (ψ : Ket (Basis 2)) : Block ℝ :=
  densitySpinTwoBlock (MState.pure ψ)

-- ZH 对任意两比特纯密度矩阵，计算基泡利构造和亮暗基公式给相同五个矩。
theorem physicalSpinTwo_eq (ψ : Ket (Basis 2)) :
    physicalSpinTwoBlock ψ = (toBrightDark ψ).block := by
  unfold physicalSpinTwoBlock densitySpinTwoBlock BrightDark.block
  congr 1 <;>
    simp [toBrightDark, BrightDark.x, BrightDark.y, BrightDark.z, BrightDark.p, BrightDark.d,
      sitePair, Physical.S, Physical.expect, Physical.expectMatrix, MState.m, MState.pure,
      HermitianMat.mat, Bra.eq_conj, Matrix.vecMulVec_apply, Matrix.trace, Matrix.mul_apply,
      Physical.J, Physical.twiceJ, Physical.pauli, PauliMatrix.pauliMatrix,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;>
    (have hs := brightDarkFactor_sq; grind)
#print axioms physicalSpinTwo_eq

-- ZH 任意两比特纯密度矩阵都满足矩模型的合法性及其全部单态、三重态输入条件。
theorem physicalSpinTwo_data (ψ : Ket (Basis 2)) :
    BlockConditions 2 (physicalSpinTwoBlock ψ) ∧ SpinTwoData (physicalSpinTwoBlock ψ) := by
  rw [physicalSpinTwo_eq]
  have h := (brightDark_norm_eq ψ).trans ψ.normalized
  exact ⟨brightDark_conditions realRoots _ h, Or.inr ⟨_, h, rfl⟩⟩
#print axioms physicalSpinTwo_data

private def admissibleSpinTwo : Set (Matrix (Basis 2) (Basis 2) ℂ) :=
  {m | let t := (expectMatrix m (J .x 2))^2+(expectMatrix m (J .y 2))^2
       t ≤ 1 ∧ spinOneG realRoots t ≤
         expectMatrix m (J .z 2 * J .z 2)-(expectMatrix m (J .z 2))^2}

-- ZH 两比特 G₁ 局域下界约束构成凸集合，对横向均值和纵向均值分别使用平方 Jensen。
theorem admissibleSpinTwo_convex : Convex ℝ admissibleSpinTwo := by
  intro x hx y hy a b ha hb hn
  let ex := expectMatrix x (J .x 2)
  let ey := expectMatrix x (J .y 2)
  let ez := expectMatrix x (J .z 2)
  let fx := expectMatrix y (J .x 2)
  let fy := expectMatrix y (J .y 2)
  let fz := expectMatrix y (J .z 2)
  let ex2 := expectMatrix x (J .z 2 * J .z 2)
  let fx2 := expectMatrix y (J .z 2 * J .z 2)
  let t := ex^2+ey^2
  let u := fx^2+fy^2
  let T := (a*ex+b*fx)^2+(a*ey+b*fy)^2
  have hxt : t ≤ 1 ∧ spinOneG realRoots t ≤ ex2-ez^2 := hx
  have hyu : u ≤ 1 ∧ spinOneG realRoots u ≤ fx2-fz^2 := hy
  have hs (p q : ℝ) : (a*p+b*q)^2 ≤ a*p^2+b*q^2 := by
    have e : a*p^2+b*q^2-(a*p+b*q)^2 = a*b*(p-q)^2 := by rw [show b=1-a by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p-q))]
  have hT : T ≤ a*t+b*u := by
    dsimp [T, t, u]
    linarith [hs ex fx, hs ey fy]
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have h1 : a*t+b*u ≤ 1 := by
    have e₁ := mul_le_mul_of_nonneg_left hxt.1 ha
    have e₂ := mul_le_mul_of_nonneg_left hyu.1 hb
    linarith
  have hmono := (spinOne_shape realRoots).1 T _ hT0 hT h1
  have hconv := (spinOne_shape realRoots).2 a b t u ha hb hn ht0 hxt.1 hu0 hyu.1
  have hp := mul_le_mul_of_nonneg_left hxt.2 ha
  have hq := mul_le_mul_of_nonneg_left hyu.2 hb
  change ((expectMatrix (a • x+b • y) (J .x 2))^2+(expectMatrix (a • x+b • y) (J .y 2))^2 ≤ 1 ∧ _)
  show _ ∧ spinOneG realRoots ((expectMatrix (a • x+b • y) (J .x 2))^2+
    (expectMatrix (a • x+b • y) (J .y 2))^2) ≤
      expectMatrix (a • x+b • y) (J .z 2 * J .z 2)-(expectMatrix (a • x+b • y) (J .z 2))^2
  simp only [expectMatrix_mix]
  change T ≤ 1 ∧ spinOneG realRoots T ≤ a*ex2+b*fx2-(a*ez+b*fz)^2
  exact ⟨hT.trans h1, by linarith [hs ez fz]⟩
#print axioms admissibleSpinTwo_convex

-- ZH 用 Physlib 的谱分解和凸性，G₁ 对任意合法两比特密度矩阵成立。
theorem physicalSpinTwo_mixed (ρ : MState (Basis 2)) :
    (densitySpinTwoBlock ρ).t ≤ 1 ∧ spinOneG realRoots (densitySpinTwoBlock ρ).t ≤ (densitySpinTwoBlock ρ).v := by
  classical
  obtain ⟨ψ, hs⟩ := ρ.spectralDecomposition
  let f : HermitianMat (Basis 2) ℂ →+ Matrix (Basis 2) (Basis 2) ℂ :=
    ⟨⟨HermitianMat.mat, HermitianMat.mat_zero⟩, HermitianMat.mat_add⟩
  have hρ : ρ.m = ∑ i, (ρ.spectrum i : ℝ) • (MState.pure (ψ i)).m := by
    change f ρ.M = _
    rw [hs, map_sum]
    simp [f, HermitianMat.mat_smul]
  have hw : ∀ i, 0 ≤ (ρ.spectrum i : ℝ) := fun i => (ρ.spectrum i).2.1
  have hp (i : Basis 2) : (MState.pure (ψ i)).m ∈ admissibleSpinTwo := by
    have he := brightDark_bound realRoots (toBrightDark (ψ i))
      ((brightDark_norm_eq (ψ i)).trans (ψ i).normalized)
    rw [← physicalSpinTwo_eq] at he
    exact he
  have hmem : ρ.m ∈ convexHull ℝ admissibleSpinTwo := by
    rw [hρ]
    exact mem_convexHull_of_exists_fintype (fun i => (ρ.spectrum i : ℝ))
      (fun i => (MState.pure (ψ i)).m) hw ρ.spectrum.normalized hp
      rfl
  exact convexHull_min (Set.Subset.refl _) admissibleSpinTwo_convex hmem
#print axioms physicalSpinTwo_mixed

end TwoQubits

end Quensen.Extreme
