import ExtremeRegisters

noncomputable section

namespace Quensen.Extreme

open Matrix Physical Register
open scoped Matrix BigOperators PauliMatrix ComplexConjugate

/-- Inverse of the bright/dark coordinate map in the experiment's basis order. -/
def fromBrightDark (q : BrightDark ℝ) (i : Basis 2) : ℂ :=
  if i.1=0 then
    if i.2.1=0 then ⟨brightDarkFactor*(q.br-q.dr), brightDarkFactor*(q.bi-q.di)⟩
    else ⟨brightDarkFactor*(q.ar+q.sr), brightDarkFactor*(q.ai+q.si)⟩
  else
    if i.2.1=0 then ⟨brightDarkFactor*(q.ar-q.sr), brightDarkFactor*(q.ai-q.si)⟩
    else ⟨brightDarkFactor*(q.br+q.dr), brightDarkFactor*(q.bi+q.di)⟩

-- ZH 把任何四个复分量从亮暗基逆变换到计算基，再变换回来逐分量得到原向量。
theorem brightDark_inverse (q : BrightDark ℝ) : toBrightDark (fromBrightDark q) = q := by
  cases q
  unfold toBrightDark
  congr 1 <;> simp [fromBrightDark, sitePair] <;> (have hs := brightDarkFactor_sq; grind)
#print axioms brightDark_inverse

-- ZH 对 x∈[0,1]，固定两比特 X 均值 x，在任意纯混态中纵向方差最小值精确等于 G₁(x²)，且可由零单态幅纯态达到。
theorem physicalSpinOne_minimum {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    IsLeast {v : ℝ | ∃ ρ : MState (Basis 2), expect ρ (J .x 2)=x ∧ V ρ=v}
      (spinOneG realRoots (x^2)) := by
  have hx0 : 0 ≤ x^2 := sq_nonneg _
  have hx1 : x^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  obtain ⟨q, hq, _, ht, hv, hqx, hqy⟩ := brightDark_sharp realRoots hx0 hx1
  have qx : q.block.x=x := by
    have hsq : q.block.x^2 = x^2 := by simpa [Block.t, hqy] using ht
    apply le_antisymm
    · exact nonnegative_of_square_le hqx h0 hsq.le
    · exact nonnegative_of_square_le h0 hqx hsq.ge
  let ψ : Ket (Basis 2) := ⟨fromBrightDark q, by
    have hn := brightDark_norm_eq (fromBrightDark q)
    rw [brightDark_inverse, hq] at hn
    simpa only [Complex.normSq_eq_norm_sq] using hn.symm⟩
  have hEq : physicalSpinTwoBlock ψ = q.block := (physicalSpinTwo_eq ψ).trans (congrArg BrightDark.block (brightDark_inverse q))
  refine ⟨⟨MState.pure ψ, ?_, ?_⟩, ?_⟩
  · exact (congrArg Block.x hEq).trans qx
  · exact (congrArg Block.v hEq).trans hv
  · intro v hv'
    obtain ⟨ρ, hρ, rfl⟩ := hv'
    have h := physicalSpinTwo_mixed ρ
    have ht' : x^2 ≤ (densitySpinTwoBlock ρ).t := by
      change x^2 ≤ (expect ρ (J .x 2))^2+(expect ρ (J .y 2))^2
      rw [hρ]
      linarith [sq_nonneg (expect ρ (J .y 2))]
    exact ((spinOne_shape realRoots).1 _ _ hx0 ht' h.1).trans h.2
#print axioms physicalSpinOne_minimum

-- ZH 对 x∈[0,1]，固定单比特的归一 X 均值为 x，归一纵向方差的精确极小值为 x²/2，由纯态达到。
theorem physicalSpinHalf_minimum {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    IsLeast {v : ℝ | ∃ ρ : MState (Basis 1), 2*expect ρ (J .x 1)=x ∧ 2*V ρ=v} (x^2/2) := by
  let z := Real.sqrt (1-x^2)
  have hx1 : x^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hzs : z^2=1-x^2 := Real.sq_sqrt (sub_nonneg.mpr hx1)
  have hz1 : z ≤ 1 := nonnegative_of_square_le hz0 (by norm_num) (by nlinarith only [hzs,sq_nonneg x])
  let a := Real.sqrt ((1-z)/2)
  let b := Real.sqrt ((1+z)/2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha : a^2=(1-z)/2 := Real.sq_sqrt (by linarith)
  have hb : b^2=(1+z)/2 := Real.sq_sqrt (by linarith)
  have hsum : a^2+b^2=1 := by linarith
  have hx : 2*a*b=x := by
    have e : (2*a*b)^2=x^2 := by
      calc
        _ = 4*a^2*b^2 := by ring
        _ = _ := by rw [ha,hb]; nlinarith only [hzs]
    have e0 : 0 ≤ 2*a*b := by positivity
    exact le_antisymm (nonnegative_of_square_le e0 h0 e.le) (nonnegative_of_square_le h0 e0 e.ge)
  let vec : Basis 1 → ℂ := fun i => if i.1=0 then (a : ℂ) else (b : ℂ)
  let ψ : Ket (Basis 1) := ⟨vec, by
    simp [vec, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.norm_real,
      abs_of_nonneg ha0, abs_of_nonneg hb0, hsum]⟩
  let ρ := MState.pure ψ
  have ex : expect ρ (J .x 1)=a*b := by
    simp [ρ, ψ, vec, Ket.apply, Physical.expect, Physical.expectMatrix, MState.m, MState.pure,
      HermitianMat.mat, Bra.eq_conj, Matrix.vecMulVec_apply, Matrix.trace, Matrix.mul_apply,
      Physical.J, Physical.twiceJ, Physical.pauli, PauliMatrix.pauliMatrix,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    ring
  have ez : expect ρ (J .z 1)=z/2 := by
    simp [ρ, ψ, vec, Ket.apply, Physical.expect, Physical.expectMatrix, MState.m, MState.pure,
      HermitianMat.mat, Bra.eq_conj, Matrix.vecMulVec_apply, Matrix.trace, Matrix.mul_apply,
      Physical.J, Physical.twiceJ, Physical.pauli, PauliMatrix.pauliMatrix,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    nlinarith only [ha,hb]
  have ez2 : expect ρ (J .z 1 * J .z 1)=1/4 :=
    (physicalQubit_chunk ⟨1,by decide,ρ⟩ (by change 1 ≤ 1; decide)).1
  refine ⟨⟨ρ, by rw [ex]; linarith only [hx], by unfold V; rw [ez,ez2]; nlinarith only [hzs]⟩, ?_⟩
  intro v hv
  obtain ⟨rho', hRho, rfl⟩ := hv
  let q : Chunk := ⟨1,by decide,rho'⟩
  obtain ⟨hq2,hq⟩ := physicalQubit_chunk q (by change 1 ≤ 1; decide)
  have hqx := mx q
  change (1:ℝ)/2*q.m.x = expect rho' (J .x 1) at hqx
  have hqx' : q.m.x=x := by linarith only [hqx,hRho]
  change q.m.x^2+q.m.y^2+4*q.m.z^2 ≤ 1 at hq
  rw [hqx'] at hq
  change x^2/2 ≤ 2*(q.m.z2-q.m.z^2)
  rw [hq2]
  nlinarith only [hq,sq_nonneg q.m.y]
#print axioms physicalSpinHalf_minimum

end Quensen.Extreme
