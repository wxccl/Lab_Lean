import PhysicalDicke

noncomputable section

namespace Physical

open Matrix
open scoped Matrix PauliMatrix BigOperators
set_option maxHeartbeats 700000

-- ZH：归一化振幅 (1,s) 的单比特旋量。
def equatorKet (s : ℂ) : Ket (Fin 2) :=
  Ket.normalize ![1, s] ⟨0, by simp⟩

-- ZH：s=±1 时，等幅旋量是横向 X 的本征态，本征值为 s。
theorem equator_x_eigen (s : ℂ) (hs : s * s = 1) :
    pauli .x *ᵥ (fun p => equatorKet s p) = fun p => s * equatorKet s p := by
  funext p
  fin_cases p <;> simp [pauli, PauliMatrix.pauliMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    equatorKet, Ket.normalize, Ket.apply, div_eq_mul_inv]
  rw [← mul_assoc, hs, one_mul]

-- ZH：s=±1 的实数等幅旋量密度矩阵具有 (s,0,0) 布洛赫向量。
theorem equator_x_site (s : ℝ) (hs : s ^ 2 = 1) :
    site (MState.pure (equatorKet (s : ℂ))) = ⟨s, 0, 0⟩ := by
  let ρ := MState.pure (equatorKet (s : ℂ))
  have hs' : (s : ℂ) * (s : ℂ) = 1 := by
    simpa [pow_two, Complex.ofReal_mul] using congrArg Complex.ofReal hs
  have hx : (site ρ).x = s := by
    change expect (MState.pure (equatorKet (s : ℂ))) (pauli .x) = s
    simpa using expect_pure_eigen (equatorKet (s : ℂ)) (pauli .x) s (equator_x_eigen s hs')
  have hv := site_valid ρ
  rw [Spin.valid, hx, hs] at hv
  have hy : (site ρ).y = 0 := by
    have h : (site ρ).y ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (site ρ).z]) (sq_nonneg _)
    exact eq_zero_of_pow_eq_zero h
  have hz : (site ρ).z = 0 := by
    have h : (site ρ).z ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (site ρ).y]) (sq_nonneg _)
    exact eq_zero_of_pow_eq_zero h
  change site ρ = _
  cases hr : site ρ
  simp_all

-- ZH：正模式计算基矢的纯态具有 (0,0,1) 布洛赫向量。
theorem positive_z_site : site (MState.pure (Ket.basis (1 : Fin 2))) = ⟨0, 0, 1⟩ := by
  simp [site, expect, expectMatrix, Matrix.trace, Matrix.mul_apply,
    MState.pure_apply, Ket.basis, Ket.apply, pauli, PauliMatrix.pauliMatrix]

-- ZH：负模式计算基矢的纯态具有 (0,0,−1) 布洛赫向量。
theorem negative_z_site : site (MState.pure (Ket.basis (0 : Fin 2))) = ⟨0, 0, -1⟩ := by
  simp [site, expect, expectMatrix, Matrix.trace, Matrix.mul_apply,
    MState.pure_apply, Ket.basis, Ket.apply, pauli, PauliMatrix.pauliMatrix]

-- ZH：实验基序中归一化的 (1,−i) 态在 Y 轴上的期望是 +1，核对横向相位方向。
theorem positive_y_expect : expect (MState.pure (equatorKet (-Complex.I))) (pauli .y) = 1 := by
  have hy : pauli .y *ᵥ (fun p => equatorKet (-Complex.I) p) =
      fun p => (1 : ℂ) * equatorKet (-Complex.I) p := by
    funext p
    fin_cases p <;> simp [pauli, PauliMatrix.pauliMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, equatorKet, Ket.normalize, Ket.apply, div_eq_mul_inv,
      ← mul_assoc, Complex.I_mul_I]
  simpa using expect_pure_eigen (equatorKet (-Complex.I)) (pauli .y) 1 hy

-- ZH：把给定两个单比特态按次序做张量积。
def productTwo (a b : MState (Fin 2)) : MState (Basis 2) :=
  product 2 (Fin.cases a fun _ => b)

-- ZH：任意两个合法单比特态的直积都是完全可分态。
theorem productTwo_sep (a b : MState (Fin 2)) : FullySep (productTwo a b) := by
  unfold productTwo
  apply product_isFullySep

-- ZH：任意两个单比特态的直积 S、V 直接由两个布洛赫向量给出。
theorem productTwo_moments (a b : MState (Fin 2)) :
    S (productTwo a b) = (2 + (site a).x * (site b).x + (site a).y * (site b).y) / 2 ∧
      V (productTwo a b) = (2 - (site a).z ^ 2 - (site b).z ^ 2) / 4 := by
  let f : Fin 2 → MState (Fin 2) := Fin.cases a fun _ => b
  have hs (axis : Axis) : 4 * expect (productTwo a b) (J axis 2 * J axis 2) =
      Spin.second axis.proj [site a, site b] := by
    rw [← twiceJ_sq_exp]
    exact product_second axis 2 f
  have hm : 2 * expect (productTwo a b) (J .z 2) = (site a).z + (site b).z := by
    rw [← twiceJ_exp]
    have hm := product_mean .z 2 f
    change expect (productTwo a b) (twiceJ .z 2) = Spin.mean Axis.z.proj [site a, site b] at hm
    simpa only [Spin.mean, Axis.proj, add_zero] using hm
  have hm' : expect (productTwo a b) (J .z 2) = ((site a).z + (site b).z) / 2 := by
    linarith only [hm]
  have hx := hs .x
  have hy := hs .y
  have hz := hs .z
  simp only [Spin.second, Spin.mean, Axis.proj, add_zero, mul_zero] at hx hy hz
  constructor
  · simp only [S, expect_add]
    linarith only [hx, hy]
  · rw [V, hm']
    nlinarith only [hz]

-- ZH：两个同向 X 极化粒子是真实可分态，式 (28) 取等且 E7 恰为一。
theorem same_x_tight :
    let a := MState.pure (equatorKet 1)
    let ρ := productTwo a a
    FullySep ρ ∧ S ρ = 3 / 2 ∧ V ρ = 1 / 2 ∧ xi2 ρ = 1 := by
  dsimp only
  let a := MState.pure (equatorKet 1)
  have ha : site a = ⟨1, 0, 0⟩ := by simpa [a] using equator_x_site 1 (by norm_num)
  obtain ⟨hS, hV⟩ := productTwo_moments a a
  norm_num [ha] at hS hV
  refine ⟨productTwo_sep a a, hS, hV, ?_⟩
  change xi2 (productTwo a a) = 1
  norm_num [xi2, D, hS, hV]

-- ZH：反向 X 极化的真实可分态即使形式比值小于一也不可使用 E7，因 D 为负。
theorem opposite_x_negative :
    let ρ := productTwo (MState.pure (equatorKet 1)) (MState.pure (equatorKet (-1)))
    FullySep ρ ∧ D ρ = -1 / 2 ∧ xi2 ρ = -1 := by
  dsimp only
  let a := MState.pure (equatorKet 1)
  let b := MState.pure (equatorKet (-1))
  have ha : site a = ⟨1, 0, 0⟩ := by simpa [a] using equator_x_site 1 (by norm_num)
  have hb : site b = ⟨-1, 0, 0⟩ := by simpa [b] using equator_x_site (-1) (by norm_num)
  obtain ⟨hS, hV⟩ := productTwo_moments a b
  norm_num [ha, hb] at hS hV
  refine ⟨productTwo_sep a b, ?_, ?_⟩
  · change D (productTwo a b) = -1 / 2
    norm_num [D, hS]
  · change xi2 (productTwo a b) = -1
    norm_num [xi2, D, hS, hV]

-- ZH：两个正 Z 极化粒子的真实可分态具有零 E7 分母，故比值不适用于排除。
theorem same_z_singular :
    let a := MState.pure (Ket.basis (1 : Fin 2))
    let ρ := productTwo a a
    FullySep ρ ∧ D ρ = 0 ∧ V ρ = 0 := by
  dsimp only
  let a := MState.pure (Ket.basis (1 : Fin 2))
  obtain ⟨hS, hV⟩ := productTwo_moments a a
  have ha : site a = ⟨0, 0, 1⟩ := positive_z_site
  norm_num [ha] at hS hV
  refine ⟨productTwo_sep a a, ?_, hV⟩
  change D (productTwo a a) = 0
  norm_num [D, hS]

-- ZH：双粒子中心 Dicke 态有正分母和零方差，E7 严格排除完全可分。
theorem two_dicke_e7 :
    let ρ := MState.pure (dicke 2 (2 / 2) (Nat.div_le_self 2 2))
    D ρ = 1 ∧ V ρ = 0 ∧ xi2 ρ = 0 ∧ ¬ FullySep ρ := by
  dsimp only
  let ρ := MState.pure (dicke 2 (2 / 2) (Nat.div_le_self 2 2))
  have hS : S ρ = 2 := by
    have h := dicke_attains_R 2
    rw [Quensen.Extreme.rBound_formula] at h
    change S ρ = ((2 : ℝ) / 2) * (2 / 2 + 1) - (((2 % 2 : ℕ) : ℝ) / 4) at h
    norm_num at h
    exact h
  have hD : D ρ = 1 := by norm_num [D, hS]
  have hz : expect ρ (J .z 2 * J .z 2) = 0 := by simpa using dicke_z_central 2
  have hv := variance_nonneg ρ (J_hermitian .z 2)
  have hV : V ρ = 0 := by
    unfold V
    rw [hz]
    linarith [sq_nonneg (expect ρ (J .z 2))]
  have hξ : xi2 ρ = 0 := by simp [xi2, hV]
  exact ⟨hD, hV, hξ, squeezed_not_fullySep (by decide) (by rw [hD]; norm_num)
    (by rw [hξ]; norm_num)⟩

#print axioms same_x_tight
#print axioms opposite_x_negative
#print axioms same_z_singular
#print axioms two_dicke_e7

end Physical
