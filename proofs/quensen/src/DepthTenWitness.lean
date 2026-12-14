import PhysicalDicke
import OriginalSpin

noncomputable section

namespace Quensen.DepthTen

open Matrix Physical
open scoped Matrix BigOperators

-- ZH：标准自旋五磁化基 |m⟩ 的索引为 i=m+5，Jₓ 相邻耦合为 √((10−i)(i+1))/2。
def jx : Matrix (Fin 11) (Fin 11) ℂ := Matrix.of fun i j =>
  if i.val + 1 = j.val then (((Real.sqrt ((10 - (i.val : ℝ)) * (i.val + 1))) / 2 : ℝ) : ℂ)
  else if j.val + 1 = i.val then (((Real.sqrt ((10 - (j.val : ℝ)) * (j.val + 1))) / 2 : ℝ) : ℂ)
  else 0

-- ZH：同一自旋五磁化基中，J_z 的本征值依次为 −5 至 +5。
def jz : Matrix (Fin 11) (Fin 11) ℂ := Matrix.diagonal fun i => (i.val : ℂ) - 5

-- ZH：J_z 为厄米算符，因此下面的纵向方差对任意合法密度矩阵非负。
theorem jz_hermitian : jz.IsHermitian := by
  classical
  ext i j
  by_cases h : i = j <;> simp [jz, h, eq_comm]

-- ZH：只在 m=−1,0,+1 上取非零振幅；三项以 b,a,b 同相排列。
def amplitude (a b : ℝ) (i : Fin 11) : ℂ :=
  if i = 5 then a else if i = 4 ∨ i = 6 then b else 0

-- ZH：若有限和的其余八项都为零，有限和等于磁化 −1、0、+1 的三项和。
private theorem sum_three {R : Type*} [AddCommMonoid R] (f : Fin 11 → R)
    (hz : ∀ i, i ≠ 4 → i ≠ 5 → i ≠ 6 → f i = 0) :
    ∑ i, f i = f 4 + f 5 + f 6 := by
  classical
  have h : ({4, 5, 6} : Finset (Fin 11)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset h (fun i _ hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hz i hi.1 hi.2.1 hi.2.2)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

-- ZH：a²+2b²=1 时，上述十一维振幅构成真实的归一化纯旋量。
def trialKet (a b : ℝ) (h : a ^ 2 + 2 * b ^ 2 = 1) : Ket (Fin 11) :=
  ⟨amplitude a b, by
    simp only [← Complex.normSq_eq_norm_sq]
    rw [sum_three _ (fun i h4 h5 h6 => by simp [amplitude, h4, h5, h6])]
    norm_num [amplitude, Complex.normSq_ofReal]
    linarith only [h]⟩

-- ZH：任意算符作用于该旋量时，只需读取算符的三个支撑列。
private theorem trial_mulVec (a b : ℝ) (h : a ^ 2 + 2 * b ^ 2 = 1)
    (A : Matrix (Fin 11) (Fin 11) ℂ) (p : Fin 11) :
    (A *ᵥ (fun q => trialKet a b h q)) p = A p 4 * b + A p 5 * a + A p 6 * b := by
  simp only [Matrix.mulVec, dotProduct, trialKet, Ket.apply]
  rw [sum_three _ (fun i h4 h5 h6 => by simp [amplitude, h4, h5, h6])]
  norm_num [amplitude]

-- ZH：纯态在任意算符上的迹期望由这个三乘三子块精确给出。
private theorem trial_expect (a b : ℝ) (h : a ^ 2 + 2 * b ^ 2 = 1)
    (A : Matrix (Fin 11) (Fin 11) ℂ) :
    expect (MState.pure (trialKet a b h)) A =
      (((A 4 4 * b + A 4 5 * a + A 4 6 * b) * b) +
       ((A 5 4 * b + A 5 5 * a + A 5 6 * b) * a) +
       ((A 6 4 * b + A 6 5 * a + A 6 6 * b) * b)).re := by
  rw [expect_pure_mulVec]
  simp only [trial_mulVec]
  rw [sum_three _ (fun i h4 h5 h6 => by simp [trialKet, Ket.apply, amplitude, h4, h5, h6])]
  norm_num [trialKet, Ket.apply, amplitude]

-- ZH：J_z 的平方仍为对角阵，谱值为 m²。
theorem jz_sq : jz * jz = Matrix.diagonal (fun i : Fin 11 => ((i.val : ℂ) - 5) ^ 2) := by
  rw [jz, Matrix.diagonal_mul_diagonal]
  simp only [pow_two]

-- ZH：真实试探纯态上的横向均值为 2√30 ab，纵向均值为零，纵向二阶矩为 2b²。
theorem trial_moments (a b : ℝ) (h : a ^ 2 + 2 * b ^ 2 = 1) :
    let ρ := MState.pure (trialKet a b h)
    expect ρ jx = 2 * Real.sqrt 30 * a * b ∧
      expect ρ jz = 0 ∧ expect ρ (jz * jz) = 2 * b ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [trial_expect]
    norm_num [jx, Complex.mul_re, Complex.div_re]
    ring
  · rw [trial_expect]
    norm_num [jz, Matrix.diagonal_apply, Complex.mul_re]
  · rw [jz_sq, trial_expect]
    norm_num [Matrix.diagonal_apply, Complex.mul_re]
    ring

-- ZH：F₅ 在标准不可约自旋五空间中对所有约束态取纵向方差除以五的下确界。
def F5 (x : ℝ) : ℝ := sInf {v | ∃ ρ : MState (Fin 11),
  expect ρ jx = 5 * x ∧ v = (expect ρ (jz * jz) - expect ρ jz ^ 2) / 5}

-- ZH：对任何合法固定横向均值的密度矩阵，其方差都给 F₅ 的上界。
theorem F5_le_of_state (x : ℝ) (ρ : MState (Fin 11)) (hx : expect ρ jx = 5 * x) :
    F5 x ≤ (expect ρ (jz * jz) - expect ρ jz ^ 2) / 5 := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨σ, _, rfl⟩
    exact div_nonneg (variance_nonneg σ jz_hermitian) (by norm_num)
  · exact ⟨ρ, hx, rfl⟩

-- ZH：闭式试探旋量的中心权重为 (1+d)/2，两侧各为 (1−d)/4，d=√(1789/1944)。
-- 该态精确满足横向约束，方差恰为 (1−d)/2。
theorem spinFive_witness_closed : ∃ ψ : Ket (Fin 11),
    let ρ := MState.pure ψ
    expect ρ jx = 5 * Real.sqrt (31 / 648) ∧
      expect ρ (jz * jz) - expect ρ jz ^ 2 = (1 - Real.sqrt (1789 / 1944)) / 2 := by
  let d := Real.sqrt (1789 / 1944)
  let a := Real.sqrt ((1 + d) / 2)
  let b := Real.sqrt ((1 - d) / 4)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = (1789 / 1944 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd1 : d ≤ 1 := (sq_le_sq₀ hd0 (by norm_num)).1 (by rw [hd2]; norm_num)
  have ha : a ^ 2 = (1 + d) / 2 := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = (1 - d) / 4 := Real.sq_sqrt (by linarith only [hd1])
  have hNorm : a ^ 2 + 2 * b ^ 2 = 1 := by rw [ha, hb]; ring
  have h30 : Real.sqrt 30 ^ 2 = (30 : ℝ) := Real.sq_sqrt (by norm_num)
  have h31 : Real.sqrt (31 / 648) ^ 2 = (31 / 648 : ℝ) := Real.sq_sqrt (by norm_num)
  have hMean : 2 * Real.sqrt 30 * a * b = 5 * Real.sqrt (31 / 648) := by
    apply (sq_eq_sq₀ (by dsimp [a, b]; positivity) (by positivity)).1
    simp only [mul_pow, h30, ha, hb, h31]
    nlinarith only [hd2]
  obtain ⟨hx, hz, hz2⟩ := trial_moments a b hNorm
  refine ⟨trialKet a b hNorm, hx.trans hMean, ?_⟩
  rw [hz, hz2, hb]
  change 2 * ((1 - d) / 4) - (0 : ℝ) ^ 2 = (1 - d) / 2
  ring

-- ZH：闭式方差至多 1/48，以 d≥23/24 的正数平方比较验证。
theorem spinFive_witness : ∃ ψ : Ket (Fin 11),
    let ρ := MState.pure ψ
    expect ρ jx = 5 * Real.sqrt (31 / 648) ∧
      expect ρ (jz * jz) - expect ρ jz ^ 2 ≤ 1 / 48 := by
  obtain ⟨ψ, hx, hv⟩ := spinFive_witness_closed
  refine ⟨ψ, hx, ?_⟩
  rw [hv]
  have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 23 / 24) (Real.sqrt_nonneg (1789 / 1944))).1
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  linarith only [h]

-- ZH：对 N=12、k=10、S=607/18 的真实原式（23）根号内输入为 31/648。
theorem eq23_argument : Quensen.Extreme.u23 12 10 (607 / 18 : ℝ) = 31 / 648 := by
  unfold Quensen.Extreme.u23 Quensen.Extreme.xBound Quensen.Extreme.spinLength
  rw [show Quensen.Extreme.x4 12 10 = 128 by decide +kernel]
  norm_num

-- ZH：原式（23）的实际右端小于该点观测方差，因此这条见证不能排除深度上限 k=10。
-- 试探纯态给极小值上界，足够证明这里没有违反不等式。
theorem eq23_does_not_exclude :
    6 * F5 (Real.sqrt (Quensen.Extreme.u23 12 10 (607 / 18 : ℝ))) ≤ (1 / 40 : ℝ) ∧
      (1 / 40 : ℝ) < 27 / 406 := by
  rw [eq23_argument]
  obtain ⟨ψ, hx, hv⟩ := spinFive_witness
  have hF := F5_le_of_state _ (MState.pure ψ) hx
  constructor
  · linarith only [hF, hv]
  · norm_num

-- ZH：独立构造的自旋五 X 矩阵等于通用不可约自旋中 k=10 的 X 矩阵。
theorem jx_eq_original : jx = OriginalSpin.X 10 := by
  ext i j
  by_cases h : i.val + 1 = j.val
  · simp [jx, OriginalSpin.X, OriginalSpin.entryX, OriginalSpin.edge, h]
  · by_cases h' : j.val + 1 = i.val <;>
      simp [jx, OriginalSpin.X, OriginalSpin.entryX, OriginalSpin.edge, h, h']

-- ZH：独立构造的自旋五 Z 矩阵等于通用不可约自旋中 k=10 的 Z 矩阵。
theorem jz_eq_original : jz = OriginalSpin.Z 10 := by
  unfold jz OriginalSpin.Z
  congr 1
  funext i
  norm_num [OriginalSpin.magnetic, OriginalSpin.angle, Complex.ofReal_sub]

-- ZH：自旋五的两套极小值定义在同一精确线性约束和合法态域上相同。
theorem F5_eq_original (x : ℝ) : F5 x = OriginalSpin.F 10 x := by
  unfold F5 OriginalSpin.F
  congr 1
  ext v
  simp only [OriginalSpin.values, Set.mem_ofPred_eq, OriginalSpin.xMean, OriginalSpin.zVar,
    OriginalSpin.angle, jx_eq_original, jz_eq_original]
  norm_num
  constructor <;> rintro ⟨ρ, h, he⟩ <;> exact ⟨ρ, h, he.symm⟩

-- ZH：这个确切纯态也给出原函数右端的根式上界。
theorem eq23_closed_upper :
    6 * OriginalSpin.F 10 (Real.sqrt (Quensen.Extreme.u23 12 10 (607 / 18 : ℝ))) ≤
      (3 / 5 : ℝ) * (1 - Real.sqrt (1789 / 1944)) := by
  rw [eq23_argument, ← F5_eq_original]
  obtain ⟨ψ, hx, hv⟩ := spinFive_witness_closed
  have hF := F5_le_of_state _ (MState.pure ψ) hx
  linarith only [hF, hv]

-- ZH：式（23）的严格不越界结论适用于通用不可约自旋表示中的原函数。
theorem eq23_original_does_not_exclude :
    6 * OriginalSpin.F 10 (Real.sqrt (Quensen.Extreme.u23 12 10 (607 / 18 : ℝ))) < 27 / 406 := by
  rw [← F5_eq_original]
  exact lt_of_le_of_lt eq23_does_not_exclude.1 eq23_does_not_exclude.2

#print axioms spinFive_witness_closed
#print axioms spinFive_witness
#print axioms eq23_does_not_exclude
#print axioms eq23_original_does_not_exclude

end Quensen.DepthTen
