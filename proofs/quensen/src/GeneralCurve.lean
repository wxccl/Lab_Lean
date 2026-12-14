import PhysicalDicke
import ExtremeMixture

noncomputable section

namespace Quensen.Extreme

open Matrix Physical
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 1800000

/-! Exact intermediate statements for equations (22) and (23). The pure-state
mean bridge is the analogue of Vitagliano et al. (13), with measured axes
relabeled. The spectral theorem below characterizes a candidate affine minorant.
Neither statement supplies general convexity or orders different spin sectors. -/

def meanSquare (bs : List (Block ℝ)) : ℝ := (sumX bs)^2+(sumY bs)^2

private theorem cap_variance {k : Nat} {b : Block ℝ} (h : BlockConditions k b) :
    b.tv ≤ b.j*(spinLength k + 1) - (spinLength k : ℝ)*(b.j*b.t) := by
  have hj : 0 ≤ b.j := by
    change 0 ≤ (b.n : ℝ)/2
    positivity
  have hkj : b.j ≤ (spinLength k : ℝ) := spinLength_le h.cap
  have hb := h.bloch
  have hz : 0 ≤ b.z2 := by
    have hp := h.parity
    have he : (0 : ℝ) ≤ ((b.n % 2 : Nat) : ℝ)/4 := by positivity
    exact he.trans hp
  have hgap := mul_nonneg (mul_nonneg hj (sub_nonneg.mpr hkj)) (sub_nonneg.mpr hb)
  unfold Block.tv
  nlinarith only [h.casimir, hz, hgap]

private theorem cap_variance_sum {k : Nat} (bs : List (Block ℝ))
    (h : ∀ b ∈ bs, BlockConditions k b) :
    tvSum bs ≤ weights bs*(spinLength k + 1) - (spinLength k : ℝ)*weightedT bs := by
  induction bs with
  | nil => simp [tvSum, weights, weightedT]
  | cons b bs ih =>
    have hb := cap_variance (h b (List.mem_cons_self ..))
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change b.tv+tvSum bs ≤ (b.j+weights bs)*(spinLength k + 1) -
      (spinLength k : ℝ)*(b.j*b.t+weightedT bs)
    linarith only [hb, hs]

-- ZH 式（22）的纯分块桥可强化为总横向均值平方的直接界。这里 J 乘在两边，未提前除分母。
theorem pure_mean22 {k : Nat} (bs : List (Block ℝ))
    (h : ∀ b ∈ bs, BlockConditions k b) :
    weights bs * (transverse bs - weights bs * (spinLength k + 1)) ≤
      (weights bs - spinLength k) * meanSquare bs := by
  have hJ : 0 ≤ weights bs := by
    have r := weight_ranges bs h
    exact r.1.trans r.2
  have hK : 0 ≤ (spinLength k : ℝ) := by
    change 0 ≤ (k : ℝ)/2
    positivity
  have hc := mul_le_mul_of_nonneg_left (cap_variance_sum bs h) hJ
  have hn : meanSquare bs ≤ weights bs * weightedT bs := weighted_norm bs
  have hnK := mul_le_mul_of_nonneg_left hn hK
  change weights bs * (tvSum bs + (sumX bs)^2 + (sumY bs)^2 - weights bs * (spinLength k + 1)) ≤
    (weights bs - spinLength k) * ((sumX bs)^2+(sumY bs)^2)
  unfold meanSquare at hnK
  linarith only [hc, hnK]
#print axioms pure_mean22

-- ZH 式（23）的纯分块横向二阶矩扣除 X 后，至多等于同一分块总横向均值长度的平方。
theorem pure_mean23 {k : Nat} (hk : 0 < k) (bs : List (Block ℝ))
    (h : ∀ b ∈ bs, BlockConditions k b) :
    transverse bs - xBound (sizes bs).sum k ≤ meanSquare bs := by
  have ht := partition_tv hk bs h
  unfold transverse meanSquare
  linarith only [ht]
#print axioms pure_mean23

-- ZH 若 1≤k<N，则两个合法根号的平方均不大于纯分块总横向均值除以 J 后的长度平方。
theorem pure_both_radicands {N k : Nat} (hk : 0 < k) (hkn : k < N)
    (bs : List (Block ℝ)) (hN : (sizes bs).sum=N) (h : ∀ b ∈ bs, BlockConditions k b) :
    u22 N k (transverse bs) ≤ meanSquare bs / (spinLength N : ℝ)^2 ∧
    u23 N k (transverse bs) ≤ meanSquare bs / (spinLength N : ℝ)^2 := by
  let J : ℝ := spinLength N
  let K : ℝ := spinLength k
  let Q := meanSquare bs
  have ho : weights bs = J := (weights_eq bs).trans (congrArg (spinLength (R := ℝ)) hN)
  have hJ : 0 < J := by
    change 0 < (N : ℝ)/2
    have hn : 0 < N := Nat.lt_trans hk hkn
    positivity
  have hJK : 0 < J-K := by
    change 0 < (N : ℝ)/2-(k : ℝ)/2
    have hh : (k : ℝ) < N := by exact_mod_cast hkn
    linarith
  have h22 := pure_mean22 bs h
  rw [ho] at h22
  have h23 := pure_mean23 hk bs h
  rw [hN] at h23
  constructor
  · change (transverse bs-J*(K+1))/(J*(J-K)) ≤ Q/J^2
    have hD : 0 < J*(J-K) := mul_pos hJ hJK
    apply (div_le_iff₀ hD).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < J^2 by positivity)).2
    have hh := mul_le_mul_of_nonneg_right h22 hJ.le
    change (transverse bs - J * (K + 1)) * J ^ 2 ≤ Q * (J * (J - K))
    dsimp [Q]
    nlinarith only [hh]
  · change (transverse bs-xBound N k)/J^2 ≤ Q/J^2
    gcongr
#print axioms pure_both_radicands

section Spectral

variable {d : Type} [Fintype d] [DecidableEq d]

-- ZH 对任意有限维厄米矩阵，正半定等价于它在所有归一化密度矩阵中的期望非负。
theorem psd_iff_nonnegative_expectation {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ ρ : MState d, 0 ≤ expect ρ A := by
  constructor
  · intro hp ρ
    let H : HermitianMat d ℂ := ⟨A, hA⟩
    have hH : 0 ≤ H := HermitianMat.zero_le_iff.mpr (show H.mat.PosSemidef from hp)
    change 0 ≤ ρ.exp_val H
    exact ρ.exp_val_nonneg hH
  · intro h
    rw [hA.posSemidef_iff_eigenvalues_nonneg]
    intro i
    let ψ : Ket d := ⟨(hA.eigenvectorUnitary · i), Matrix.unitaryGroup_row_norm _ i⟩
    have he : A *ᵥ (fun p => ψ p) = fun p => (hA.eigenvalues i : ℂ) * ψ p := by
      have hψ : (fun p => ψ p) = (hA.eigenvectorBasis i).ofLp := by
        funext p
        simp only [ψ, Ket.apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
      calc
        _ = hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp := by
          rw [hψ, hA.mulVec_eigenvectorBasis]
        _ = _ := by
          funext p
          rw [Pi.smul_apply, Complex.real_smul, ← congrFun hψ p]
    simpa [expect_pure_eigen ψ A (hA.eigenvalues i : ℂ) he] using h (MState.pure ψ)
#print axioms psd_iff_nonnegative_expectation

def varianceZ (ρ : MState d) (A : Matrix d d ℂ) : ℝ := expect ρ (A*A) - expect ρ A ^ 2

/-- The parameters z and r are independent numerical centers. -/
def spectralLine (A B : Matrix d d ℂ) (j a b z r : ℝ) : Matrix d d ℂ :=
  (A-z • 1)*(A-z • 1) - (2*a*r) • B + (j*(a*r^2-b)) • 1

-- ZH 谱矩阵的期望精确分解为目标放松量，加两个由中心偏移产生的平方。
theorem spectral_line_identity (ρ : MState d) (A B : Matrix d d ℂ) {j : ℝ} (hj : j ≠ 0)
    (a b z r : ℝ) :
    expect ρ (spectralLine A B j a b z r) =
      varianceZ ρ A - j*(a*(expect ρ B/j)^2+b) +
        (z-expect ρ A)^2 + j*a*(r-expect ρ B/j)^2 := by
  simp only [spectralLine, expect_add, expect_sub, expect_smul, expect_one, mul_one,
    variance_center, varianceZ]
  have h : j*(expect ρ B/j)=expect ρ B := by field_simp
  have hexpand :
      - j*(a*(expect ρ B/j)^2+b) + j*a*(r-expect ρ B/j)^2 =
        j*(a*r^2-b) - 2*a*r*(j*(expect ρ B/j)) := by ring
  rw [h] at hexpand
  linarith only [hexpand]
#print axioms spectral_line_identity

private theorem spectral_hermitian {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (j a b z r : ℝ) : (spectralLine A B j a b z r).IsHermitian := by
  let C := A-z • (1 : Matrix d d ℂ)
  have hC : C.IsHermitian := hA.sub ((Matrix.isHermitian_one : (1 : Matrix d d ℂ).IsHermitian).smul_real z)
  have hCC : (C*C).IsHermitian := by
    change (C*C)ᴴ = C*C
    rw [conjTranspose_mul, hC.eq]
  exact (hCC.sub (hB.smul_real _)).add
    ((Matrix.isHermitian_one : (1 : Matrix d d ℂ).IsHermitian).smul_real _)

-- ZH 在 j>0、a≥0 及 A、B 厄米的条件下，所有真实态的归一方差仿射下界，等价于所有实中心谱矩阵均正半定。这个结论不预设极值曲线凸性。
theorem affine_iff_spectral {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {j a b : ℝ} (hj : 0 < j) (ha : 0 ≤ a) :
    (∀ ρ : MState d, a*(expect ρ B/j)^2+b ≤ varianceZ ρ A / j) ↔
      (∀ z r : ℝ, (spectralLine A B j a b z r).PosSemidef) := by
  constructor
  · intro lower z r
    apply (psd_iff_nonnegative_expectation (spectral_hermitian hA hB j a b z r)).2
    intro ρ
    rw [spectral_line_identity ρ A B hj.ne' a b z r]
    have hl := (le_div_iff₀ hj).1 (lower ρ)
    have hs := mul_nonneg (mul_nonneg hj.le ha) (sq_nonneg (r-expect ρ B/j))
    linarith only [hl, hs, sq_nonneg (z-expect ρ A)]
  · intro cert ρ
    have h := (psd_iff_nonnegative_expectation
      (spectral_hermitian hA hB j a b (expect ρ A) (expect ρ B/j))).1
        (cert (expect ρ A) (expect ρ B/j)) ρ
    rw [spectral_line_identity ρ A B hj.ne' a b] at h
    apply (le_div_iff₀ hj).2
    linarith only [h]
#print axioms affine_iff_spectral

-- ZH 若所有态的一阶矩中心都在指定矩形内，则仿射方差下界等价于该整个矩形上的谱矩阵正半定。
theorem affine_iff_spectral_rectangle {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {j a b : ℝ} (hj : 0 < j) (ha : 0 ≤ a) (z0 z1 r0 r1 : ℝ)
    (centers : ∀ ρ : MState d, z0 ≤ expect ρ A ∧ expect ρ A ≤ z1 ∧
      r0 ≤ expect ρ B/j ∧ expect ρ B/j ≤ r1) :
    (∀ ρ : MState d, a*(expect ρ B/j)^2+b ≤ varianceZ ρ A / j) ↔
      (∀ z r : ℝ, z0 ≤ z → z ≤ z1 → r0 ≤ r → r ≤ r1 → (spectralLine A B j a b z r).PosSemidef) := by
  constructor
  · intro hl z r _ _ _ _
    exact (affine_iff_spectral hA hB hj ha).1 hl z r
  · intro hr ρ
    obtain ⟨hz0, hz1, hr0, hr1⟩ := centers ρ
    have hp := hr (expect ρ A) (expect ρ B/j) hz0 hz1 hr0 hr1
    have he := (psd_iff_nonnegative_expectation
      (spectral_hermitian hA hB j a b (expect ρ A) (expect ρ B/j))).1 hp ρ
    rw [spectral_line_identity ρ A B hj.ne' a b] at he
    apply (le_div_iff₀ hj).2
    linarith only [he]
#print axioms affine_iff_spectral_rectangle

end Spectral

section Asymptotics

open Filter
open scoped Topology

-- ZH 仅有 F 在单位区间凸且单调不足以推出 u↦F(√u) 凸；线性函数 F(x)=x 已给出逻辑反例。
theorem square_root_composition_not_automatic :
    UnitConvex (fun x : ℝ => x) ∧ UnitMonotone (fun x : ℝ => x) ∧
      ¬ UnitConvex (fun x : ℝ => Real.sqrt x) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl, fun _ _ _ h _ => h, ?_⟩
  intro h
  have hb := h (1/4) (3/4) 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hroot : Real.sqrt (4:ℝ)=2 := by
    rw [← show (2:ℝ)^2=4 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hroot] at hb
#print axioms square_root_composition_not_automatic

/-! The next identities give the finite-size shifts exactly for arrays of L
identical moments with canceling longitudinal means. A separate construction
must realize those sign-reversed moments with physical states. -/

-- ZH 当重复 L 个自旋长度 j 的相同块、横向均值对齐且纵向均值相抵时，式（22）的根号输入恰为 t 加一项 1/(L−1) 偏移。
theorem repeated_argument22 {j L s t : ℝ} (hj : 0 < j) (hL : 1 < L) :
    ((L*s+L*(L-1)*j^2*t) - (L*j)*(j+1))/((L*j)*(L*j-j)) =
      t+(s-j*(j+1))/(j^2*(L-1)) := by
  have hL0 : L ≠ 0 := by linarith
  have hL1 : L-1 ≠ 0 := by linarith
  have hprod : L*j-j ≠ 0 := by
    have h : 0 < j*(L-1) := mul_pos hj (by linarith)
    nlinarith only [h]
  field_simp [hj.ne', hL0, hL1, hprod]
  ring
#print axioms repeated_argument22

-- ZH 同一重复分块构造中，式（23）的根号输入恰为 t 加一项 1/L 偏移。
theorem repeated_argument23 {j L s t R : ℝ} (hj : 0 < j) (hL : 0 < L) :
    ((L*s+L*(L-1)*j^2*t) - L*R)/(L*j)^2 =
      t+(s-j^2*t-R)/(j^2*L) := by
  field_simp [hj.ne', hL.ne']
  ring
#print axioms repeated_argument23

/-- The sign reversal keeps transverse moments fixed; it reverses only the
longitudinal mean. The following proofs are at the moment-model level. -/
def reverseZ (b : Block ℝ) : Block ℝ := { b with z := -b.z }

def balancedBlocks (q : Nat) (b : Block ℝ) : List (Block ℝ) :=
  List.replicate q b ++ List.replicate q (reverseZ b)

-- ZH 两种纵向符号的等数重复消去总纵向均值，保持实际块内方差，横向交叉项给出重复数乘重复数减一。
theorem balanced_moments (q : Nat) (b : Block ℝ) :
    (sizes (balancedBlocks q b)).sum = (2*q)*b.n ∧
    (productOutcome (balancedBlocks q b)).s = (2*(q:ℝ))*b.s+(2*(q:ℝ))*(2*(q:ℝ)-1)*b.j^2*b.t ∧
    (productOutcome (balancedBlocks q b)).z = 0 ∧
    (productOutcome (balancedBlocks q b)).v = (2*(q:ℝ))*b.v := by
  have hx : sumX (balancedBlocks q b) = 2*(q:ℝ)*b.j*b.x := by
    simp only [sumX, balancedBlocks, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul]
    change (q:ℝ)*(b.j*b.x)+(q:ℝ)*(b.j*b.x) = _
    ring
  have hy : sumY (balancedBlocks q b) = 2*(q:ℝ)*b.j*b.y := by
    simp only [sumY, balancedBlocks, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul]
    change (q:ℝ)*(b.j*b.y)+(q:ℝ)*(b.j*b.y) = _
    ring
  have ht : tvSum (balancedBlocks q b) = 2*(q:ℝ)*b.tv := by
    simp only [tvSum, balancedBlocks, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul]
    change (q:ℝ)*b.tv+(q:ℝ)*b.tv = _
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sizes, balancedBlocks, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul]
    change q*b.n+q*b.n=(2*q)*b.n
    ring
  · change transverse (balancedBlocks q b) = _
    rw [transverse, hx, hy, ht]
    unfold Block.tv Block.t
    ring
  · change totalZ (balancedBlocks q b) = 0
    simp only [totalZ, balancedBlocks, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul]
    change (q:ℝ)*b.z+(q:ℝ)*(-b.z)=0
    ring
  · rw [variance_product]
    simp only [totalV, balancedBlocks, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul]
    change (q:ℝ)*(b.z2-b.z^2)+(q:ℝ)*(b.z2-(-b.z)^2) = (2*(q:ℝ))*(b.z2-b.z^2)
    ring
#print axioms balanced_moments

-- ZH 只翻转纵向均值保留块宽、横向均值与合法矩条件。
theorem reverseZ_conditions {k : Nat} {b : Block ℝ} (h : BlockConditions k b) :
    BlockConditions k (reverseZ b) := by
  refine ⟨h.pos, h.cap, h.bloch, h.casimir, h.parity, ?_⟩
  change 0 ≤ b.z2-(-b.z)^2
  have hv : 0 ≤ b.z2-b.z^2 := h.variance
  nlinarith only [hv]
#print axioms reverseZ_conditions

-- ZH 对有正反纵向符号的任意合法块，等数重复构成相同局域条件下的纯分块矩分量。
theorem balanced_produced {k : Nat} {L : Block ℝ → Prop} (q : Nat) (b : Block ℝ)
    (hs : b.n=k) (h : BlockConditions k b) (hl : L b) (hr : L (reverseZ b)) :
    Produced L ((2*q)*k) k (productOutcome (balancedBlocks q b)) := by
  refine Produced.tensor _ ((balanced_moments q b).1.trans (by rw [hs])) ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [(List.mem_replicate.mp hx).2]; exact h
    · rw [(List.mem_replicate.mp hx).2]; exact reverseZ_conditions h
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [(List.mem_replicate.mp hx).2]; exact hl
    · rw [(List.mem_replicate.mp hx).2]; exact hr
#print axioms balanced_produced

private theorem multiple_xBound {k : Nat} (hk : 0 < k) (q : Nat) :
    xBound (q*k) k = (q:ℝ)*(rBound k : ℝ) := by
  unfold xBound x4 rBound
  rw [Nat.mul_div_cancel q hk, Nat.mul_mod_left]
  have e : r4 0 = 0 := rfl
  rw [e, add_zero]
  push_cast
  ring

private theorem balanced_J {k : Nat} (q : Nat) (b : Block ℝ) (hs : b.n=k) :
    (spinLength ((2*q)*k) : ℝ) = (2*(q:ℝ))*b.j := by
  change ((((2*q)*k : Nat) : ℝ)/2) = (2*(q:ℝ))*((b.n:ℝ)/2)
  push_cast
  rw [hs]
  ring

-- ZH 偶数个相同尺寸的平衡块阵列，在两条印刷式的开根前都有显式偏移，分别随 2q−1 与 2q 的倒数衰减。
theorem balanced_radicands {k q : Nat} (hk : 0 < k) (hq : 0 < q) (b : Block ℝ) (hs : b.n=k) :
    u22 ((2*q)*k) k (productOutcome (balancedBlocks q b)).s =
        b.t + (b.s-b.j*(b.j+1))/(b.j^2*(2*(q:ℝ)-1)) ∧
    u23 ((2*q)*k) k (productOutcome (balancedBlocks q b)).s =
        b.t + (b.s-b.j^2*b.t-(rBound k : ℝ))/(b.j^2*(2*(q:ℝ))) := by
  have hj : 0 < b.j := by
    change 0 < (b.n:ℝ)/2
    have hpos : 0 < b.n := by omega
    positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hq2 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hL : (1:ℝ) < 2*(q:ℝ) := by linarith
  have hJ := balanced_J q b hs
  have hK : (spinLength k : ℝ) = b.j := by
    change (k:ℝ)/2 = (b.n:ℝ)/2
    rw [hs]
  have hS := (balanced_moments q b).2.1
  constructor
  · unfold u22
    rw [hJ, hK, hS]
    exact repeated_argument22 hj hL
  · unfold u23
    rw [hJ, hS, multiple_xBound hk]
    push_cast
    exact repeated_argument23 hj (by linarith)
#print axioms balanced_radicands

-- ZH 任意有限常数 d 的倒数阶偏移 t+d/q，在 q 趋于正无穷时趋于 t。系数可以为负。
theorem finite_shift_limit (t d : ℝ) :
    Tendsto (fun q : ℝ => t+d/q) atTop (𝓝 t) := by
  have ht : Tendsto (fun _ : ℝ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hd : Tendsto (fun _ : ℝ => d) atTop (𝓝 d) := tendsto_const_nhds
  have h := ht.add (hd.mul tendsto_inv_atTop_zero)
  simpa [div_eq_mul_inv] using h
#print axioms finite_shift_limit

-- ZH 两种开根前输入随重复块数趋于无穷都收敛到单块归一横向均值平方 t。
theorem balanced_limits {k : Nat} (hk : 0 < k) (b : Block ℝ) (hs : b.n=k) :
    Tendsto (fun q : Nat => u22 ((2*(q+1))*k) k (productOutcome (balancedBlocks (q+1) b)).s) atTop (𝓝 b.t) ∧
    Tendsto (fun q : Nat => u23 ((2*(q+1))*k) k (productOutcome (balancedBlocks (q+1) b)).s) atTop (𝓝 b.t) := by
  have htop22 : Tendsto (fun q : Nat => 2*((q+1 : Nat):ℝ)-1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun q : Nat => (q:ℝ)) _ tendsto_natCast_atTop_atTop
    intro q
    push_cast
    have h := Nat.cast_nonneg (α := ℝ) q
    linarith
  have htop23 : Tendsto (fun q : Nat => 2*((q+1 : Nat):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun q : Nat => (q:ℝ)) _ tendsto_natCast_atTop_atTop
    intro q
    push_cast
    have h := Nat.cast_nonneg (α := ℝ) q
    linarith
  constructor
  · have hl := (finite_shift_limit b.t ((b.s-b.j*(b.j+1))/b.j^2)).comp htop22
    convert hl using 1
    funext q
    rw [(balanced_radicands hk (Nat.succ_pos q) b hs).1]
    simp only [Function.comp_apply, div_div]
  · have hl := (finite_shift_limit b.t ((b.s-b.j^2*b.t-(rBound k : ℝ))/b.j^2)).comp htop23
    convert hl using 1
    funext q
    rw [(balanced_radicands hk (Nat.succ_pos q) b hs).2]
    simp only [Function.comp_apply, div_div]
#print axioms balanced_limits

-- ZH 若真实重复混态的非负根号序列逼近凸组合 T，且原式对足够大数组均成立，则在 G 连续处推出该对点的 Jensen 不等式。
theorem jensen_from_witness_limit {g : ℝ → ℝ} {x y a b : ℝ} {u : ℕ → ℝ}
    (hc : ContinuousAt g (a*x+b*y)) (hu : Tendsto u atTop (𝓝 (a*x+b*y)))
    (hbound : ∀ᶠ q in atTop, g (u q) ≤ a*g x+b*g y) :
    g (a*x+b*y) ≤ a*g x+b*g y :=
  le_of_tendsto (hc.tendsto.comp hu) hbound
#print axioms jensen_from_witness_limit

def selectedArgument (eq23 : Bool) (N k : Nat) (S : ℝ) : ℝ :=
  if eq23 then u23 N k S else u22 N k S

private theorem selected_affine (eq23 : Bool) (N k : Nat) (a b p q : ℝ) (hn : a+b=1) :
    selectedArgument eq23 N k (a*p+b*q) =
      a*selectedArgument eq23 N k p+b*selectedArgument eq23 N k q := by
  have hb : b=1-a := by linarith
  subst b
  cases eq23 <;> simp [selectedArgument, u22, u23, div_eq_mul_inv] <;> ring

/-- This is a necessary condition for exact mixed-state bounds. `attain`
asks for actual size-k attaining moments and their balanced counterparts in
the same local predicate, not for Jensen or a pointwise lower bound. -/
theorem necessary_convexity (eq23 : Bool) {k : Nat} {G : ℝ → ℝ} {L : Block ℝ → Prop}
    (hk : 0 < k) (continuous : ContinuousOn G (Set.Ioo 0 1))
    (attain : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ b : Block ℝ,
      b.n=k ∧ BlockConditions k b ∧ L b ∧ L (reverseZ b) ∧ b.t=t ∧ b.v=b.j*G t)
    (original : ∀ N : Nat, k < N → ∀ p : Outcome ℝ, Produced L N k p →
      0 ≤ selectedArgument eq23 N k p.s →
        (spinLength N : ℝ)*G (selectedArgument eq23 N k p.s) ≤ p.v) : UnitConvex G := by
  intro a b x y ha hb hn hx0 hx1 hy0 hy1
  by_cases hza : a=0
  · have hb1 : b=1 := by linarith
    simp [hza, hb1]
  by_cases hzb : b=0
  · have ha1 : a=1 := by linarith
    simp [hzb, ha1]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hza)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hzb)
  let t := a*x+b*y
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    linarith only [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb, hn]
  by_cases end0 : t=0
  · have hx : x=0 := by
      by_contra hnx
      have hp := mul_pos hap (lt_of_le_of_ne hx0 (Ne.symm hnx))
      have hl := mul_nonneg hb hy0
      dsimp [t] at end0
      linarith only [hp, hl, end0]
    have hy : y=0 := by
      by_contra hny
      have hp := mul_pos hbp (lt_of_le_of_ne hy0 (Ne.symm hny))
      have hl := mul_nonneg ha hx0
      dsimp [t] at end0
      linarith only [hp, hl, end0]
    change G t ≤ a*G x+b*G y
    rw [end0, hx, hy, ← add_mul, hn, one_mul]
  by_cases end1 : t=1
  · have hsum : a*(1-x)+b*(1-y)=0 := by dsimp [t] at end1; linarith only [hn, end1]
    have hx : x=1 := by
      by_contra hex
      have p := mul_pos hap (sub_pos.mpr (lt_of_le_of_ne hx1 hex))
      have q := mul_nonneg hb (sub_nonneg.mpr hy1)
      linarith only [p,q,hsum]
    have hy : y=1 := by
      by_contra hey
      have p := mul_pos hbp (sub_pos.mpr (lt_of_le_of_ne hy1 hey))
      have q := mul_nonneg ha (sub_nonneg.mpr hx1)
      linarith only [p,q,hsum]
    change G t ≤ a*G x+b*G y
    rw [end1, hx, hy, ← add_mul, hn, one_mul]
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm end0)
  have htlt : t < 1 := lt_of_le_of_ne ht1 end1
  have hcont : ContinuousAt G t := (isOpen_Ioo.continuousOn_iff).1 continuous ⟨htpos, htlt⟩
  obtain ⟨l, hln, hl, hll, hlr, hlt, hlv⟩ := attain x hx0 hx1
  obtain ⟨r, hrn, hr, hrl, hrr, hrt, hrv⟩ := attain y hy0 hy1
  let left := fun q : Nat => productOutcome (balancedBlocks (q+1) l)
  let right := fun q : Nat => productOutcome (balancedBlocks (q+1) r)
  let mixed := fun q => weightedOutcome a b (left q) (right q)
  let N := fun q : Nat => (2*(q+1))*k
  let u := fun q => selectedArgument eq23 (N q) k (mixed q).s
  have hleft : Tendsto (fun q => selectedArgument eq23 (N q) k (left q).s) atTop (𝓝 x) := by
    cases eq23 <;> simp only [selectedArgument, Bool.false_eq_true, ite_false, ite_true, N, left]
    · simpa only [hlt] using (balanced_limits hk l hln).1
    · simpa only [hlt] using (balanced_limits hk l hln).2
  have hright : Tendsto (fun q => selectedArgument eq23 (N q) k (right q).s) atTop (𝓝 y) := by
    cases eq23 <;> simp only [selectedArgument, Bool.false_eq_true, ite_false, ite_true, N, right]
    · simpa only [hrt] using (balanced_limits hk r hrn).1
    · simpa only [hrt] using (balanced_limits hk r hrn).2
  have hu : Tendsto u atTop (𝓝 t) := by
    have hl' : Tendsto (fun q => a*selectedArgument eq23 (N q) k (left q).s) atTop (𝓝 (a*x)) :=
      tendsto_const_nhds.mul hleft
    have hr' : Tendsto (fun q => b*selectedArgument eq23 (N q) k (right q).s) atTop (𝓝 (b*y)) :=
      tendsto_const_nhds.mul hright
    convert hl'.add hr' using 1
    funext q
    change selectedArgument eq23 (N q) k (a*(left q).s+b*(right q).s) = _
    exact selected_affine eq23 (N q) k a b (left q).s (right q).s hn
  have hbound : ∀ᶠ q in atTop, G (u q) ≤ a*G x+b*G y := by
    filter_upwards [hu.eventually_const_le htpos] with q hq
    have hNk : k < N q := by
      have hlarge := Nat.mul_le_mul_right k (show 2 ≤ 2*(q+1) by omega)
      dsimp [N]
      omega
    have hL := balanced_produced (q+1) l hln hl hll hlr
    have hR := balanced_produced (q+1) r hrn hr hrl hrr
    have hp : Produced L (N q) k (mixed q) := Produced.mix ha hb hn hL hR
    have e := original (N q) hNk (mixed q) hp hq
    have ldata := (balanced_moments (q+1) l).2.2
    have rdata := (balanced_moments (q+1) r).2.2
    have jL : (spinLength (N q) : ℝ) = (2*((q+1 : Nat):ℝ))*l.j := balanced_J (q+1) l hln
    have jR : (spinLength (N q) : ℝ) = (2*((q+1 : Nat):ℝ))*r.j := balanced_J (q+1) r hrn
    have eV : (mixed q).v = (spinLength (N q) : ℝ)*(a*G x+b*G y) := by
      change (weightedOutcome a b (productOutcome (balancedBlocks (q+1) l))
        (productOutcome (balancedBlocks (q+1) r))).v = _
      rw [variance_mixture a b _ _ hn, ldata.1, rdata.1, ldata.2, rdata.2, hlv, hrv]
      have hLl : (2*((q+1 : Nat):ℝ))*(l.j*G x) = (spinLength (N q) : ℝ)*G x := by rw [jL]; ring
      have hRr : (2*((q+1 : Nat):ℝ))*(r.j*G y) = (spinLength (N q) : ℝ)*G y := by rw [jR]; ring
      rw [hLl, hRr]
      ring
    rw [eV] at e
    have hJ : 0 < (spinLength (N q) : ℝ) := by
      change 0 < (N q : ℝ)/2
      have hN : 0 < N q := Nat.lt_trans hk hNk
      positivity
    exact le_of_mul_le_mul_left e hJ
  exact jensen_from_witness_limit hcont hu hbound
#print axioms necessary_convexity

end Asymptotics

end Quensen.Extreme
