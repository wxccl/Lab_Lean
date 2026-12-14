import PhysicalDicke
import OriginalSpin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

noncomputable section

namespace Physical.DickeBasis

open Matrix
open scoped Matrix BigOperators ComplexOrder

-- ZH：递归基标签的第 i 个二能级取值，与函数计算基的坐标完全一致。
theorem bitAt_eq_basisEquiv (n : ℕ) (i : Fin n) (p : Basis n) :
    bitAt n i p = basisEquiv n p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rcases p with ⟨b, p⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact ih i p

-- ZH：计算基标签 p 的负模式站点集合。
def negativeSites {n : ℕ} (p : Basis n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => bitAt n i p = 0)

-- ZH：站点集合的基数等于递归定义的负模式计数。
theorem negativeSites_card {n : ℕ} (p : Basis n) : (negativeSites p).card = negativeCount n p := by
  induction n with
  | zero => simp [negativeSites, negativeCount]
  | succ n ih =>
      rcases p with ⟨b, p⟩
      simp only [negativeSites, Fin.card_filter_univ_succ']
      change (if b = 0 then 1 else 0) + (negativeSites p).card =
        (if b = 0 then 1 else 0) + negativeCount n p
      rw [ih]

-- ZH：任一站点不取负模式时就取正模式。
private theorem one_of_ne_zero (b : Fin 2) (h : b ≠ 0) : b = 1 := by
  fin_cases b <;> simp_all

-- ZH：基标签与其负模式站点集合一一对应。
def negativeSitesEquiv (n : ℕ) : Basis n ≃ Finset (Fin n) where
  toFun := negativeSites
  invFun := fun s => (basisEquiv n).symm (fun i => if i ∈ s then 0 else 1)
  left_inv p := by
    apply (basisEquiv n).injective
    simp only [Equiv.apply_symm_apply]
    funext i
    simp only [negativeSites, Finset.mem_filter, Finset.mem_univ, true_and, bitAt_eq_basisEquiv]
    split
    · rename_i h
      exact h.symm
    · rename_i h
      exact (one_of_ne_zero _ h).symm
  right_inv s := by
    ext i
    simp only [negativeSites, Finset.mem_filter, Finset.mem_univ, true_and, bitAt_eq_basisEquiv,
      Equiv.apply_symm_apply]
    by_cases h : i ∈ s <;> simp [h]

-- ZH：固定负模式数 w 的计算基层。
def layer (n w : ℕ) : Finset (Basis n) :=
  Finset.univ.filter (fun p => negativeCount n p = w)

-- ZH：属于第 w 层当且仅当负模式计数等于 w。
@[simp] theorem mem_layer {n w : ℕ} {p : Basis n} :
    p ∈ layer n w ↔ negativeCount n p = w := by simp [layer]

-- ZH：恰有 w 个负模式的基标签数为二项式系数 C(n,w)，包括空层与真空边界。
theorem layer_card (n w : ℕ) : (layer n w).card = n.choose w := by
  let e := (negativeSitesEquiv n).subtypeEquiv
    (p := fun p => p ∈ layer n w) (q := fun s => s ∈ (Finset.univ : Finset (Fin n)).powersetCard w)
    (fun p => by
      simp only [mem_layer, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      change negativeCount n p = w ↔ (negativeSites p).card = w
      rw [negativeSites_card])
  have h := Fintype.card_congr e
  simpa only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using h

-- ZH：计算基中翻转指定站点的两个模式。
def flip {n : ℕ} (p : Basis n) (i : Fin n) : Basis n :=
  changeBit (Equiv.swap 0 1) n i p

-- ZH：同一站点翻转两次恢复原计算基标签。
theorem flip_flip {n : ℕ} (p : Basis n) (i : Fin n) : flip (flip p i) i = p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rcases p with ⟨b, p⟩
      cases i using Fin.cases with
      | zero =>
          change (Equiv.swap (0 : Fin 2) 1 (Equiv.swap 0 1 b), p) = (b, p)
          rw [Equiv.swap_apply_self]
      | succ i =>
          change (b, flip (flip p i) i) = (b, p)
          rw [ih]

-- ZH：翻转使计数加一恰在该站原为正模式时发生。
theorem flip_up_iff {n : ℕ} (p : Basis n) (i : Fin n) :
    negativeCount n (flip p i) = negativeCount n p + 1 ↔ bitAt n i p ≠ 0 := by
  have h := negativeCount_flip n i p
  change (negativeCount n (flip p i) : ℤ) = _ at h
  by_cases hi : bitAt n i p = 0 <;> simp [hi] at h ⊢ <;> omega

-- ZH：翻转使计数减一恰在该站原为负模式时发生。
theorem flip_down_iff {n : ℕ} (p : Basis n) (i : Fin n) :
    negativeCount n (flip p i) + 1 = negativeCount n p ↔ bitAt n i p = 0 := by
  have h := negativeCount_flip n i p
  change (negativeCount n (flip p i) : ℤ) = _ at h
  by_cases hi : bitAt n i p = 0
  · simp [hi] at h ⊢
    omega
  · simp [hi] at h ⊢
    omega

-- ZH：负模式数 w 的每个基矢恰有 n−w 个可向 w+1 层翻转的站点。
theorem flip_up_card {n : ℕ} (p : Basis n) :
    (Finset.univ.filter fun i => negativeCount n (flip p i) = negativeCount n p + 1).card =
      n - negativeCount n p := by
  simp_rw [flip_up_iff]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => bitAt n i p = 0)
  change (negativeSites p).card + (Finset.univ.filter fun i => bitAt n i p ≠ 0).card =
    (Finset.univ : Finset (Fin n)).card at h
  rw [negativeSites_card, Finset.card_univ, Fintype.card_fin] at h
  omega

-- ZH：负模式数 w 的每个基矢恰有 w 个可向 w−1 层翻转的站点。
theorem flip_down_card {n : ℕ} (p : Basis n) :
    (Finset.univ.filter fun i => negativeCount n (flip p i) + 1 = negativeCount n p).card =
      negativeCount n p := by
  simp_rw [flip_down_iff]
  exact negativeSites_card p

-- ZH：两倍 Jₓ 作用于任意全空间振幅时，对所有单站点翻转后的振幅求和。
theorem twiceJ_x_mulVec {n : ℕ} (v : Basis n → ℂ) (p : Basis n) :
    (twiceJ .x n *ᵥ v) p = ∑ i : Fin n, v (flip p i) := by
  rw [twiceJ_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
  simp [onSite_mulVec, axisPerm, axisCoeff, flip]

-- ZH：从标签 p 单站点翻往固定目标层 w 的次数，只可能是上行或下行对应次数。
theorem flip_layer_card {n : ℕ} (p : Basis n) (w : ℕ) :
    (Finset.univ.filter fun i => negativeCount n (flip p i) = w).card =
      if negativeCount n p + 1 = w then n - negativeCount n p
      else if w + 1 = negativeCount n p then negativeCount n p else 0 := by
  by_cases hUp : negativeCount n p + 1 = w
  · subst w
    simpa only [ite_true] using flip_up_card p
  · rw [ite_eq_right hUp]
    by_cases hDown : w + 1 = negativeCount n p
    · rw [ite_eq_left hDown, ← flip_down_card p]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [ite_eq_right hDown, ← Finset.card_empty]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hi
      have h := negativeCount_flip n i p
      change (negativeCount n (flip p i) : ℤ) = _ at h
      rw [hi] at h
      by_cases hbit : bitAt n i p = 0 <;> simp [hbit] at h <;> omega

-- ZH：Dicke 归一化振幅的分母是该层基数的平方根。
theorem dicke_apply_choose {n w : ℕ} (hw : w ≤ n) (p : Basis n) :
    dicke n w hw p = if p ∈ layer n w then (1 : ℂ) / (Real.sqrt (n.choose w) : ℂ) else 0 := by
  have hMass : (∑ q : Basis n, ‖(if negativeCount n q = w then (1 : ℂ) else 0)‖ ^ 2) =
      (n.choose w : ℝ) := by
    calc
      _ = ∑ q : Basis n, if negativeCount n q = w then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : negativeCount n q = w <;> simp [hq]
      _ = ∑ _q ∈ layer n w, (1 : ℝ) := by rw [layer, Finset.sum_filter]
      _ = _ := by simp [layer_card]
  unfold dicke Ket.normalize
  change (if negativeCount n p = w then (1 : ℂ) else 0) /
      (Real.sqrt (∑ q : Basis n, ‖(if negativeCount n q = w then (1 : ℂ) else 0)‖ ^ 2) : ℂ) = _
  rw [hMass]
  by_cases hp : negativeCount n p = w <;> simp [hp]

-- ZH：两倍 Jₓ 作用于 Dicke 旋量后，振幅是通往其磁化层的翻转次数除以归一化分母。
theorem twiceJ_dicke_apply {n w : ℕ} (hw : w ≤ n) (p : Basis n) :
    (twiceJ .x n *ᵥ (fun q => dicke n w hw q)) p =
      ((if negativeCount n p + 1 = w then n - negativeCount n p
        else if w + 1 = negativeCount n p then negativeCount n p else 0 : ℕ) : ℂ) /
        (Real.sqrt (n.choose w) : ℂ) := by
  rw [twiceJ_x_mulVec]
  simp_rw [dicke_apply_choose hw, mem_layer]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    flip_layer_card]

-- ZH：负模式计数不超过粒子数。
theorem negativeCount_le {n : ℕ} (p : Basis n) : negativeCount n p ≤ n := by
  rw [← negativeSites_card p]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

-- ZH：OriginalSpin 的磁化基索引从负到正，故索引是计算基标签的正模式数。
def spinIndex {n : ℕ} (p : Basis n) : Fin (n + 1) :=
  ⟨n - negativeCount n p, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

-- ZH：W 的第 i 列是具有 n−i 个负模式的归一化 Dicke 旋量。
def W (n : ℕ) : Matrix (Basis n) (Fin (n + 1)) ℂ := Matrix.of fun p i =>
  dicke n (n - i.val) (Nat.sub_le _ _) p

-- ZH：W 每个计算基行只有相应的磁化列非零，该元为层基数平方根的倒数。
theorem W_apply (n : ℕ) (p : Basis n) (i : Fin (n + 1)) :
    W n p i = if i = spinIndex p then (1 : ℂ) / (Real.sqrt (n.choose (negativeCount n p)) : ℂ)
      else 0 := by
  rw [W, Matrix.of_apply, dicke_apply_choose]
  by_cases hi : i = spinIndex p
  · subst i
    have h : n - (spinIndex p).val = negativeCount n p := by
      have hp := negativeCount_le p
      change n - (n - negativeCount n p) = negativeCount n p
      omega
    simp [h]
  · have hNot : negativeCount n p ≠ n - i.val := by
      intro h
      apply hi
      apply Fin.ext
      have hil : i.val ≤ n := by omega
      change i.val = n - negativeCount n p
      omega
    simp [hi, hNot]

-- ZH：归一 Dicke 列两两正交，W 是从不可约自旋基到真实计算基的等距嵌入。
theorem W_isometry (n : ℕ) : (W n)ᴴ * W n = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    let ψ := dicke n (n - i.val) (Nat.sub_le _ _)
    have hnorm := congrArg Complex.ofReal ψ.normalized
    simpa only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one,
      Matrix.conjTranspose_apply, W, Matrix.of_apply, starRingEnd_apply, ψ] using hnorm
  · rw [Matrix.mul_apply, Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero
    intro p _
    simp only [Matrix.conjTranspose_apply, W_apply]
    by_cases hp : i = spinIndex p
    · have hq : j ≠ spinIndex p := fun he => h (hp.trans he.symm)
      simp [hp, hq]
    · simp [hp]

-- ZH：物理 J_z 与不可约矩阵 Z 经 Dicke 等距映射精确交织。
theorem W_intertwines_Z (n : ℕ) : J .z n * W n = W n * OriginalSpin.Z n := by
  rw [J_z_eq_diagonal, OriginalSpin.Z]
  ext p i
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, W_apply]
  by_cases hi : i = spinIndex p
  · subst i
    have hp := negativeCount_le p
    have h : magnetization p = OriginalSpin.magnetic n (spinIndex p) := by
      change ((n : ℝ) - 2 * (negativeCount n p : ℝ)) / 2 =
        ((n - negativeCount n p : ℕ) : ℝ) - (n : ℝ) / 2
      rw [Nat.cast_sub hp]
      ring
    simp [h, mul_comm]
  · simp [hi]

-- ZH：相邻层基数满足双向归一化所需的二项式平衡关系。
private theorem roots_balance {n w : ℕ} (h : w < n) :
    let a : ℝ := ((n - w : ℕ) : ℝ)
    let b : ℝ := ((w + 1 : ℕ) : ℝ)
    let c : ℝ := n.choose w
    let d : ℝ := n.choose (w + 1)
    a / Real.sqrt d = Real.sqrt (a * b) / Real.sqrt c ∧
      b / Real.sqrt c = Real.sqrt (a * b) / Real.sqrt d := by
  dsimp only
  let a : ℝ := ((n - w : ℕ) : ℝ)
  let b : ℝ := ((w + 1 : ℕ) : ℝ)
  let c : ℝ := n.choose w
  let d : ℝ := n.choose (w + 1)
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos h.le)
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hb : d * b = c * a := by
    simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq n w)
  have hab : 0 ≤ a * b := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  change a / Real.sqrt d = Real.sqrt (a * b) / Real.sqrt c ∧
    b / Real.sqrt c = Real.sqrt (a * b) / Real.sqrt d
  constructor
  · apply (sq_eq_sq₀ (by dsimp [a]; positivity) (by positivity)).1
    rw [div_pow, div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hd.le, Real.sq_sqrt hab]
    apply (div_eq_div_iff (ne_of_gt hd) (ne_of_gt hc)).2
    calc
      a ^ 2 * c = a * (c * a) := by ring
      _ = a * (d * b) := by rw [hb]
      _ = (a * b) * d := by ring
  · apply (sq_eq_sq₀ (by dsimp [b]; positivity) (by positivity)).1
    rw [div_pow, div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hd.le, Real.sq_sqrt hab]
    apply (div_eq_div_iff (ne_of_gt hc) (ne_of_gt hd)).2
    calc
      b ^ 2 * d = b * (d * b) := by ring
      _ = b * (c * a) := by rw [hb]
      _ = (a * b) * c := by ring

-- ZH：按负模式计数 r,w 标记时，两倍 Jₓ 的相邻矩阵元为相应翻转次数的几何平均。
private def twiceEdge (n r w : ℕ) : ℝ :=
  if r + 1 = w then Real.sqrt (((n - r : ℕ) : ℝ) * (r + 1))
  else if w + 1 = r then Real.sqrt (((n - w : ℕ) : ℝ) * (w + 1)) else 0

-- ZH：将翻转次数按归一化基数比例转换，得到标准相邻矩阵元。
private theorem normalize_edge (n r w : ℕ) (hr : r ≤ n) (hw : w ≤ n) :
    ((if r + 1 = w then n - r else if w + 1 = r then r else 0 : ℕ) : ℝ) /
      Real.sqrt (n.choose w) = twiceEdge n r w / Real.sqrt (n.choose r) := by
  by_cases hu : r + 1 = w
  · subst w
    simpa only [twiceEdge, ite_true, Nat.cast_add, Nat.cast_one] using (roots_balance (show r < n by omega)).1
  · by_cases hd : w + 1 = r
    · subst r
      simpa [twiceEdge, hu] using (roots_balance (show w < n by omega)).2
    · simp [twiceEdge, hu, hd]

-- ZH：按负模式数计的几何平均，与按正模式数索引的 OriginalSpin 相邻矩阵元相同。
private theorem original_twiceEdge (n r w : ℕ) (hr : r ≤ n) (hw : w ≤ n) :
    2 * OriginalSpin.entryX n ⟨n - r, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
      ⟨n - w, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ = twiceEdge n r w := by
  unfold OriginalSpin.entryX OriginalSpin.edge twiceEdge
  have hr' : (n - r : ℕ) + 1 = n - w ↔ w + 1 = r := by omega
  have hw' : (n - w : ℕ) + 1 = n - r ↔ r + 1 = w := by omega
  simp only [hr', hw']
  have hrCast : (n : ℝ) - ((n - r : ℕ) : ℝ) = r := by rw [Nat.cast_sub hr]; ring
  have hwCast : (n : ℝ) - ((n - w : ℕ) : ℝ) = w := by rw [Nat.cast_sub hw]; ring
  by_cases hu : r + 1 = w
  · have hd : w + 1 ≠ r := by omega
    subst w
    simp only [hd, ite_true, ite_false, hwCast]
    have hs : ((n - (r + 1) : ℕ) : ℝ) + 1 = ((n - r : ℕ) : ℝ) := by
      have h' : n - (r + 1) + 1 = n - r := by omega
      exact_mod_cast h'
    rw [hs, mul_comm ((r + 1 : ℕ) : ℝ), Nat.cast_add, Nat.cast_one]
    ring
  · by_cases hd : w + 1 = r
    · subst r
      simp only [hu, ite_true, ite_false, hrCast]
      have hs : ((n - (w + 1) : ℕ) : ℝ) + 1 = ((n - w : ℕ) : ℝ) := by
        have h' : n - (w + 1) + 1 = n - w := by omega
        exact_mod_cast h'
      rw [hs, mul_comm ((w + 1 : ℕ) : ℝ), Nat.cast_add, Nat.cast_one]
      ring
    · simp [hu, hd]

-- ZH：W 右乘任意自旋矩阵时，每行只读取等距映射确定的磁化索引行。
private theorem W_mul_apply (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : Basis n) (i : Fin (n + 1)) :
    (W n * A) p i = (1 : ℂ) / (Real.sqrt (n.choose (negativeCount n p)) : ℂ) * A (spinIndex p) i := by
  simp [Matrix.mul_apply, W_apply, ite_mul]

-- ZH：归一化后，真实两倍 Jₓ 与不可约自旋的两倍 X 具有完全相同的 Dicke 动作。
theorem W_intertwines_twiceX (n : ℕ) :
    twiceJ .x n * W n = W n * ((2 : ℂ) • OriginalSpin.X n) := by
  ext p i
  let r := negativeCount n p
  let w := n - i.val
  have hr : r ≤ n := negativeCount_le p
  have hw : w ≤ n := Nat.sub_le _ _
  have hi : (⟨n - w, Nat.lt_succ_of_le (Nat.sub_le n w)⟩ : Fin (n + 1)) = i := by
    apply Fin.ext
    have hil : i.val ≤ n := by omega
    change n - (n - i.val) = i.val
    omega
  change (twiceJ .x n *ᵥ (fun q => dicke n w hw q)) p =
    (W n * ((2 : ℂ) • OriginalSpin.X n)) p i
  rw [twiceJ_dicke_apply, W_mul_apply]
  change ((if r + 1 = w then n - r else if w + 1 = r then r else 0 : ℕ) : ℂ) /
      (Real.sqrt (n.choose w) : ℂ) =
    (1 : ℂ) / (Real.sqrt (n.choose r) : ℂ) * (2 * (OriginalSpin.entryX n (spinIndex p) i : ℂ))
  have he := original_twiceEdge n r w hr hw
  rw [hi] at he
  have he' : (2 : ℂ) * (OriginalSpin.entryX n (spinIndex p) i : ℂ) = (twiceEdge n r w : ℂ) := by
    exact_mod_cast he
  rw [he', one_div, mul_comm ((Real.sqrt (n.choose r) : ℂ)⁻¹), ← div_eq_mul_inv]
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using
    congrArg Complex.ofReal (normalize_edge n r w hr hw)

-- ZH：物理 Jₓ 与不可约矩阵 X 经同一个 Dicke 等距映射精确交织。
theorem W_intertwines_X (n : ℕ) : J .x n * W n = W n * OriginalSpin.X n := by
  rw [J, Matrix.smul_mul, W_intertwines_twiceX]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [Matrix.mul_smul, smul_smul]
  norm_num

-- ZH：归一 Dicke 基中的横向矩阵元正是标准不可约自旋 X 的矩阵元。
theorem W_compress_X (n : ℕ) : (W n)ᴴ * J .x n * W n = OriginalSpin.X n := by
  rw [Matrix.mul_assoc, W_intertwines_X, ← Matrix.mul_assoc, W_isometry, one_mul]

-- ZH：同一归一 Dicke 基中的纵向矩阵元正是标准不可约自旋 Z 的矩阵元。
theorem W_compress_Z (n : ℕ) : (W n)ᴴ * J .z n * W n = OriginalSpin.Z n := by
  rw [Matrix.mul_assoc, W_intertwines_Z, ← Matrix.mul_assoc, W_isometry, one_mul]

-- ZH：通过等距 W 嵌入任意不可约自旋密度矩阵，正半定性和单位迹都在真实比特空间中保持。
def liftState {n : ℕ} (ρ : OriginalSpin.SpinState n) : MState (Basis n) := by
  let m := W n * ρ.m * (W n)ᴴ
  have hp : m.PosSemidef := ρ.psd.mul_mul_conjTranspose_same (W n)
  let H : HermitianMat (Basis n) ℂ := ⟨m, show m ∈ selfAdjoint _ from hp.isHermitian⟩
  have ht : m.trace = 1 := by
    change (W n * ρ.m * (W n)ᴴ).trace = 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, W_isometry, one_mul, ρ.tr']
  refine ⟨H, HermitianMat.zero_le_iff.mpr hp, ?_⟩
  rw [HermitianMat.trace_eq_re_trace H]
  change m.trace.re = 1
  rw [ht, Complex.one_re]

-- ZH：嵌入保持任何由 W 交织的观测量的迹期望。
theorem liftState_expect {n : ℕ} (ρ : OriginalSpin.SpinState n)
    {A : Matrix (Basis n) (Basis n) ℂ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (h : A * W n = W n * B) : expect (liftState ρ) A = expect ρ B := by
  change (Matrix.trace (W n * ρ.m * (W n)ᴴ * A)).re = (Matrix.trace (ρ.m * B)).re
  congr 1
  rw [Matrix.trace_mul_comm _ A]
  rw [show A * (W n * ρ.m * (W n)ᴴ) = (A * W n) * ρ.m * (W n)ᴴ by
    simp only [Matrix.mul_assoc]]
  rw [h, Matrix.trace_mul_comm _ (W n)ᴴ, ← Matrix.mul_assoc (W n)ᴴ (W n * B) ρ.m,
    ← Matrix.mul_assoc (W n)ᴴ (W n) B, W_isometry, one_mul, Matrix.trace_mul_comm]

-- ZH：任意原函数自旋态可嵌入 n 个真实量子比特，并同时保留横向均值和纵向方差。
theorem liftState_spin_moments {n : ℕ} (ρ : OriginalSpin.SpinState n) :
    expect (liftState ρ) (J .x n) = OriginalSpin.xMean ρ ∧ V (liftState ρ) = OriginalSpin.zVar ρ := by
  have hZ := W_intertwines_Z n
  have hZsq : (J .z n * J .z n) * W n = W n * (OriginalSpin.Z n * OriginalSpin.Z n) := by
    rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc]
  refine ⟨liftState_expect ρ (W_intertwines_X n), ?_⟩
  unfold V OriginalSpin.zVar
  rw [liftState_expect ρ hZ, liftState_expect ρ hZsq]

#print axioms layer_card
#print axioms flip_up_card
#print axioms flip_down_card
#print axioms twiceJ_x_mulVec
#print axioms twiceJ_dicke_apply
#print axioms W_isometry
#print axioms W_intertwines_Z
#print axioms W_intertwines_X
#print axioms liftState_spin_moments

end Physical.DickeBasis
