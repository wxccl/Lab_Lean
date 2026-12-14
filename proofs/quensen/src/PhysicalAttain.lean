import PhysicalDicke
import Global

noncomputable section

namespace Physical

open Register Quensen.Extreme

-- ZH：选择两个中心磁化格之一；奇块由符号位选择 ±1/2，偶块的两个选择重合于零。
def centerWeight (n : ℕ) (neg : Bool) : ℕ := if neg then (n + 1) / 2 else n / 2

-- ZH：中心磁化的值，奇块为 ±1/2，偶块为零。
def centerValue (n : ℕ) (neg : Bool) : ℝ :=
  if neg then -(((n % 2 : ℕ) : ℝ) / 2) else ((n % 2 : ℕ) : ℝ) / 2

-- ZH：用于中心 Dicke 态的负模式数不超过块大小。
theorem centerWeight_le (n : ℕ) (neg : Bool) : centerWeight n neg ≤ n := by
  cases neg <;> simp [centerWeight] <;> omega

-- ZH：这两个负模式选择产生精确的中心磁化。
theorem centerValue_eq (n : ℕ) (neg : Bool) :
    ((n : ℝ) - 2 * (centerWeight n neg : ℝ)) / 2 = centerValue n neg := by
  have h : (n : ℤ) - 2 * (centerWeight n neg : ℤ) =
      if neg then -((n % 2 : ℕ) : ℤ) else ((n % 2 : ℕ) : ℤ) := by
    cases neg <;> simp [centerWeight] <;> omega
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  cases neg with
  | false =>
      simp only [Bool.false_eq_true, ite_false, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast] at hc
      change _ / 2 = ((n % 2 : ℕ) : ℝ) / 2
      rw [hc]
  | true =>
      simp only [ite_true, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_neg] at hc
      change _ / 2 = -(((n % 2 : ℕ) : ℝ) / 2)
      rw [hc]
      ring

-- ZH：两种中心磁化的平方都达到纵向奇偶下界。
theorem centerValue_sq (n : ℕ) (neg : Bool) :
    centerValue n neg ^ 2 = ((n % 2 : ℕ) : ℝ) / 4 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases neg <;> norm_num [centerValue, h]

-- ZH：构造真实非空量子块，块态为选定符号的中心 Dicke 密度矩阵。
def centralChunk (n : ℕ) (hn : 0 < n) (neg : Bool) : Chunk :=
  ⟨n, hn, MState.pure (dicke n (centerWeight n neg) (centerWeight_le n neg))⟩

-- ZH：中心 Dicke 块的横向均值均为零，纵向取确定中心值，横向二阶矩达到 R。
theorem centralChunk_moments (n : ℕ) (hn : 0 < n) (neg : Bool) :
    let b := centralChunk n hn neg
    mean b.sys .x = 0 ∧ mean b.sys .y = 0 ∧ mean b.sys .z = centerValue n neg ∧
      second b.sys .z = mean b.sys .z ^ 2 ∧ (dataQ b.sys).s = (rBound n : ℝ) := by
  let hw := centerWeight_le n neg
  let ρ := MState.pure (dicke n (centerWeight n neg) hw)
  have hz := dicke_z_moments hw
  have hEq := centerValue_eq n neg
  have hs := dicke_attains_R_of_center hw (by rw [hEq, centerValue_sq])
  have hx := dicke_transverse_zero hw .x (Or.inl rfl)
  have hy := dicke_transverse_zero hw .y (Or.inr rfl)
  change expect ρ (J .x n) = 0 ∧ expect ρ (J .y n) = 0 ∧ expect ρ (J .z n) = centerValue n neg ∧
    expect ρ (J .z n * J .z n) = expect ρ (J .z n) ^ 2 ∧
      expect ρ (J .x n * J .x n) + expect ρ (J .y n * J .y n) = (rBound n : ℝ)
  refine ⟨hx, hy, hz.1.trans hEq, ?_, ?_⟩
  · rw [hz.1, hz.2]
  · simpa only [S, expect_add] using hs

-- ZH：偶块保留尾块的符号，奇块令尾块取反。所得总磁化是合并块的中心磁化。
theorem centerValue_add (n m : ℕ) (neg : Bool) :
    centerValue n neg + centerValue m (if n % 2 = 0 then neg else !neg) =
      centerValue (n + m) neg := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      cases neg <;> norm_num [centerValue, Nat.add_mod n m 2, h, hm]

-- ZH：对任意非空块尺寸列表可选取真实 Dicke 块。合并后横向均值为零，纵向有确定的
-- 总中心磁化，横向二阶矩是逐块 R 的和。奇块符号依次相反。
theorem central_pack (ns : List ℕ) (hn : ∀ n ∈ ns, 0 < n) (neg : Bool) :
    ∃ bs : List Chunk, bs.map Chunk.n = ns ∧ mean (pack bs) .x = 0 ∧ mean (pack bs) .y = 0 ∧
      mean (pack bs) .z = centerValue ns.sum neg ∧
      second (pack bs) .z = mean (pack bs) .z ^ 2 ∧
      (dataQ (pack bs)).s = (ns.map (fun n => (rBound n : ℝ))).sum := by
  induction ns generalizing neg with
  | nil =>
      have hSecond (a : Axis) : second empty a = 0 := by
        change expect empty.ρ ((0 : Matrix empty.d empty.d ℂ) * 0) = 0
        rw [zero_mul, expect_zero]
      have hMean (a : Axis) : mean empty a = 0 := expect_zero _
      exact ⟨[], rfl, by simp [pack, hMean, hSecond, centerValue, dataQ]⟩
  | cons n ns ih =>
      let sign := if n % 2 = 0 then neg else !neg
      let b := centralChunk n (hn n List.mem_cons_self) neg
      obtain ⟨bs, hlen, hx, hy, hz, hv, hs⟩ := ih
        (fun m hm => hn m (List.mem_cons_of_mem _ hm)) sign
      obtain ⟨bx, by', bz, bv, bs'⟩ := centralChunk_moments n (hn n List.mem_cons_self) neg
      change mean b.sys .x = _ at bx
      change mean b.sys .y = _ at by'
      change mean b.sys .z = _ at bz
      change second b.sys .z = _ at bv
      change (dataQ b.sys).s = _ at bs'
      refine ⟨b :: bs, by simpa [b, centralChunk] using congrArg (n :: ·) hlen, ?_, ?_, ?_, ?_, ?_⟩
      · simp [pack, fuse_mean, bx, hx]
      · simp [pack, fuse_mean, by', hy]
      · simpa [pack, fuse_mean, bz, hz, sign] using centerValue_add n ns.sum neg
      · simp only [pack, fuse_second, fuse_mean, bv, hv]
        ring
      · have hbs : second b.sys .x + second b.sys .y = (rBound n : ℝ) := bs'
        have htail : second (pack bs) .x + second (pack bs) .y =
            (ns.map (fun n => (rBound n : ℝ))).sum := hs
        simp only [pack, dataQ, fuse_second, bx, by', hx, hy, mul_zero, add_zero,
          List.map_cons, List.sum_cons]
        linarith only [hbs, htail]

-- ZH：实数 R 的求和等于整数四倍 R 求和后再除四。
theorem sum_rBound (ns : List ℕ) :
    (ns.map (fun n => (rBound n : ℝ))).sum = ((((ns.map r4).sum : ℤ) : ℝ)) / 4 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.cast_add]
      change ((r4 n : ℤ) : ℝ) / 4 + ((ns.map r4).sum : ℤ) / 4 = _
      ring

-- ZH：商余尺寸的物理块张量积达到式 (24) 的 X，同时总纵向二阶矩取奇偶下界。
theorem packed_physical_attains {N k : ℕ} (hk : 0 < k) :
    ∃ ρ : MState (Basis N), KP k ρ ∧ S ρ = (xBound N k : ℝ) ∧
      expect ρ (J .z N * J .z N) = ((N % 2 : ℕ) : ℝ) / 4 := by
  obtain ⟨hsize, hcap, hR⟩ := packed_extremizer (N := N) hk
  obtain ⟨bs, hn, _, _, hz, hv, hs⟩ := central_pack (packedSizes N k)
    (fun n hn => (hcap n hn).1) false
  have hc : ∀ b ∈ bs, b.n ≤ k := by
    intro b hb
    have hm : b.n ∈ bs.map Chunk.n := List.mem_map.mpr ⟨b, hb, rfl⟩
    rw [hn] at hm
    exact (hcap b.n hm).2
  have hN : (bs.map Chunk.n).sum = N := congrArg List.sum hn |>.trans hsize
  obtain ⟨e⟩ := exists_layout bs hN
  let ρ := arranged bs e
  have hr : measured ρ = dataQ (pack bs) := (arranged_eq bs e).1
  refine ⟨ρ, KP.tensor bs hN hc e, ?_, ?_⟩
  · change (measured ρ).s = _
    rw [hr, hs, sum_rBound, hR]
    rfl
  · change (measured ρ).z2 = _
    rw [hr]
    change second (pack bs) .z = _
    rw [hv, hz, hsize, centerValue_sq]

-- ZH：总粒子数为偶数时，真实块张量积可以令总纵向二阶矩为零，并在式 (27) 取得等号。
theorem eq27_attains {N k : ℕ} (hk : 0 < k) (he : N % 2 = 0) :
    ∃ ρ : MState (Basis N), KP k ρ ∧ expect ρ (J .z N * J .z N) = 0 ∧ S ρ = (xBound N k : ℝ) := by
  obtain ⟨ρ, hp, hs, hz⟩ := packed_physical_attains (N := N) hk
  refine ⟨ρ, hp, ?_, hs⟩
  simpa [he] using hz

#print axioms packed_physical_attains
#print axioms eq27_attains

end Physical
