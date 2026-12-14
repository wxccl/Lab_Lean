import ExtremeBridge

namespace Quensen.Extreme
open Std Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

/-- Convexity and monotonicity are needed only on the actual domain. -/
def UnitConvex (G : R → R) : Prop :=
  ∀ a b x y : R, 0 ≤ a → 0 ≤ b → a+b=1 → 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    G (a*x+b*y) ≤ a*G x+b*G y

def UnitMonotone (G : R → R) : Prop :=
  ∀ x y : R, 0 ≤ x → x ≤ y → y ≤ 1 → G x ≤ G y

/-- First moments and second moments combine affinely. -/
structure Outcome (R : Type) where
  s : R
  x : R
  y : R
  z : R
  z2 : R

def Outcome.v (m : Outcome R) : R := m.z2 - m.z^2

def weightedOutcome (a b : R) (h g : Outcome R) : Outcome R :=
  ⟨a*h.s+b*g.s, a*h.x+b*g.x, a*h.y+b*g.y, a*h.z+b*g.z, a*h.z2+b*g.z2⟩

def productOutcome (bs : List (Block R)) : Outcome R :=
  ⟨transverse bs, sumX bs, sumY bs, totalZ bs, totalV bs+(totalZ bs)^2⟩

/-- Finite binary mixtures of moment tuples from block products. `Local`
selects the additional local data available for an application. -/
inductive Produced (Local : Block R → Prop) (N k : Nat) : Outcome R → Prop where
  | tensor (bs : List (Block R)) (hN : (sizes bs).sum = N)
      (h : ∀ b ∈ bs, BlockConditions k b) (hl : ∀ b ∈ bs, Local b) :
      Produced Local N k (productOutcome bs)
  | mix {a b : R} {l r : Outcome R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a+b=1)
      (hl : Produced Local N k l) (hr : Produced Local N k r) :
      Produced Local N k (weightedOutcome a b l r)

-- ZH 混合态的纵向方差等于分量方差的加权平均再加上均值散布项。
theorem variance_mixture (a b : R) (l r : Outcome R) (hn : a+b=1) :
    (weightedOutcome a b l r).v = a*l.v+b*r.v+a*b*(l.z-r.z)^2 := by
  have hb : b = 1-a := by grind
  subst b
  unfold weightedOutcome Outcome.v
  dsimp
  grind
#print axioms variance_mixture

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
-- ZH 分块的一阶矩和二阶矩满足方差可加，从定义得到 V=ΣVᵢ。
theorem variance_product (bs : List (Block R)) : (productOutcome bs).v = totalV bs := by
  unfold productOutcome Outcome.v
  dsimp
  grind
#print axioms variance_product

-- ZH 对每个混合节点，正权重且非负的两个数若加权和为零，则每个正权分量为零。
theorem positive_weight_zero {a b x y : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : a*x+b*y=0) :
    (0 < a → x=0) ∧ (0 < b → y=0) := by
  have hax := OrderedRing.mul_nonneg ha hx
  have hby := OrderedRing.mul_nonneg hb hy
  constructor
  · intro ha'
    by_cases hx' : x=0
    · exact hx'
    · have hs := OrderedRing.mul_pos ha' (show 0 < x by grind)
      grind
  · intro hb'
    by_cases hy' : y=0
    · exact hy'
    · have hs := OrderedRing.mul_pos hb' (show 0 < y by grind)
      grind
#print axioms positive_weight_zero

-- ZH 一个分块集合的纵向方差非负，故其纵向二阶矩非负。
theorem product_z2_nonneg {k : Nat} (bs : List (Block R)) (h : ∀ b ∈ bs, BlockConditions k b) :
    0 ≤ (productOutcome bs).z2 := by
  have hv : 0 ≤ totalV bs := by
    induction bs with
    | nil => simp [totalV]
    | cons b bs ih =>
      simp only [List.forall_mem_cons] at h
      have hb := h.1.variance
      have ht := ih h.2
      change 0 ≤ b.v + totalV bs
      grind
  have hs := OrderedRing.sq_nonneg (a := totalZ bs)
  change 0 ≤ totalV bs + (totalZ bs)^2
  grind
#print axioms product_z2_nonneg

-- ZH 任意合法有限混合的纵向二阶矩非负。
theorem mixture_z2_nonneg {Local : Block R → Prop} {N k : Nat} {m : Outcome R}
    (h : Produced Local N k m) : 0 ≤ m.z2 := by
  induction h with
  | tensor bs _ h _ => exact product_z2_nonneg bs h
  | @mix a b l r ha hb _ _ _ hl hr =>
    change 0 ≤ a*l.z2+b*r.z2
    have x := OrderedRing.mul_nonneg ha hl
    have y := OrderedRing.mul_nonneg hb hr
    grind
#print axioms mixture_z2_nonneg

-- ZH 给定纯分量从零纵向二阶矩到横向零均值的算符桥，正权分量逐个保持零支撑，因此式（27）对有限混合成立。
theorem support27 {Local : Block R → Prop} {N k : Nat} {m : Outcome R}
    (hk : 0 < k) (h : Produced Local N k m)
    (pureSupport : ∀ bs : List (Block R), (sizes bs).sum = N →
      (∀ b ∈ bs, BlockConditions k b) → (∀ b ∈ bs, Local b) →
      (productOutcome bs).z2=0 → sumX bs=0 ∧ sumY bs=0)
    (hz : m.z2=0) : m.s ≤ xBound N k := by
  induction h with
  | tensor bs hN h hl =>
    obtain ⟨hx, hy⟩ := pureSupport bs hN h hl hz
    have hv := partition_tv hk bs h
    rw [hN] at hv
    change tvSum bs + (sumX bs)^2 + (sumY bs)^2 ≤ xBound N k
    rw [hx, hy]
    grind
  | @mix a b l r ha hb hn hl hr ihl ihr =>
    change a*l.z2+b*r.z2=0 at hz
    have hz' := positive_weight_zero ha hb (mixture_z2_nonneg hl) (mixture_z2_nonneg hr) hz
    have hls : a*l.s ≤ a*(xBound N k : R) := by
      by_cases h : a=0
      · subst a; grind
      · exact OrderedRing.mul_le_mul_of_nonneg_left (ihl (hz'.1 (by grind))) ha
    have hrs : b*r.s ≤ b*(xBound N k : R) := by
      by_cases h : b=0
      · subst b; grind
      · exact OrderedRing.mul_le_mul_of_nonneg_left (ihr (hz'.2 (by grind))) hb
    change a*l.s+b*r.s ≤ xBound N k
    have hsum : a*xBound N k + b*xBound N k = (xBound N k : R) := by
      rw [show b=1-a by grind]
      grind
    grind
#print axioms support27

-- ZH 把纯分块的两个未开根论证统一为 u₂₂≤T、u₂₃≤T，T=W/J。分母必须为正。
theorem normalized_bridges {N k : Nat} (hk : 0 < k) (hkn : k < N)
    (bs : List (Block R)) (hN : (sizes bs).sum=N) (h : ∀ b ∈ bs, BlockConditions k b)
    {T : R} (ht : weightedT bs = spinLength N * T) :
    u22 N k (transverse bs) ≤ T ∧ u23 N k (transverse bs) ≤ T := by
  have eq := weights_eq bs
  rw [hN] at eq
  have h22 := bridge22 k bs h
  have h23 := bridge23 hk bs h
  rw [eq, ht] at h22 h23
  rw [hN] at h23
  have hp := denominators (R := R) hk hkn
  unfold u22 u23
  constructor
  · rw [Field.div_eq_mul_inv]
    have he := Field.IsOrdered.le_mul_inv_iff_mul_le
      (transverse bs - spinLength N * (spinLength k + 1)) T (Field.IsOrdered.inv_pos_iff.mpr hp.1)
    rw [Field.inv_inv] at he
    exact he.mp (by grind)
  · rw [Field.div_eq_mul_inv]
    have he := Field.IsOrdered.le_mul_inv_iff_mul_le
      (transverse bs - xBound N k) T (Field.IsOrdered.inv_pos_iff.mpr hp.2)
    rw [Field.inv_inv] at he
    exact he.mp (by grind)
#print axioms normalized_bridges

-- ZH 任意有限块列表，只要各块提供同一“单位 t 到归一方差”的凸下界，即可用自旋长度作权重合并。
theorem weighted_Jensen {k : Nat} {G : R → R} (hG : UnitConvex G)
    (bs : List (Block R)) (h : ∀ b ∈ bs, BlockConditions k b)
    (hLocal : ∀ b ∈ bs, b.j * G b.t ≤ b.v) :
    ∃ T : R, 0 ≤ T ∧ T ≤ 1 ∧ weightedT bs = weights bs * T ∧ weights bs * G T ≤ totalV bs := by
  induction bs with
  | nil => exact ⟨0, by simp [weightedT, weights, totalV, Semiring.zero_mul]; grind⟩
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h hLocal
    obtain ⟨T, ht0, ht1, htEq, htV⟩ := ih h.2 hLocal.2
    have hj : 0 < b.j := by
      have g := spinLength_lt (R := R) h.1.pos
      change (spinLength 0 : R) < b.j at g
      have hz : (spinLength 0 : R) = 0 := by unfold spinLength; grind
      simpa only [hz] using g
    have hw : 0 ≤ weights bs := by have p := weight_ranges bs h.2; grind
    let J := b.j + weights bs
    have hJ : 0 < J := by dsimp [J]; grind
    have hJi := (Field.IsOrdered.inv_pos_iff.mpr hJ)
    let a := b.j / J
    let c := weights bs / J
    have ha : 0 ≤ a := by
      unfold a
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg (by grind) (by grind)
    have hc : 0 ≤ c := by
      unfold c
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg hw (by grind)
    have hac : a+c=1 := by
      change b.j / J + weights bs / J = 1
      have hnz : J ≠ 0 := by grind
      rw [Field.add_div hnz]
      rw [Field.div_mul_cancel hnz]
      change J / J = 1
      rw [Field.div_eq_mul_inv, Field.mul_inv_cancel hnz]
    have haJ : a*J=b.j := Field.div_mul_cancel (by grind)
    have hcJ : c*J=weights bs := Field.div_mul_cancel (by grind)
    have hb0 : 0 ≤ b.t := by
      have hx := OrderedRing.sq_nonneg (a := b.x)
      have hy := OrderedRing.sq_nonneg (a := b.y)
      unfold Block.t
      grind
    have hb1 := h.1.bloch
    have convex := hG a c b.t T ha hc hac hb0 hb1 ht0 ht1
    have convexJ := OrderedRing.mul_le_mul_of_nonneg_right convex (show 0 ≤ J by grind)
    have pre1 := OrderedRing.mul_nonneg ha hb0
    have pre2 := OrderedRing.mul_nonneg hc ht0
    have pre3 := OrderedRing.mul_le_mul_of_nonneg_left hb1 ha
    have pre4 := OrderedRing.mul_le_mul_of_nonneg_left ht1 hc
    refine ⟨a*b.t+c*T, by grind, by grind, ?_, ?_⟩
    · change b.j*b.t+weightedT bs = J*(a*b.t+c*T)
      calc
        _ = (a*J)*b.t+(c*J)*T := by rw [haJ, hcJ, htEq]
        _ = _ := by grind
    · change J*G (a*b.t+c*T) ≤ b.v+totalV bs
      have heq : (a*G b.t+c*G T)*J = b.j*G b.t+weights bs*G T := by
        calc
          _ = (a*J)*G b.t+(c*J)*G T := by grind
          _ = _ := by rw [haJ, hcJ]
      rw [heq] at convexJ
      have hl := hLocal.1
      grind
#print axioms weighted_Jensen

-- ZH 混合后仍可使用 (22)、(23) 共用的 T 参数。即使某个纯分量的 u 为负，也只对 T 用 Jensen。
theorem mixed_bridges {Local : Block R → Prop} {G : R → R} {N k : Nat} {m : Outcome R}
    (hk : 0 < k) (hkn : k < N) (hG : UnitConvex G)
    (hLocal : ∀ b : Block R, BlockConditions k b → Local b → b.j * G b.t ≤ b.v)
    (h : Produced Local N k m) :
    ∃ T : R, 0 ≤ T ∧ T ≤ 1 ∧ u22 N k m.s ≤ T ∧ u23 N k m.s ≤ T ∧
      (spinLength N : R) * G T ≤ m.v := by
  have hJ : 0 ≤ (spinLength N : R) := by
    have hp := spinLength_lt (R := R) (Nat.lt_trans hk hkn)
    have hz : (spinLength 0 : R) = 0 := by unfold spinLength; grind
    grind
  induction h with
  | tensor bs hN h hl =>
    have eq := weights_eq bs
    rw [hN] at eq
    obtain ⟨T, lo, hi, heq, hv⟩ := weighted_Jensen hG bs h (fun b hb => hLocal b (h b hb) (hl b hb))
    rw [eq] at heq hv
    obtain ⟨u, v⟩ := normalized_bridges hk hkn bs hN h heq
    exact ⟨T, lo, hi, u, v, by rw [variance_product]; exact hv⟩
  | @mix a b l r ha hb hn _ _ ihl ihr =>
    obtain ⟨x, x0, x1, xu, xv, xV⟩ := ihl
    obtain ⟨y, y0, y1, yu, yv, yV⟩ := ihr
    have hax := OrderedRing.mul_nonneg ha x0
    have hby := OrderedRing.mul_nonneg hb y0
    have ax1 := OrderedRing.mul_le_mul_of_nonneg_left x1 ha
    have by1 := OrderedRing.mul_le_mul_of_nonneg_left y1 hb
    refine ⟨a*x+b*y, by grind, by grind, ?_, ?_, ?_⟩
    · have hu := OrderedRing.mul_le_mul_of_nonneg_left xu ha
      have hv := OrderedRing.mul_le_mul_of_nonneg_left yu hb
      have heq : u22 N k (a*l.s+b*r.s) = a*u22 N k l.s+b*u22 N k r.s := by
        have hb' : b=1-a := by grind
        rw [hb']
        unfold u22
        grind
      change u22 N k (a*l.s+b*r.s) ≤ _
      grind
    · have hu := OrderedRing.mul_le_mul_of_nonneg_left xv ha
      have hv := OrderedRing.mul_le_mul_of_nonneg_left yv hb
      have heq : u23 N k (a*l.s+b*r.s) = a*u23 N k l.s+b*u23 N k r.s := by
        have hb' : b=1-a := by grind
        rw [hb']
        unfold u23
        grind
      change u23 N k (a*l.s+b*r.s) ≤ _
      grind
    · have hcv := OrderedRing.mul_le_mul_of_nonneg_left (hG a b x y ha hb hn x0 x1 y0 y1) hJ
      have hvl := OrderedRing.mul_le_mul_of_nonneg_left xV ha
      have hvr := OrderedRing.mul_le_mul_of_nonneg_left yV hb
      have hspread := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) (OrderedRing.sq_nonneg (a := l.z-r.z))
      rw [variance_mixture _ _ _ _ hn]
      grind
#print axioms mixed_bridges

-- ZH 当 G 具单位域凸性、单调性，且每个真实块有相同局部下界时，两式分别在总 u≥0 的合法域内成立。
theorem mixed_bound {Local : Block R → Prop} {G : R → R} {N k : Nat} {m : Outcome R}
    (hk : 0 < k) (hkn : k < N) (hG : UnitConvex G) (hm : UnitMonotone G)
    (hLocal : ∀ b : Block R, BlockConditions k b → Local b → b.j * G b.t ≤ b.v)
    (h : Produced Local N k m) :
    (0 ≤ u22 N k m.s → u22 N k m.s ≤ 1 ∧ (spinLength N : R) * G (u22 N k m.s) ≤ m.v) ∧
    (0 ≤ u23 N k m.s → u23 N k m.s ≤ 1 ∧ (spinLength N : R) * G (u23 N k m.s) ≤ m.v) := by
  have hJ : 0 ≤ (spinLength N : R) := by
    have hp := spinLength_lt (R := R) (Nat.lt_trans hk hkn)
    have hz : (spinLength 0 : R) = 0 := by unfold spinLength; grind
    grind
  obtain ⟨T, _, hi, h22, h23, hV⟩ := mixed_bridges hk hkn hG hLocal h
  constructor
  · intro hu
    have hg := OrderedRing.mul_le_mul_of_nonneg_left (hm _ T hu h22 hi) hJ
    exact ⟨by grind, by grind⟩
  · intro hu
    have hg := OrderedRing.mul_le_mul_of_nonneg_left (hm _ T hu h23 hi) hJ
    exact ⟨by grind, by grind⟩
#print axioms mixed_bound

end Quensen.Extreme
