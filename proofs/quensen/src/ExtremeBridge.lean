import ExtremeDiscrete

namespace Quensen.Extreme
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

def spinLength (n : Nat) : R := NatCast.natCast n / 2
def rBound (n : Nat) : R := IntCast.intCast (r4 n) / 4
def xBound (N k : Nat) : R := IntCast.intCast (x4 N k) / 4

-- ZH 式（25）的四倍整数值嵌入有序域后是 j(j+1) 减去奇偶修正。
theorem rBound_formula (n : Nat) :
    rBound n = (spinLength n : R) * (spinLength n + 1) - NatCast.natCast (n % 2) / 4 := by
  unfold rBound spinLength r4
  simp only [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_add,
    Ring.intCast_ofNat, Semiring.natCast_eq_ofNat]
  grind
#print axioms rBound_formula

-- ZH 自然数次序嵌入后保留二分之一自旋长度的次序。
theorem spinLength_le {m n : Nat} (h : m ≤ n) : (spinLength m : R) ≤ spinLength n := by
  unfold spinLength
  have hc : (NatCast.natCast m : R) ≤ NatCast.natCast n := OrderedRing.natCast_le_natCast_of_le _ _ h
  grind
#print axioms spinLength_le

-- ZH 严格自然数次序给出严格的自旋长度次序。
theorem spinLength_lt {m n : Nat} (h : m < n) : (spinLength m : R) < spinLength n := by
  unfold spinLength
  have hc : (NatCast.natCast m : R) < NatCast.natCast n := OrderedRing.natCast_lt_natCast_of_lt _ _ h
  grind
#print axioms spinLength_lt

-- ZH 每个计算基基矢的二倍磁化 (2w−n) 的平方不小于 n mod 2。
theorem magnetization_parity (n w : Nat) :
    ((n % 2 : Nat) : Int) ≤ (2 * (w : Int) - (n : Int))^2 := by
  have hs := OrderedRing.sq_nonneg (a := 2 * (w : Int) - (n : Int))
  by_cases h : n % 2 = 0
  · simpa [h] using hs
  · have hp : n % 2 = 1 := by omega
    rw [hp]
    have he : (2 * (w : Int) - (n : Int)) ≠ 0 := by omega
    by_cases hsign : 0 < 2 * (w : Int) - (n : Int)
    · have hp₁ : 1 ≤ 2 * (w : Int) - (n : Int) := by omega
      have hm := OrderedRing.mul_le_mul_of_nonneg_right hp₁ (show 0 ≤ 2 * (w : Int) - n by omega)
      grind
    · have hp₁ : 1 ≤ -(2 * (w : Int) - (n : Int)) := by omega
      have hm := OrderedRing.mul_le_mul_of_nonneg_right hp₁ (show 0 ≤ -(2 * (w : Int) - n) by omega)
      grind
#print axioms magnetization_parity

-- ZH w=⌊n/2⌋ 时计算基谱值达到奇偶下界，奇数 n 没有零磁化谱值。
theorem central_magnetization (n : Nat) :
    (2 * ((n / 2 : Nat) : Int) - (n : Int))^2 = ((n % 2 : Nat) : Int) ∧
    (n % 2 = 1 → ∀ w : Nat, 2 * (w : Int) - (n : Int) ≠ 0) := by
  have h : 2 * ((n / 2 : Nat) : Int) - (n : Int) = -((n % 2 : Nat) : Int) := by omega
  constructor
  · rw [h]
    by_cases odd : n % 2 = 1
    · rw [odd]; decide +kernel
    · rw [show n % 2 = 0 by omega]; decide +kernel
  · omega
#print axioms central_magnetization

-- ZH 计算基中任意归一非负概率分布的纵向二阶矩至少为 (n mod 2)/4。
theorem z2_parity (n : Nat) (ps : List (Nat × R))
    (hp : ∀ u ∈ ps, 0 ≤ u.2) (hnorm : (ps.map Prod.snd).sum = 1) :
    (NatCast.natCast (n % 2) : R) / 4 ≤
      (ps.map fun (w, p) => p * ((2 * NatCast.natCast w - NatCast.natCast n) / 2)^2).sum := by
  let c : R := NatCast.natCast (n % 2) / 4
  have spec : ∀ w : Nat, c ≤ ((2 * NatCast.natCast w - NatCast.natCast n) / 2)^2 := by
    intro w
    have h : (0 : R) ≤ IntCast.intCast ((2 * (w : Int) - (n : Int))^2 - (n % 2 : Nat)) :=
      OrderedRing.nonneg_intCast_of_nonneg ((2 * (w : Int) - (n : Int))^2 - (n % 2 : Nat))
        (by have := magnetization_parity n w; omega)
    have hw : (Int.cast (w : Int) : R) = Nat.cast w := Ring.intCast_natCast w
    have hn : (Int.cast (n : Int) : R) = Nat.cast n := Ring.intCast_natCast n
    have hr : (Int.cast ((n % 2 : Nat) : Int) : R) = Nat.cast (n % 2) := Ring.intCast_natCast _
    have htwo : (Int.cast (2 : Int) : R) = 2 := Ring.intCast_ofNat 2
    simp only [Ring.intCast_sub, Ring.intCast_pow, Ring.intCast_mul, hw, hn, hr, htwo] at h
    dsimp [c]
    grind
  have aux : c * (ps.map Prod.snd).sum ≤
      (ps.map fun (w, p) => p * ((2 * NatCast.natCast w - NatCast.natCast n) / 2)^2).sum := by
    clear hnorm
    induction ps with
    | nil => simp [Semiring.mul_zero]
    | cons u ps ih =>
      have ht := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      obtain ⟨w, p⟩ := u
      have h := OrderedRing.mul_le_mul_of_nonneg_left (spec w) (hp (w,p) (List.mem_cons_self))
      simp only [List.map_cons, List.sum_cons]
      grind
  rw [hnorm, Semiring.mul_one] at aux
  exact aux
#print axioms z2_parity

/-- Block moments. `x` and `y` are transverse means divided by `n/2`.
`s` is the sum of transverse second moments. `z` and `z2` are unscaled. -/
structure Block (R : Type) where
  n : Nat
  x : R
  y : R
  s : R
  z : R
  z2 : R

def Block.j (b : Block R) : R := spinLength b.n
def Block.t (b : Block R) : R := b.x^2 + b.y^2
def Block.tv (b : Block R) : R := b.s - b.j^2 * b.t
def Block.v (b : Block R) : R := b.z2 - b.z^2

/-- `casimir` is a linear second-moment bound. `parity` is a diagonal
spectral bound as derived from `z2_parity` for an actual basis distribution. -/
structure BlockConditions (k : Nat) (b : Block R) : Prop where
  pos : 0 < b.n
  cap : b.n ≤ k
  bloch : b.t ≤ 1
  casimir : b.s + b.z2 ≤ b.j * (b.j + 1)
  parity : NatCast.natCast (b.n % 2) / 4 ≤ b.z2
  variance : 0 ≤ b.v

-- ZH 由 Casimir 和纵向奇偶谱界推出任意块的横向矩和、横向方差和满足式（25）。
theorem block_rBound {k : Nat} {b : Block R} (h : BlockConditions k b) :
    b.s ≤ rBound b.n ∧ b.tv ≤ rBound b.n := by
  rw [rBound_formula]
  have c := h.casimir
  have p := h.parity
  have hx := OrderedRing.sq_nonneg (a := b.x)
  have hy := OrderedRing.sq_nonneg (a := b.y)
  have hj := OrderedRing.sq_nonneg (a := b.j)
  change b.s ≤ b.j * (b.j + 1) - _ ∧ b.tv ≤ b.j * (b.j + 1) - _
  have hsub := OrderedRing.mul_nonneg hj (show 0 ≤ b.t by unfold Block.t; grind)
  unfold Block.tv
  grind
#print axioms block_rBound

def sizes (bs : List (Block R)) : List Nat := bs.map Block.n
def weights (bs : List (Block R)) : R := (bs.map Block.j).sum
def weightedT (bs : List (Block R)) : R := (bs.map fun b => b.j * b.t).sum
def sumX (bs : List (Block R)) : R := (bs.map fun b => b.j * b.x).sum
def sumY (bs : List (Block R)) : R := (bs.map fun b => b.j * b.y).sum
def tvSum (bs : List (Block R)) : R := (bs.map Block.tv).sum
def transverse (bs : List (Block R)) : R := tvSum bs + (sumX bs)^2 + (sumY bs)^2
def totalZ (bs : List (Block R)) : R := (bs.map Block.z).sum
def totalV (bs : List (Block R)) : R := (bs.map Block.v).sum

-- ZH 任意分块的自旋长度相加等于总站点数的一半。
theorem weights_eq (bs : List (Block R)) : weights bs = spinLength (sizes bs).sum := by
  induction bs with
  | nil => simp [weights, sizes, spinLength, Semiring.natCast_zero]; grind
  | cons b bs ih =>
    simp only [weights, sizes, List.map_cons, List.sum_cons] at *
    unfold Block.j spinLength at *
    have hadd := Semiring.natCast_add (α := R) b.n (List.map Block.n bs).sum
    grind
#print axioms weights_eq

-- ZH 横向归一均值平方 t 非负，且各块 j 加权和 W 介于零和块自旋总和 J 之间。
theorem weight_ranges {k : Nat} (bs : List (Block R)) (h : ∀ b ∈ bs, BlockConditions k b) :
    0 ≤ weightedT bs ∧ weightedT bs ≤ weights bs := by
  induction bs with
  | nil => simp [weightedT, weights]
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨ht0, ht1⟩ := ih h.2
    have hj : 0 ≤ b.j := by
      unfold Block.j spinLength
      have hz : (0 : R) ≤ NatCast.natCast b.n := OrderedRing.natCast_nonneg
      grind
    have hs := OrderedRing.sq_nonneg (a := b.x)
    have ht := OrderedRing.sq_nonneg (a := b.y)
    have lo := OrderedRing.mul_nonneg hj (show 0 ≤ b.t by unfold Block.t; grind)
    have hi := OrderedRing.mul_le_mul_of_nonneg_left h.1.bloch hj
    change 0 ≤ b.j * b.t + weightedT bs ∧ b.j * b.t + weightedT bs ≤ b.j + weights bs
    grind
#print axioms weight_ranges

-- ZH 对任意两块，用归一横向向量之差的平方证明两倍点积上界。
theorem pair_dot (a b : Block R) : 2 * (a.x*b.x + a.y*b.y) ≤ a.t+b.t := by
  have hx := OrderedRing.sq_nonneg (a := a.x-b.x)
  have hy := OrderedRing.sq_nonneg (a := a.y-b.y)
  unfold Block.t
  grind
#print axioms pair_dot

-- ZH 固定一块后，对任意其余块求和，得到横向交叉项上界。
theorem dot_sum (b : Block R) (bs : List (Block R)) :
    2*(b.x * sumX bs + b.y * sumY bs) ≤ b.t * weights bs + weightedT bs := by
  induction bs with
  | nil => simp [sumX, sumY, weights, weightedT]; grind
  | cons a bs ih =>
    have hj : 0 ≤ a.j := by
      unfold Block.j spinLength
      have hz : (0 : R) ≤ NatCast.natCast a.n := OrderedRing.natCast_nonneg
      grind
    have h := OrderedRing.mul_le_mul_of_nonneg_left (pair_dot b a) hj
    change 2*(b.x * (a.j*a.x+sumX bs) + b.y * (a.j*a.y+sumY bs)) ≤
      b.t * (a.j+weights bs) + (a.j*a.t+weightedT bs)
    grind
#print axioms dot_sum

-- ZH 任意块列表的横向总均值长度的平方不大于 J W，即 J²T。
theorem weighted_norm (bs : List (Block R)) : (sumX bs)^2+(sumY bs)^2 ≤ weights bs * weightedT bs := by
  induction bs with
  | nil => simp [sumX, sumY, weights, weightedT]; grind
  | cons b bs ih =>
    have hj : 0 ≤ b.j := by
      unfold Block.j spinLength
      have hz : (0 : R) ≤ NatCast.natCast b.n := OrderedRing.natCast_nonneg
      grind
    have hcross := OrderedRing.mul_le_mul_of_nonneg_left (dot_sum b bs) hj
    have hself : (b.j*b.x)^2+(b.j*b.y)^2 = b.j^2*b.t := by unfold Block.t; grind
    change (b.j*b.x+sumX bs)^2 + (b.j*b.y+sumY bs)^2 ≤
      (b.j+weights bs) * (b.j*b.t+weightedT bs)
    grind
#print axioms weighted_norm

-- ZH 任意合法分块的横向方差和至多是 X；这一步将式（24）的整数上界嵌入有序域。
theorem partition_tv {k : Nat} (hk : 0 < k) (bs : List (Block R))
    (h : ∀ b ∈ bs, BlockConditions k b) : tvSum bs ≤ xBound (sizes bs).sum k := by
  have hcap : ∀ n ∈ sizes bs, n ≤ k := by
    intro n hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
    exact (h b hb).cap
  have hd := discrete_partition_bound hk _ hcap
  have hc : (0 : R) ≤ Int.cast (x4 (sizes bs).sum k - ((sizes bs).map r4).sum) :=
    OrderedRing.nonneg_intCast_of_nonneg (x4 (sizes bs).sum k - ((sizes bs).map r4).sum) (by omega)
  rw [Ring.intCast_sub] at hc
  have aux : tvSum bs ≤ Int.cast ((sizes bs).map r4).sum / 4 := by
    clear hcap hd hc
    induction bs with
    | nil => simp [tvSum, sizes, Ring.intCast_zero]; grind
    | cons b bs ih =>
      simp only [List.forall_mem_cons] at h
      have ht := ih h.2
      have hb := (block_rBound h.1).2
      unfold rBound at hb
      simp only [tvSum, sizes, List.map_cons, List.sum_cons, Ring.intCast_add] at *
      grind
  unfold xBound
  grind
#print axioms partition_tv

-- ZH 任意合法分块满足 S≤J(K+1)+(J−K)W，式（22）开方前的上界。
theorem bridge22 (k : Nat) (bs : List (Block R)) (h : ∀ b ∈ bs, BlockConditions k b) :
    transverse bs ≤ weights bs * (spinLength k + 1) + (weights bs - spinLength k) * weightedT bs := by
  let K : R := spinLength k
  have internal : tvSum bs ≤ weights bs * (K + 1) - K * weightedT bs := by
    induction bs with
    | nil => simp [tvSum, weights, weightedT]; grind
    | cons b bs ih =>
      simp only [List.forall_mem_cons] at h
      have hin := ih h.2
      have hj : 0 ≤ b.j := by
        unfold Block.j spinLength
        have hz : (0 : R) ≤ NatCast.natCast b.n := OrderedRing.natCast_nonneg
        grind
      have hjk : b.j ≤ K := spinLength_le h.1.cap
      have ht := h.1.bloch
      have hz : 0 ≤ b.z2 := by
        have hp := h.1.parity
        have hn : (0 : R) ≤ NatCast.natCast (b.n % 2) := OrderedRing.natCast_nonneg
        grind
      have hc := h.1.casimir
      have gap := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hj (show 0 ≤ K - b.j by grind))
        (show 0 ≤ 1-b.t by grind)
      have hb : b.tv ≤ b.j * (K + 1) - K * (b.j*b.t) := by unfold Block.tv; grind
      change b.tv + tvSum bs ≤ (b.j + weights bs) * (K + 1) - K * (b.j*b.t + weightedT bs)
      grind
  have hn := weighted_norm bs
  change transverse bs ≤ weights bs * (K + 1) + (weights bs - K) * weightedT bs
  unfold transverse
  grind
#print axioms bridge22

-- ZH 任意合法分块满足 S≤X+JW，式（23）开方前的上界。
theorem bridge23 {k : Nat} (hk : 0 < k) (bs : List (Block R)) (h : ∀ b ∈ bs, BlockConditions k b) :
    transverse bs ≤ xBound (sizes bs).sum k + weights bs * weightedT bs := by
  have hin := partition_tv hk bs h
  have hn := weighted_norm bs
  unfold transverse
  grind
#print axioms bridge23

def u22 (N k : Nat) (S : R) : R :=
  (S - spinLength N * (spinLength k + 1)) / (spinLength N * (spinLength N - spinLength k))

def u23 (N k : Nat) (S : R) : R := (S - xBound N k) / (spinLength N)^2

-- ZH 对 1≤k<N，式（22）分母严格为正，同时式（23）分母也严格为正。
theorem denominators {N k : Nat} (hk : 0 < k) (hkn : k < N) :
    0 < (spinLength N : R) * (spinLength N - spinLength k) ∧ 0 < (spinLength N : R)^2 := by
  have hn := spinLength_lt (R := R) (Nat.lt_trans hk hkn)
  have hnk := spinLength_lt (R := R) hkn
  have hz : (spinLength 0 : R) = 0 := by unfold spinLength; grind
  rw [hz] at hn
  have h := OrderedRing.mul_pos hn (show 0 < (spinLength N : R) - spinLength k by grind)
  have h₂ := OrderedRing.mul_pos hn hn
  grind
#print axioms denominators

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
-- ZH k=N 导致式（22）分母为零，因而不能使用该式排除。
theorem denominator22_boundary (N : Nat) : (spinLength N : R) * (spinLength N - spinLength N) = 0 := by
  grind
#print axioms denominator22_boundary

-- ZH 两个根号各自检查。旧点值 S=607/18 在 N=12、k=10 时式（22）负根，式（23）的 u 为 31/648。
theorem domain_regression : u22 12 10 (607/18 : Rat) < 0 ∧
    u23 12 10 (607/18 : Rat) = 31/648 ∧ 0 ≤ u23 12 10 (607/18 : Rat) ∧
    u23 12 10 (607/18 : Rat) ≤ 1 := by decide +kernel
#print axioms domain_regression

end Quensen.Extreme
