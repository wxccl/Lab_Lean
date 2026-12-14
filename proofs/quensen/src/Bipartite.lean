import Blocks
noncomputable section
open Physical Matrix
open scoped Matrix BigOperators Kronecker
namespace Two
set_option maxHeartbeats 1700000
variable {n m : ℕ}
abbrev pair (n m : ℕ) := Basis n × Basis m
abbrev DM (n m : ℕ) := MState (pair n m)
def j (n : ℕ) := (n:ℝ)/2

-- ZH 固定二分的可分态是两块独立密度矩阵张量积的有限凸组合。
inductive Sep : DM n m → Prop where
  | prod (u : MState (Basis n)) (v : MState (Basis m)) : Sep (u.prod v)
  | mix {u v ρ : DM n m} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
      (hm : ρ.m = a • u.m + b • v.m) (l : Sep u) (r : Sep v) : Sep ρ

def cross (ρ : DM n m) := expect ρ (J .x n ⊗ₖ J .x m + J .y n ⊗ₖ J .y m)
def parityZ (ρ : DM n m) := expect ρ (parity .z n ⊗ₖ parity .z m)
def aOp (a : Axis) (n m : ℕ) := J a n ⊗ₖ (1 : Matrix (Basis m) (Basis m) ℂ)
def bOp (a : Axis) (n m : ℕ) := (1 : Matrix (Basis n) (Basis n) ℂ) ⊗ₖ J a m
def square (a : Axis) (n m : ℕ) := (aOp a n m + bOp a n m) * (aOp a n m + bOp a n m)
def loc (a : Axis) (n m : ℕ) := (J a n * J a n) ⊗ₖ (1 : Matrix (Basis m) (Basis m) ℂ) +
    (1 : Matrix (Basis n) (Basis n) ℂ) ⊗ₖ (J a m * J a m)
def localS (ρ : DM n m) := expect ρ (loc .x n m + loc .y n m)
def whole (ρ : DM n m) := expect ρ (square .x n m + square .y n m)

-- ZH 式（16）所用总自旋平方直接从两个子空间上的算符展开。
theorem sq (a : Axis) (n m : ℕ) :
    square a n m = loc a n m + J a n ⊗ₖ J a m + J a n ⊗ₖ J a m := by
  simp only [square,aOp,bOp,loc,add_mul,mul_add,← mul_kronecker_mul,one_mul,mul_one]
  abel

-- ZH 总横向二阶矩等于局域二阶矩和加二倍跨块相关，任意态成立。
theorem eq16 (ρ : DM n m) : whole ρ = localS ρ + 2*cross ρ := by
  simp only [whole,localS,cross,sq,expect_add]
  ring

-- ZH 直积分量中交叉期望等于对应的两个均值之积，代入式（12）并消去归一化分母。
theorem prod14 (n0 : 0<n) (m0 : 0<m) (u : MState (Basis n)) (v : MState (Basis m)) :
    cross (u.prod v) + j n*j m*|parityZ (u.prod v)| ≤ j n*j m := by
  let x : Register.Chunk := ⟨n,n0,u⟩
  let y : Register.Chunk := ⟨m,m0,v⟩
  have t := Depth.eq14 (Register.good x (Nat.le_max_left n m)) (Register.good y (Nat.le_max_right n m))
  have z := mul_le_mul_of_nonneg_left t (show 0 ≤ j n * j m by unfold j; positivity)
  have x1 : j n*x.raw.x = expect u (J .x n) := Register.mx x
  have x2 : j n*x.raw.y = expect u (J .y n) := Register.my x
  have y1 : j m*y.raw.x = expect v (J .x m) := Register.mx y
  have y2 : j m*y.raw.y = expect v (J .y m) := Register.my y
  unfold cross parityZ
  rw [expect_add,expect_prod _ _ (J_hermitian .x _) (J_hermitian .x _),
      expect_prod _ _ (J_hermitian .y _) (J_hermitian .y _),
      expect_prod _ _ (parity_hermitian _ _) (parity_hermitian _ _),abs_mul,← x1,← x2,← y1,← y2]
  change _ + j n * j m * (x.raw.p*y.raw.p) ≤ _
  linarith only [z]

-- ZH 真正二分可分态的交叉相关和绝对宇称满足式（14），混合后不分解边缘均值。
theorem eq14 (n0 : 0<n) (m0 : 0<m) {ρ : DM n m} (h : Sep ρ) :
    cross ρ + j n*j m*|parityZ ρ| ≤ j n*j m := by
  induction h with
  | prod u v => exact prod14 n0 m0 u v
  | @mix u v ρ a b ha hb hs hm l r il ir =>
    have p : parityZ ρ = a*parityZ u + b*parityZ v := by
      simp only [parityZ,expect,hm,expectMatrix_mix]
    have c : cross ρ = a*cross u + b*cross v := by
      simp only [cross,expect,hm,expectMatrix_mix]
    have t := abs_add_le (a*parityZ u) (b*parityZ v)
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at t
    have k : 0 ≤ j n*j m := by unfold j;positivity
    rw [c,p]
    linarith only [mul_le_mul_of_nonneg_left t k,mul_le_mul_of_nonneg_left il ha,
      mul_le_mul_of_nonneg_left ir hb,congrArg (fun z => z*(j n*j m)) hs]

-- ZH 两个局域二阶矩的 Casimir 上界对二分可分混态同样适用。
theorem loc_bound {ρ : DM n m} (h : Sep ρ) :
    localS ρ ≤ j n*(j n+1)+j m*(j m+1) := by
  induction h with
  | prod u v =>
    have hsq (a : Axis) (k : ℕ) : (J a k * J a k).IsHermitian := by
      unfold IsHermitian; rw [conjTranspose_mul,(J_hermitian a k).eq]
    have hS {k : ℕ} (w : MState (Basis k)) : S w ≤ j k*(j k+1) := by
      have cu := Collective.casimir w.psd w.tr'
      change expect w (twiceJ .x k * twiceJ .x k) + expect w (twiceJ .y k * twiceJ .y k) +
        expect w (twiceJ .z k * twiceJ .z k) ≤ (k:ℝ)*(k+2) at cu
      rw [twiceJ_sq_exp,twiceJ_sq_exp,twiceJ_sq_exp] at cu
      have p := expect_adjoint_mul_nonneg w (J .z k)
      rw [(J_hermitian _ _).eq] at p
      rw [S,expect_add,j]
      linarith
    have hu := hS u
    have hv := hS v
    simp only [S,expect_add] at hu hv
    simp only [localS,loc,expect_add,expect_prod _ _ (hsq _ _) isHermitian_one,
      expect_prod _ _ isHermitian_one (hsq _ _),expect_one,one_mul,mul_one]
    linarith
  | @mix u v ρ a b ha hb hs hm l r il ir =>
    have c : localS ρ = a*localS u + b*localS v := by
      simp only [localS,expect,hm,expectMatrix_mix]
    rw [c]
    linarith only [mul_le_mul_of_nonneg_left il ha,mul_le_mul_of_nonneg_left ir hb,
      congrArg (fun z => z*(j n*(j n+1)+j m*(j m+1))) hs]

-- ZH 式（17）由展开和交叉项界得到，保留绝对宇称并核对分母。
theorem eq17 (n0 : 0<n) (m0 : 0<m) {ρ : DM n m} (h : Sep ρ) :
    whole ρ/(2*j n*j m) + |parityZ ρ| ≤ 1 + localS ρ/(2*j n*j m) := by
  have p : 0 < 2*j n*j m := by unfold j; positivity
  apply (mul_le_mul_iff_of_pos_right p).mp
  rw [add_mul,add_mul,div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne']
  linarith [eq14 n0 m0 h,eq16 ρ]

-- ZH 式（15）含绝对值，分母按两个非空自旋块给定。
theorem eq15 (n0 : 0<n) (m0 : 0<m) {ρ : DM n m} (h : Sep ρ) :
    whole ρ/(2*j n*j m) + |parityZ ρ| ≤ (j n+j m)*(j n+j m+1)/(2*j n*j m) := by
  have p : 0 < 2*j n*j m := by unfold j; positivity
  apply (mul_le_mul_iff_of_pos_right p).mp
  rw [add_mul,div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne']
  linarith [eq14 n0 m0 h,eq16 ρ,loc_bound h]

-- ZH 式（19）在宇称非负时直接去掉绝对值。
theorem eq19 (n0 : 0<n) (m0 : 0<m) {ρ : DM n m} (h : Sep ρ) (hp : 0 ≤ parityZ ρ) :
    whole ρ + 2*j n*j m*parityZ ρ ≤ (j n+j m)*(j n+j m+1) := by
  have b := eq14 n0 m0 h
  rw [abs_of_nonneg hp] at b
  linarith [b,eq16 ρ,loc_bound h]

end Two
