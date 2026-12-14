import Blocks
noncomputable section
open Physical
namespace Register
set_option maxHeartbeats 1600000
variable {N k : ℕ}

-- ZH 原有矩证书和真实块自旋使用相同横向一阶矩与同一单位。
theorem firstRaw (b : Chunk) :
    b.raw.n*b.raw.x = 2*mean b.sys .x ∧ b.raw.n*b.raw.y = 2*mean b.sys .y := by
  have x := mx b
  have y := my b
  change b.raw.n / 2 * b.raw.x = mean b.sys .x at x
  change b.raw.n / 2 * b.raw.y = mean b.sys .y at y
  constructor <;> linarith

-- ZH 同一物理块的二阶矩转换常数为四。
theorem secondRaw (b : Chunk) : b.raw.s = 4*(dataQ b.sys).s := by
  change expect b.state (twiceJ .x b.n * twiceJ .x b.n) +
    expect b.state (twiceJ .y b.n * twiceJ .y b.n) =
    4 * (expect b.state (J .x b.n * J .x b.n) + expect b.state (J .y b.n * J .y b.n))
  rw [twiceJ_sq_exp,twiceJ_sq_exp,mul_add]

-- ZH 跨块相关项来自真实乘积矩阵，只在每个乘积分量内因子化。
theorem crossRaw (b : Chunk) (bs : List Chunk) :
    Depth.cross b.raw (bs.map Chunk.raw) =
    8*(mean b.sys .x*mean (pack bs) .x + mean b.sys .y*mean (pack bs) .y) := by
  induction bs with
  | nil =>
    have f (a : Axis) : mean empty a = 0 := expect_zero _
    simp [Depth.cross,pack,f]
  | cons a bs ih =>
    rw [List.map_cons,Depth.cross,ih,pack,fuse_mean,fuse_mean]
    rw [show 2 * b.raw.n * a.raw.n * (b.raw.x * a.raw.x + b.raw.y * a.raw.y) =
        2*((b.raw.n*b.raw.x)*(a.raw.n*a.raw.x)+(b.raw.n*b.raw.y)*(a.raw.n*a.raw.y)) by ring,
        (firstRaw b).1,(firstRaw a).1,(firstRaw b).2,(firstRaw a).2]
    ring

-- ZH 任意异长分块张量积的横向二阶矩恰好还原旧公式中的四倍量。
theorem spinRaw (bs : List Chunk) :
    Depth.spin (bs.map Chunk.raw) = 4*(dataQ (pack bs)).s := by
  induction bs with
  | nil =>
    rw [pack_moments]
    simp [Depth.spin,Quensen.Extreme.productOutcome,Quensen.Extreme.transverse,
      Quensen.Extreme.tvSum,Quensen.Extreme.sumX,Quensen.Extreme.sumY]
  | cons a bs ih =>
    rw [List.map_cons,Depth.spin,secondRaw,ih,crossRaw,pack]
    simp only [dataQ,fuse_second]
    ring

-- ZH 逐个乘积分量的宇称绝对值相乘。凸混合须先混合有符号宇称。
theorem parRaw (bs : List Chunk) :
    Depth.parity (bs.map Chunk.raw) = |par (pack bs)| := by
  induction bs with
  | nil =>
    have f : par empty = 1 := expect_one _
    simp [pack,Depth.parity,f]
  | cons a bs ih =>
    rw [List.map_cons,Depth.parity,ih,pack,fuse_par,abs_mul]
    rfl

-- ZH 粒子数是各非空块的站点数之和，整数嵌到实数保持总和。
theorem sizeRaw (bs : List Chunk) :
    Depth.size (bs.map Chunk.raw) = ((bs.map Chunk.n).sum:ℝ) := by
  induction bs with
  | nil => simp [Depth.size]
  | cons a bs ih =>
    simp only [List.map_cons,List.sum_cons,Depth.size,ih,Nat.cast_add]
    rfl

-- ZH 从任意允许的量子态分块和凸混合产生式（4）的矩见证，所需全部不等式在内部证明。
theorem kProd_to_produced (e : Ensemble N k) :
    Depth.Produced (k:ℝ) (N:ℝ) (4*(out e).s) |signed e| := by
  induction e with
  | tensor bs hn hc =>
    have h := Depth.Produced.tensor (k := (k:ℝ)) (bs.map Chunk.raw) (by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      exact good x (hc x hx))
    rw [sizeRaw,hn,spinRaw,parRaw] at h
    exact h
  | mix a b ha hb hs l r il ir =>
    have tri := abs_add_le (a*signed l) (b*signed r)
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at tri
    have h := Depth.Produced.mix ha hb hs (abs_nonneg _) tri il ir
    change Depth.Produced _ _ (4*(a*(out l).s + b*(out r).s)) _
    rw [show 4*(a*(out l).s + b*(out r).s) = a*(4*(out l).s)+b*(4*(out r).s) by ring]
    exact h

-- ZH 式（4）对 N/2≤k<N 的所有上述分块与有限混合成立，无需强行重分成两块。
theorem eq4 (e : Ensemble N k) (h : N ≤ 2*k) (hu : k < N) :
    (out e).s + k*((N:ℝ)-k)*|signed e|/2 ≤ (N:ℝ)*(N+2)/4 := by
  have b := Depth.eq4 (kProd_to_produced e) (by exact_mod_cast h) (by exact_mod_cast hu.le)
  linarith

-- ZH 代入第 12 粒子扇区给出的两个中心值，排除可由不超过 10 粒子块构成的集合。此命题本身不提供置信度。
theorem exclude10 (e : Ensemble 12 10) (hs : (out e).s = 607/18) (hp : |signed e| = 25/29) : False := by
  have h := eq4 e (by decide) (by decide)
  rw [hs,hp] at h
  norm_num at h

end Register
