import Registers
import Uncertainty
import PhysicalExt
import ExtremeSupport
noncomputable section
open Matrix Physical
open scoped Matrix Kronecker ComplexOrder BigOperators
namespace Register
set_option maxHeartbeats 1600000
open Quensen.Extreme
variable {N k : ℕ}

-- ZH 给定任意非空量子块，式（12）与总角动量界为该块推出旧版全部 Depth 条件。
theorem good (b : Chunk) (hc : b.n ≤ k) : Depth.Good (k:ℝ) b.raw :=
  Collective.physicalGood b.state.psd b.state.tr' b.pos hc

-- ZH 把真实块 x,y 两均值的平方和从 J 单位转换到规范化坐标。
theorem trueT (b : Chunk) : b.m.j ^ 2 * b.m.t =
    expect b.state (J .x b.n)^2 + expect b.state (J .y b.n)^2 := by
  unfold Block.t
  rw [mul_add,← mul_pow,← mul_pow,mx,my]
  rfl

-- ZH 密度态给出的 Casimir 界包含所有总自旋扇区。
theorem trueCasimir (b : Chunk) : b.m.s + b.m.z2 ≤ b.m.j * (b.m.j + 1) := by
  have h := Collective.casimir b.state.psd b.state.tr'
  change expect b.state (twiceJ .x b.n * twiceJ .x b.n) +
    expect b.state (twiceJ .y b.n * twiceJ .y b.n) +
    expect b.state (twiceJ .z b.n * twiceJ .z b.n) ≤ (b.n:ℝ)*(b.n+2) at h
  rw [twiceJ_sq_exp,twiceJ_sq_exp,twiceJ_sq_exp] at h
  change expect b.state (J .x b.n * J .x b.n) + expect b.state (J .y b.n * J .y b.n) +
    expect b.state (J .z b.n * J .z b.n) ≤ (b.n:ℝ)/2 * ((b.n:ℝ)/2+1)
  linarith

-- ZH 每块的 Bloch 球界、Casimir 界、奇偶谱和方差非负都由物理态推出。
theorem conditions (b : Chunk) (hc : b.n ≤ k) : BlockConditions k b.m := by
  refine ⟨b.pos,hc,?_,trueCasimir b,zLower b.state,variance_nonneg b.state (J_hermitian .z _)⟩
  have h := (good b hc).complement
  change b.raw.x ^ 2 + b.raw.y ^ 2 ≤ 1
  linarith [sq_nonneg b.raw.p]

-- ZH 由实际密度态和算符对易关系推出每块所需 Robertson 数据。取两个横向方差之和。
theorem robertsonData (b : Chunk) : RobertsonData b.m := by
  refine ⟨b.m.s-b.m.j^2*b.m.t,?_,?_⟩
  · rw [trueT]
    have h := Collective.spin_uncertainty b.state
    rw [S,expect_add] at h
    exact h
  · unfold Block.v
    linarith [trueCasimir b,sq_nonneg b.m.z]

-- ZH 式（25）取上界方向。输入为任意块的物理密度矩阵，不要求完全对称或纯态。
theorem eq25 (b : Chunk) : b.m.s ≤ rBound b.n :=
  (block_rBound (conditions b (le_refl _))).1

-- ZH N 固定，任意分块的每块不大于 k，允许不同分块方式的有限凸混合。
inductive Ensemble (N k : ℕ) where
  | tensor (bs : List Chunk) (size : (bs.map Chunk.n).sum = N) (cap : ∀ b ∈ bs, b.n ≤ k)
  | mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (l r : Ensemble N k)

def out : Ensemble N k → Q
  | .tensor bs _ _ => dataQ (pack bs)
  | .mix a b _ _ _ l r => weightedOutcome a b (out l) (out r)

def signed : Ensemble N k → ℝ
  | .tensor bs _ _ => par (pack bs)
  | .mix a b _ _ _ l r => a * signed l + b * signed r

-- ZH 从量子块分解得到极值矩模型的凭证，逐个叶节点使用张量积期望恒等式。
theorem toExtreme {L : B → Prop} (h : ∀ b : Chunk, b.n ≤ k → L b.m) (e : Ensemble N k) :
    Produced L N k (out e) := by
  induction e with
  | tensor bs hn hc =>
    rw [out,pack_moments]
    refine .tensor _ ?_ ?_ ?_
    · simpa [sizes,List.map_map,Function.comp_def,Chunk.m] using hn
    · intro b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      exact conditions x (hc x hx)
    · intro b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      exact h x (hc x hx)
  | mix a b ha hb hs l r il ir => exact .mix ha hb hs il ir

-- ZH 式（27）对上述任意分块混合成立。零纵向二阶矩足够，不用外加横向零均值。
theorem eq27 (e : Ensemble N k) (hk : 0 < k) (hz : (out e).z2 = 0) : (out e).s ≤ xBound N k :=
  support27_robertson hk (toExtreme (fun b _ => robertsonData b) e) hz

-- ZH 从态推出式（22）、（23）的两条可证下界，不声称等于文中的一般自旋最优函数。
theorem conservative (e : Ensemble N k) (hk : 0 < k) (hkn : k < N) (u : ℝ) (hu : u ≤ 1) :
    (spinLength N : ℝ)*tangent (spinLength k) u (u22 N k (out e).s) ≤ (out e).v ∧
    (spinLength N : ℝ)*tangent (spinLength k) u (u23 N k (out e).s) ≤ (out e).v :=
  robertson_mixed hk hkn u hu (toExtreme (fun b _ => robertsonData b) e)

end Register
