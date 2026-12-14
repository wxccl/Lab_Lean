import Physical
import Casimir
import ExtremeAnalytic
noncomputable section
open Matrix Physical
open scoped Matrix Kronecker ComplexOrder BigOperators
namespace Register
set_option maxHeartbeats 1600000
abbrev Q := Quensen.Extreme.Outcome ℝ
abbrev B := Quensen.Extreme.Block ℝ
open Quensen.Extreme

-- ZH 一个非空块仅提供大小和任意该大小的密度态。
structure Chunk where
  n : ℕ
  pos : 0 < n
  state : MState (Basis n)

-- ZH 记录块的实际希尔伯特基、密度矩阵、三方向的集体自旋及纵向宇称。
structure Sys where
  d : Type
  idxFin : Fintype d
  idxDec : DecidableEq d
  ρ : @MState d idxFin idxDec
  op : Axis → Matrix d d ℂ
  herm : ∀ a, (op a).IsHermitian
  P : Matrix d d ℂ
  ph : P.IsHermitian

attribute [instance] Sys.idxFin Sys.idxDec

def Chunk.sys (b : Chunk) : Sys where
  d := Basis b.n
  idxFin := inferInstance
  idxDec := inferInstance
  ρ := b.state
  op a := J a b.n
  herm a := J_hermitian a b.n
  P := parity .z b.n
  ph := parity_hermitian .z b.n

def empty : Sys where
  d := PUnit
  idxFin := inferInstance
  idxDec := inferInstance
  ρ := default
  op _ := 0
  herm _ := isHermitian_zero
  P := 1
  ph := isHermitian_one

-- ZH 组合两个寄存器用 Physlib 的密度矩阵张量积，自旋取张量和，宇称取张量积。
def fuse (u v : Sys) : Sys where
  d := u.d × v.d
  idxFin := inferInstance
  idxDec := inferInstance
  ρ := u.ρ.prod v.ρ
  op a := u.op a ⊗ₖ (1 : Matrix v.d v.d ℂ) + (1 : Matrix u.d u.d ℂ) ⊗ₖ v.op a
  herm a := (hermitian_kronecker (u.herm a) isHermitian_one).add
    (hermitian_kronecker isHermitian_one (v.herm a))
  P := u.P ⊗ₖ v.P
  ph := hermitian_kronecker u.ph v.ph

def mean (u : Sys) (a : Axis) := expect u.ρ (u.op a)
def second (u : Sys) (a : Axis) := expect u.ρ (u.op a * u.op a)
def par (u : Sys) := expect u.ρ u.P
def dataQ (u : Sys) : Q := ⟨second u .x + second u .y,mean u .x,mean u .y,mean u .z,second u .z⟩

-- ZH 直积态的纵向宇称为块宇称的乘积，混合在外层另行处理。
theorem fuse_par (u v : Sys) : par (fuse u v) = par u * par v :=
  expect_prod _ _ u.ph v.ph

-- ZH 直积态的集体自旋均值是两个寄存器中各自均值的和。
theorem fuse_mean (u v : Sys) (a : Axis) : mean (fuse u v) a = mean u a + mean v a := by
  change expect (u.ρ.prod v.ρ) (u.op a ⊗ₖ (1 : Matrix v.d v.d ℂ) +
    (1 : Matrix u.d u.d ℂ) ⊗ₖ v.op a) = _
  rw [expect_add,expect_prod _ _ (u.herm a) isHermitian_one,
    expect_prod _ _ isHermitian_one (v.herm a),expect_one,expect_one,mul_one,one_mul]
  rfl

-- ZH 逐项展开平方给出两个块的二阶矩与两倍交叉项，绝无分解混合态边缘的步骤。
theorem fuse_second (u v : Sys) (a : Axis) :
    second (fuse u v) a = second u a + second v a + 2 * mean u a * mean v a := by
  have hh (t : Sys) : (t.op a * t.op a).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul,(t.herm a).eq]
  change expect (u.ρ.prod v.ρ) ((u.op a ⊗ₖ (1 : Matrix v.d v.d ℂ) +
    (1 : Matrix u.d u.d ℂ) ⊗ₖ v.op a) * (u.op a ⊗ₖ (1 : Matrix v.d v.d ℂ) +
    (1 : Matrix u.d u.d ℂ) ⊗ₖ v.op a)) = _
  simp only [add_mul,mul_add,← mul_kronecker_mul,one_mul,mul_one,expect_add,
    expect_prod _ _ (hh u) isHermitian_one,expect_prod _ _ isHermitian_one (hh v),
    expect_prod _ _ (u.herm a) (v.herm a),expect_one,mean,second]
  ring

def pack : List Chunk → Sys
  | [] => empty
  | b::bs => fuse b.sys (pack bs)

def Chunk.raw (b : Chunk) : Depth.Block ℝ := Collective.obs b.state.m
def Chunk.m (b : Chunk) : B :=
  ⟨b.n,b.raw.x,b.raw.y,(dataQ b.sys).s,mean b.sys .z,second b.sys .z⟩

-- ZH 规范化沿 x 的一阶矩乘块自旋长等于密度态上的真实 Jx 期望。
theorem mx (b : Chunk) : b.m.j * b.m.x = mean b.sys .x := by
  change (b.n:ℝ) / 2 * (expect b.state (twiceJ .x b.n) / b.n) = expect b.state (J .x b.n)
  rw [twiceJ_exp]
  have h : (b.n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
  field_simp

-- ZH 沿 y 的同一归一化关系。
theorem my (b : Chunk) : b.m.j * b.m.y = mean b.sys .y := by
  change (b.n:ℝ) / 2 * (expect b.state (twiceJ .y b.n) / b.n) = expect b.state (J .y b.n)
  rw [twiceJ_exp]
  have h : (b.n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
  field_simp

-- ZH 实际张量积的五个期望与用于极值证明的矩组逐个一致，包含扣去纵向均值后的方差。
theorem pack_moments (bs : List Chunk) : dataQ (pack bs) = productOutcome (bs.map Chunk.m) := by
  induction bs with
  | nil =>
    have h0 : second empty .x = 0 ∧ second empty .y = 0 ∧ second empty .z = 0 ∧
        mean empty .x = 0 ∧ mean empty .y = 0 ∧ mean empty .z = 0 := by
      have f (a : Axis) : second empty a = 0 := by
        change expect empty.ρ ((0 : Matrix empty.d empty.d ℂ) * (0 : Matrix empty.d empty.d ℂ)) = 0
        rw [zero_mul,expect_zero]
      exact ⟨f _,f _,f _,expect_zero _,expect_zero _,expect_zero _⟩
    simp [dataQ,pack,h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2.1,h0.2.2.2.2.2,
      productOutcome,transverse,tvSum,sumX,sumY,totalZ,totalV]
  | cons b bs ih =>
    let t := bs.map Chunk.m
    have hs : second (pack bs) .x + second (pack bs) .y = tvSum t + (sumX t)^2 + (sumY t)^2 :=
      congrArg Outcome.s ih
    have hx : mean (pack bs) .x = sumX t := congrArg Outcome.x ih
    have hy : mean (pack bs) .y = sumY t := congrArg Outcome.y ih
    have hz : mean (pack bs) .z = totalZ t := congrArg Outcome.z ih
    have hw : second (pack bs) .z = totalV t + (totalZ t)^2 := congrArg Outcome.z2 ih
    have bx := mx b
    have byy := my b
    rw [List.map_cons,pack]
    change dataQ (fuse b.sys (pack bs)) = productOutcome (b.m :: t)
    simp only [dataQ,fuse_mean,fuse_second,productOutcome,transverse,tvSum,sumX,sumY,totalZ,totalV,
      List.map_cons,List.sum_cons]
    congr 1
    · change _ = b.m.tv + tvSum t + (b.m.j*b.m.x + sumX t)^2 + (b.m.j*b.m.y + sumY t)^2
      rw [hx,hy,← bx,← byy]
      have hb : b.m.s = second b.sys .x + second b.sys .y := rfl
      unfold Block.tv Block.t
      rw [hb]
      linarith
    · exact congrArg₂ (· + ·) bx.symm hx
    · exact congrArg₂ (· + ·) byy.symm hy
    · exact congrArg (mean b.sys .z + ·) hz
    · change _ = b.m.v + totalV t + (b.m.z + totalZ t)^2
      rw [hz,hw]
      change second b.sys .z + _ + _ = second b.sys .z - mean b.sys .z ^ 2 + _ +
        (mean b.sys .z + totalZ t)^2
      ring

end Register
