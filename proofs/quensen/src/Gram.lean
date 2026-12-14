import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Depth
noncomputable section
open Matrix
open scoped Matrix ComplexOrder
namespace Gram
variable {d : Type} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type) := Matrix d d ℂ

def ev (ρ A : Mat d) : ℝ := (ρ * A).trace.re

-- ZH 迹期望保持加法。
@[simp] theorem ev_add (ρ A B : Mat d) : ev ρ (A+B) = ev ρ A + ev ρ B := by
  simp [ev,mul_add]

-- ZH 迹期望保持减法。
@[simp] theorem ev_sub (ρ A B : Mat d) : ev ρ (A-B) = ev ρ A - ev ρ B := by
  simp [ev,mul_sub]

-- ZH 余下的实数缩放可以移到期望外。
@[simp] theorem ev_scale (ρ A : Mat d) (c : ℝ) : ev ρ (c • A) = c * ev ρ A := by
  simp [ev, mul_smul_comm, Complex.real_smul]

-- ZH 对任意矩阵 A，正半定密度矩阵给出的 A†A 期望非负。
theorem square_pos {ρ : Mat d} (hp : ρ.PosSemidef) (A : Mat d) :
    0 ≤ ev ρ (Aᴴ * A) := by
  unfold ev
  rw [← mul_assoc, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hp.mul_mul_conjTranspose_same A).trace_nonneg).1

-- ZH 任意两个矩阵的加权实内积对称，不要求密度矩阵可逆。
theorem sym {ρ : Mat d} (hp : ρ.PosSemidef) (A B : Mat d) :
    ev ρ (Aᴴ * B) = ev ρ (Bᴴ * A) := by
  have h : (ρ * (Aᴴ * B))ᴴ = (Bᴴ * A) * ρ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hp.isHermitian.eq]
  have e := congrArg (fun M => (Matrix.trace M).re) h
  simp only [trace_conjTranspose,Complex.star_def, Complex.conj_re] at e
  rw [Matrix.trace_mul_comm (Bᴴ * A)] at e
  exact e

def space {ρ : Mat d} (hp : ρ.PosSemidef) : Depth.Space ℝ (Mat d) where
  ip A B := ev ρ (Aᴴ * B)
  sub A B t := A - t • B
  sym := sym hp
  lin := by
    intro A B C t
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,sub_mul,smul_mul_assoc,ev_sub,ev_scale]
  pos := square_pos hp

def refl {ρ : Mat d} (hp : ρ.PosSemidef) (X : Mat d)
    (hX : X.IsHermitian) (sq : X*X=1) : Depth.Reflection (space hp) where
  op A := X*A
  selfAdj := by
    intro A B
    change ev ρ ((X*A)ᴴ * B) = ev ρ (Aᴴ * (X*B))
    rw [conjTranspose_mul,hX.eq,mul_assoc]
  sq := by intro A; rw [← mul_assoc,sq,one_mul]

-- ZH 反对易矩阵左乘在半内积模型中仍然反对易。
theorem anti_left {ρ : Mat d} (hp : ρ.PosSemidef) {A B : Mat d}
    (a : A.IsHermitian) (b : B.IsHermitian) (aa : A*A=1) (bb : B*B=1)
    (h : A*B = -(B*A)) :
    Depth.anti (refl hp A a aa) (refl hp B b bb) := by
  intro X Y
  change ev ρ (Xᴴ * (A*(B*Y))) = -ev ρ (Xᴴ * (B*(A*Y)))
  rw [← mul_assoc A, h, neg_mul, mul_neg, mul_assoc B]
  simp [ev]

-- ZH 对任意归一化正半定密度矩阵，三个反对易的自伴对合的期望平方和不超过一。
theorem ball {ρ : Mat d} (hp : ρ.PosSemidef) (ht : ρ.trace=1)
    (X Y Z : Mat d) (hx : X.IsHermitian) (hy : Y.IsHermitian) (hz : Z.IsHermitian)
    (sx : X*X=1) (sy : Y*Y=1) (sz : Z*Z=1)
    (xy : X*Y = -(Y*X)) (xz : X*Z = -(Z*X)) (yz : Y*Z = -(Z*Y)) :
    ev ρ X ^ 2 + ev ρ Y ^ 2 + ev ρ Z ^ 2 ≤ 1 := by
  have hi : (space hp).ip 1 1=1 := by
    change ev ρ ((1 : Mat d)ᴴ * 1) = 1
    simp [ev,ht]
  have b := Depth.local12 _ _ hi _ _ _ (anti_left hp hx hy sx sy xy)
    (anti_left hp hx hz sx sz xz) (anti_left hp hy hz sy sz yz)
  simpa only [space,refl,conjTranspose_one,one_mul,mul_one] using b

-- ZH 归一化密度矩阵下，任意自伴对合的期望不超过一。
theorem refl_le {ρ : Mat d} (hp : ρ.PosSemidef) (ht : ρ.trace=1)
    (A : Mat d) (ha : A.IsHermitian) (sa : A*A=1) : ev ρ A ≤ 1 := by
  have h := square_pos hp (1-A)
  rw [conjTranspose_sub,ha.eq,conjTranspose_one,sub_mul,one_mul,mul_sub,mul_one,sa,
    ev_sub,ev_sub,ev_sub] at h
  have : ev ρ 1 = 1 := by simp [ev,ht]
  linarith

-- ZH 两个可交换自伴对合 A 和 B 满足 E(A)+E(B)−E(AB)≤1。取 A=XX,B=YY 推出两站点自旋关联界。
theorem pair_le {ρ : Mat d} (hp : ρ.PosSemidef) (ht : ρ.trace=1)
    (A B : Mat d) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (sa : A*A=1) (sb : B*B=1) (ab : B*A=A*B) :
    ev ρ A + ev ρ B - ev ρ (A*B) ≤ 1 := by
  have hh : (1-A)*(1-A) = (1-A)+(1-A) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,sa]; abel
  have kk : (1-B)*(1-B) = (1-B)+(1-B) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,sb]; abel
  have c : (1-B)*(1-A)=(1-A)*(1-B) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,ab,sub_mul,one_mul,mul_sub,mul_one]; abel
  have h := square_pos hp ((1-A)*(1-B))
  rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_sub,conjTranspose_one,
      ha.eq,hb.eq,c,mul_assoc,← mul_assoc (1-B) (1-A),c,
      mul_assoc (1-A) (1-B),kk,← mul_assoc,hh] at h
  have e : ev ρ 1 = 1 := by simp [ev,ht]
  simp only [add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,ev_add,ev_sub] at h
  linarith
end Gram
