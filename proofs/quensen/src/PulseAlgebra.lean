import Dynamics

namespace PulseAlgebra
open Std Lean.Grind
open Dynamics
set_option maxHeartbeats 6000000

section
variable {F : Type} [CommRing F]

/-- A diagonal free propagation, with one phase factor per mode. -/
def free (d : Modes F) (r : Modes F) : Modes F := ⟨d.m*r.m, d.p*r.p, d.a*r.a⟩

/-- The order in which the gates act on a column vector. -/
def runFree (c s u v w x y z : F) (d e : Modes F) (r : Modes F) :=
  outer y z (free e (middle c s w x (free d (outer u v r))))

-- ZH 对任意逻辑输入幅度，两次理想外门之间插入任意两段对角传播，三门后的辅助幅仍严格为零，两个逻辑幅度由右式给出。
theorem transfer (c s u v w x y z m p : F) (d e : Modes F) :
    runFree c s u v w x y z d e ⟨m,p,0⟩ =
    ⟨-y*(e.a*(s*x*(d.p*p) + c*(d.a*(v*m)))),
      e.p*(c*(d.p*p) - s*w*(d.a*(v*m))), 0⟩ := by
  simp [runFree, free, outer, middle, Semiring.mul_zero]

-- ZH 若每个对角因子与其对偶相乘等于一，则对任意两幅度向量，对角传播保持双线性配对。
theorem freePairing (d dc : Modes F) (r q : Modes F)
    (hm : dc.m*d.m=1) (hp : dc.p*d.p=1) (ha : dc.a*d.a=1) :
    dot (free dc q) (free d r) = dot q r := by
  simp only [dot, free]
  grind

-- ZH 若每个驱动和每个自由因子的对偶满足所列单位关系，三门加两段自由传播保持任意态的配对。
theorem runPairing (c s u v w x y z : F) (d dc e ec r q : Modes F)
    (h1 : u*v=1) (h2 : w*x=1) (h3 : y*z=1) (hc : c^2+s^2=1)
    (hdm : dc.m*d.m=1) (hdp : dc.p*d.p=1) (hda : dc.a*d.a=1)
    (hem : ec.m*e.m=1) (hep : ec.p*e.p=1) (hea : ec.a*e.a=1) :
    dot (runFree c s v u x w z y dc ec q) (runFree c s u v w x y z d e r) = dot q r := by
  unfold runFree
  rw [outer_unit _ _ _ _ h3, freePairing _ _ _ _ hem hep hea,
    middle_unit _ _ _ _ _ _ h2 hc, freePairing _ _ _ _ hdm hdp hda,
    outer_unit _ _ _ _ h1]

-- ZH 给定理想外门及对角因子与对偶的单位关系，数差的任意矩阵元由右式给出，只保留第一自由段的逻辑正模式与辅助模式的相对相位。
theorem observable (c s u v w x y z a b m p : F) (d dc e ec : Modes F)
    (h1 : u*v=1) (h2 : w*x=1) (h3 : y*z=1)
    (hdp : dc.p*d.p=1) (hda : dc.a*d.a=1)
    (hep : ec.p*e.p=1) (hea : ec.a*e.a=1) :
    diff (runFree c s v u x w z y dc ec ⟨a,b,0⟩) (runFree c s u v w x y z d e ⟨m,p,0⟩) =
    (c^2-s^2)*(b*p-a*m) - 2*c*s*(u*x*dc.a*d.p*a*p + v*w*d.a*dc.p*b*m) := by
  rw [transfer, transfer]
  simp only [diff]
  grind

-- ZH 中间门关闭时数差回拉保持纵向测量；两次交换的首模式振幅仍含相因子。
theorem noMixing (u v w x y z a b m p : F) (d dc e ec : Modes F)
    (h1 : u*v=1) (h2 : w*x=1) (h3 : y*z=1)
    (hdp : dc.p*d.p=1) (hda : dc.a*d.a=1)
    (hep : ec.p*e.p=1) (hea : ec.a*e.a=1) :
    diff (runFree 1 0 v u x w z y dc ec ⟨a,b,0⟩) (runFree 1 0 u v w x y z d e ⟨m,p,0⟩)
        = b*p-a*m ∧
    (runFree 1 0 u v w x y z d e ⟨m,p,0⟩).m = -y*(e.a*(d.a*(v*m))) := by
  constructor
  · rw [observable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hdp hda hep hea]
    grind
  · simp only [transfer]
    grind

end

section
variable {R : Type} [Semiring R]

-- ZH 若单位算符分解为 WW† 加余项 P，则真实二阶回拉等于回拉算符的平方加辅助项 W†MPMW。
theorem leakageIdentity (w adj m p : R) (hp : 1 = w*adj+p) :
    adj * (m*m) * w = (adj*m*w)*(adj*m*w) + adj*m*p*m*w := by
  calc
    adj * (m*m) * w = adj*m*1*m*w := by simp [Semiring.mul_one, Semiring.mul_assoc]
    _ = adj*m*(w*adj+p)*m*w := by rw [← hp]
    _ = _ := by
      simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.mul_assoc]

-- ZH 对任意同型方阵代数，若 M 与 A 通过 W 交织，则对每个非负整数次幂仍交织。
theorem powerIntertwines (m a w : R) (h : m*w=w*a) (k : Nat) :
    m^k*w=w*a^k := by
  induction k with
  | zero => simp [Semiring.pow_zero, Semiring.mul_one, Semiring.one_mul]
  | succ k ih =>
    calc
      m^(k+1)*w = m^k*(m*w) := by rw [Semiring.pow_succ, Semiring.mul_assoc]
      _ = (m^k*w)*a := by rw [h, Semiring.mul_assoc]
      _ = w*a^(k+1) := by rw [ih, Semiring.pow_succ, Semiring.mul_assoc]
end

#print axioms transfer
#print axioms freePairing
#print axioms runPairing
#print axioms observable
#print axioms noMixing
#print axioms leakageIdentity
#print axioms powerIntertwines
end PulseAlgebra
