import Dynamics
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace HOMPolynomial
open Polynomial
noncomputable section
set_option maxHeartbeats 1200000

/-- In total degree N, X^r represents the homogeneous monomial with r plus particles. -/
def fockWeight (N r : ℕ) : ℝ := (r.factorial : ℝ) * ((N-r).factorial : ℝ)
def fockMonomial (N r : ℕ) : ℝ[X] :=
  C ((Real.sqrt (fockWeight N r))⁻¹) * X^r
def squaredFockNorm (N : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ r ∈ Finset.range (N+1), p.coeff r ^ 2 * fockWeight N r

-- ZH 对任意两个自然计数参数，阶乘权重严格为正。
theorem fockWeightPos (N r : ℕ) : 0 < fockWeight N r :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

-- ZH 对任意总粒子数 N 和有效正模计数 r，按阶乘权重定义的归一化玻色单项式具有单位平方范数。
theorem fockMonomialUnit (N r : ℕ) (hr : r ≤ N) :
    squaredFockNorm N (fockMonomial N r) = 1 := by
  unfold squaredFockNorm
  rw [Finset.sum_eq_single r]
  · have hp := fockWeightPos N r
    simp only [fockMonomial, coeff_C_mul_X_pow, eq_self, ite_true]
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · intro b _ hb
    simp [fockMonomial, hb]
  · intro cannot
    exact (cannot (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).elim

def raw (n : ℕ) : ℤ[X] := (1-X^2)^n

-- ZH 对任意配对数和任意输出幂次，旧整数递归给出的系数等于真实多项式 (1−X²)^n 的该次系数。
theorem coeffRaw (n r : ℕ) : (raw n).coeff r = Dynamics.out n r := by
  induction n generalizing r with
  | zero => simp [raw, Dynamics.out, Polynomial.coeff_one]
  | succ n ih =>
    have poly : raw (n+1) = raw n - raw n * X^2 := by
      simp [raw, pow_succ, mul_sub]
    rw [poly, coeff_sub, coeff_mul_X_pow', ih]
    rcases r with _ | _ | r
    · norm_num [Dynamics.out, Dynamics.minus, Dynamics.plus, Dynamics.shift]
    · norm_num [Dynamics.out, Dynamics.minus, Dynamics.plus, Dynamics.shift]
    · rw [Dynamics.out, Dynamics.cancellation]
      have hs : 2 ≤ r+2 := by omega
      simp [hs, ih]

def bsScale : ℝ := (Real.sqrt 2)⁻¹

/-- Degree 2n uses the homogeneous chart X_minus=1 and X_plus=X.
    The two input creation operators become bsScale(1+X) and bsScale(1-X). -/
def balancedOutput (n : ℕ) : ℝ[X] :=
  C ((n.factorial : ℝ)⁻¹) * (C bsScale * (1+X))^n * (C bsScale * (1-X))^n

abbrev TwoMode := MvPolynomial (Fin 2) ℝ

def twinInput (n : ℕ) : TwoMode :=
  MvPolynomial.C ((n.factorial : ℝ)⁻¹) *
    (MvPolynomial.X 0)^n * (MvPolynomial.X 1)^n

def modeSubstitution : TwoMode →+* TwoMode :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun r =>
    MvPolynomial.C bsScale *
      (if r = 0 then MvPolynomial.X 0 + MvPolynomial.X 1
       else MvPolynomial.X 0 - MvPolynomial.X 1)

def homogeneousChart : TwoMode →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C fun r => if r = 0 then 1 else X

-- ZH 对任意配对数，真实二变量多项式施加理想分束代换后，在固定总次数的图表中恰还原为用于计算占据系数的一变量多项式。
theorem homogeneousBridge (n : ℕ) :
    homogeneousChart (modeSubstitution (twinInput n)) = balancedOutput n := by
  simp [homogeneousChart, modeSubstitution, twinInput, balancedOutput, MvPolynomial.eval₂_sub]

-- ZH 任意 n 对的理想平衡分束多项式，等于旧整数多项式乘以由两次半分束和输入归一化给出的系数。
theorem balancedFactor (n : ℕ) :
    balancedOutput n = C (((1/2 : ℝ)^n)/(n.factorial : ℝ)) * (raw n).map (Int.castRingHom ℝ) := by
  have h : bsScale^2=(1/2 : ℝ) := by
    rw [bsScale, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have split : (C bsScale * (1+X)) * (C bsScale * (1-X)) =
      (C (1/2 : ℝ) * (1-X^2) : ℝ[X]) := by
    rw [← h, C_pow]
    ring
  unfold balancedOutput raw
  rw [mul_assoc, ← mul_pow, split, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  simp only [div_eq_mul_inv]
  rw [mul_comm ((↑n.factorial : ℝ)⁻¹)]

-- ZH 任意配对数 n 的平衡分束输出，其每个奇数幂系数严格为零。
theorem oddAbsent (n r : ℕ) : (balancedOutput n).coeff (2*r+1) = 0 := by
  rw [balancedFactor, coeff_C_mul, coeff_map, coeffRaw, Dynamics.odd_amplitude]
  simp

def fockAmplitude (n r : ℕ) : ℝ :=
  (balancedOutput n).coeff r * Real.sqrt (fockWeight (2*n) r)

-- ZH 对任意输入配对数 n，分束多项式的次数至多为总粒子数 2n。
theorem totalDegree (n : ℕ) : (balancedOutput n).natDegree ≤ 2*n := by
  rw [balancedFactor]
  simp only [raw, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  apply (Polynomial.natDegree_mul_le).trans
  simp only [Polynomial.natDegree_C, zero_add]
  have h := Polynomial.natDegree_sub_le (1 : ℝ[X]) (X^2)
  simp only [Polynomial.natDegree_one, Polynomial.natDegree_X_pow, max_eq_right (Nat.zero_le _)] at h
  simpa [Nat.mul_comm] using Polynomial.natDegree_pow_le_of_le n h

-- ZH 对任意输入配对数 n，分束输出按归一玻色基矢的振幅展开。每个正模数从零到 2n 的项均在展开中，奇数项由 oddAbsent 的零系数剔除。
theorem fockExpansion (n : ℕ) :
    balancedOutput n = ∑ r ∈ Finset.range (2*n+1),
      C (fockAmplitude n r) * fockMonomial (2*n) r := by
  calc
    _ = ∑ r ∈ Finset.range (2*n+1), C ((balancedOutput n).coeff r) * X^r :=
      Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (totalDegree n))
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [fockAmplitude, fockMonomial, ← mul_assoc, ← C_mul]
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (fockWeightPos _ _)), mul_one]

-- ZH 旧工程的整数阶乘等于真实自然数阶乘嵌入整数后的值。
theorem facBridge (n : ℕ) : Dynamics.fac n = (n.factorial : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Dynamics.fac, Nat.factorial_succ, ih, Nat.cast_succ]

-- ZH 旧工程的整数 Pascal 递推系数等于真实二项式系数嵌入整数后的值。
theorem pascalBridge (n r : ℕ) : Dynamics.pascal n r = (n.choose r : ℤ) := by
  induction n generalizing r with
  | zero => cases r <;> simp [Dynamics.pascal]
  | succ n ih =>
    cases r with
    | zero => simp [Dynamics.pascal]
    | succ r => simp [Dynamics.pascal, Nat.choose_succ_succ, ih, add_comm]

def probability (n r : ℕ) := (balancedOutput n).coeff r ^ 2 * fockWeight (2*n) r

-- ZH 对任意输入配对数和正模输出计数，模型概率等于展开在归一玻色基中的振幅平方。
theorem amplitudeProbability (n r : ℕ) : fockAmplitude n r ^ 2 = probability n r := by
  simp [fockAmplitude, probability, mul_pow, Real.sq_sqrt (fockWeightPos _ _).le]

-- ZH 对任意两个非负半输出计数 k、l，输入各含 k+l 个粒子的理想平衡分束在偶数输出 2k、2l 的占据概率恰为式（3）。
theorem arcsineProbability (k l : ℕ) :
    probability (k+l) (2*k) =
      ((2*k).choose k : ℝ) * ((2*l).choose l : ℝ) * (1/2 : ℝ)^(2*(k+l)) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Dynamics.eq3 k l)
  push_cast [facBridge, pascalBridge] at h
  have hn : ((k+l).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k+l)).ne'
  unfold probability fockWeight
  rw [balancedFactor, coeff_C_mul, coeff_map, coeffRaw]
  change ((((1/2 : ℝ)^(k+l))/((k+l).factorial : ℝ) * (Dynamics.out (k+l) (2*k) : ℝ))^2 *
      (((2*k).factorial : ℝ) * ((2*(k+l)-2*k).factorial : ℝ))) = _
  rw [show 2*(k+l)-2*k=2*l by omega]
  calc
    _ = (((1/2 : ℝ)^(k+l))^2) *
        ((Dynamics.out (k+l) (2*k) : ℝ)^2 * ((2*k).factorial : ℝ) * ((2*l).factorial : ℝ)) /
        ((k+l).factorial : ℝ)^2 := by ring
    _ = _ := by
      rw [h, ← pow_mul, Nat.mul_comm (k+l) 2]
      field_simp

#print axioms fockMonomialUnit
#print axioms fockWeightPos
#print axioms coeffRaw
#print axioms homogeneousBridge
#print axioms balancedFactor
#print axioms oddAbsent
#print axioms totalDegree
#print axioms fockExpansion
#print axioms facBridge
#print axioms pascalBridge
#print axioms amplitudeProbability
#print axioms arcsineProbability
end
end HOMPolynomial
