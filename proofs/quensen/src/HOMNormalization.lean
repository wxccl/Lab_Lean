import HOMPolynomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace HOMNormalization
open HOMPolynomial Finset Finset.HasAntidiagonal
noncomputable section
set_option maxHeartbeats 1000000

def central (n : ℕ) : ℝ := (2*n).choose n

-- ZH 对任意 n，中央二项式系数满足 (n+1)c(n+1)=2(2n+1)c(n)。
theorem centralStep (n : ℕ) :
    ((n:ℝ)+1) * central (n+1) = 2*(2*(n:ℝ)+1)*central n := by
  have h1 := Nat.add_one_mul_choose_eq (2*n+1) n
  have h2 := Nat.choose_mul_succ_eq (2*n) n
  rw [show 2*n+1+1=2*(n+1) by omega] at h1
  rw [show 2*n+1-n=n+1 by omega] at h2
  have e1 := congrArg (fun x : ℕ => (x : ℝ)) h1
  have e2 := congrArg (fun x : ℕ => (x : ℝ)) h2
  push_cast at e1 e2
  unfold central
  nlinarith only [e1,e2]

def convolution (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, central p.1 * central p.2

-- ZH 对任意 n，两组中央二项式系数在总指标 n 的卷积恰等于 4^n。
theorem centralConvolution (n : ℕ) : convolution n = 4^n := by
  induction n with
  | zero => simp [convolution, central]
  | succ n ih =>
    have factor (q : ℕ) :
        (q : ℝ)*convolution q =
          (∑ p ∈ antidiagonal q, (p.1:ℝ)*central p.1*central p.2) +
          (∑ p ∈ antidiagonal q, (p.2:ℝ)*central p.1*central p.2) := by
      rw [convolution, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have he := congrArg (fun x : ℕ => (x : ℝ)) (mem_antidiagonal.mp hp)
      push_cast at he
      rw [← he]
      ring
    have step : ((n:ℝ)+1)*convolution (n+1) = (4*((n:ℝ)+1))*convolution n := by
      have h₂ (p : ℕ × ℕ) :
          ((p.2:ℝ)+1)*central p.1*central (p.2+1) =
            central p.1*(2*(2*(p.2:ℝ)+1)*central p.2) := by
        rw [show ((p.2:ℝ)+1)*central p.1*central (p.2+1) =
          central p.1*(((p.2:ℝ)+1)*central (p.2+1)) by ring, centralStep]
      rw [← Nat.cast_one, ← Nat.cast_add, factor (n+1),
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, zero_mul, zero_add,
        Nat.cast_add, Nat.cast_one, centralStep, h₂]
      rw [← Finset.sum_add_distrib, convolution, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have he := congrArg (fun x : ℕ => (x : ℝ)) (mem_antidiagonal.mp hp)
      push_cast at he
      rw [← he]
      ring
    apply mul_left_cancel₀ (by positivity : ((n:ℝ)+1) ≠ 0)
    rw [step, ih, pow_succ]
    ring

-- ZH 对任意 n，若样本在所有奇数位都为零，则到 2n 为止的求和恰等于所有偶数位的求和。
theorem evenSupportSum (f : ℕ → ℝ) (hf : ∀ k, f (2*k+1)=0) (n : ℕ) :
    ∑ r ∈ Finset.range (2*n+1), f r = ∑ k ∈ Finset.range (n+1), f (2*k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (∑ r ∈ Finset.range (2*n+1), f r) + f (2*n+1) + f ((2*n+1)+1) := by
        rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      _ = _ := by
        rw [ih, hf, add_zero, show (2*n+1)+1=2*(n+1) by omega]
        exact (Finset.sum_range_succ (fun k => f (2*k)) (n+1)).symm

-- ZH 对任意输入配对数，式（2）分束多项式按实际玻色阶乘权重求得的完整输出平方范数严格为一。
theorem balancedNorm (n : ℕ) : squaredFockNorm (2*n) (balancedOutput n) = 1 := by
  change ∑ r ∈ Finset.range (2*n+1), probability n r = 1
  have odd (k : ℕ) : probability n (2*k+1) = 0 := by
    simp [probability, oddAbsent]
  rw [evenSupportSum _ odd, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k _ => probability n (2*k))]
  have changeSum :
      ∑ p ∈ antidiagonal n, probability n (2*p.1) =
      convolution n * (1/2:ℝ)^(2*n) := by
    rw [convolution, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hh := mem_antidiagonal.mp hp
    have h := arcsineProbability p.1 p.2
    rw [hh] at h
    exact h
  rw [changeSum, centralConvolution, pow_mul, ← mul_pow]
  norm_num

#print axioms centralStep
#print axioms centralConvolution
#print axioms evenSupportSum
#print axioms balancedNorm
end
end HOMNormalization
