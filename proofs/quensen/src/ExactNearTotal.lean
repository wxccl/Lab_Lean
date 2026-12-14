import TrialThree
import VarianceBudget
import PhysicalDicke

noncomputable section
open OriginalSpin Quensen.Extreme
namespace Quensen.ExactNear
set_option maxHeartbeats 2000000

-- ZH 奇偶修正不使单块贡献 R 变成负数。
theorem rBound_nonnegative (n : ℕ) : 0 ≤ (rBound n:ℝ) := by
  rw [rBound_formula]
  change 0 ≤ (n:ℝ)/2*((n:ℝ)/2+1)-((n%2:ℕ):ℝ)/4
  have h : ((n%2:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mod_le n 2
  nlinarith only [h,Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]

-- ZH 展开商余公式，至少一个偶数满块给 X 提供 K(K+1) 的贡献。
theorem fullBlock_le_x {N K : ℕ} (hK : 0<K) (hN : 2*K≤N) :
    (K:ℝ)*(K+1) ≤ (xBound N (2*K):ℝ) := by
  have hk : 0<2*K := by omega
  have q : 1 ≤ N/(2*K) := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hN)
  have qR : (1:ℝ) ≤ ((N/(2*K) : ℕ):ℝ) := by exact_mod_cast q
  have hX : (xBound N (2*K):ℝ) = ((N/(2*K):ℕ):ℝ)*rBound (2*K)+rBound (N%(2*K)) := by
    unfold xBound rBound x4
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring
  have hR : (rBound (2*K):ℝ) = (K:ℝ)*(K+1) := by
    rw [rBound_formula,show (2*K)%2=0 by omega]
    change (((2*K:ℕ):ℝ)/2)*(((2*K:ℕ):ℝ)/2+1)-0/4 = _
    push_cast
    ring
  rw [hX,hR]
  have a := mul_le_mul_of_nonneg_right qR (by positivity : 0≤(K:ℝ)*(K+1))
  linarith [rBound_nonnegative (N%(2*K))]

-- ZH 若 N≥10、k=2K 且 1≤N−k≤2，任意 k 可生成密度态在式（23）的完整合法域满足原式。
-- 用真实试探态给原极小值上界，再与物理方差预算比较，不要求 G 凸。
theorem original23_even_near_total {N K : ℕ} {ρ : MState (Physical.Basis N)}
    (hn : 10≤N) (hkN : 2*K<N) (hclose : N≤2*K+2) (h : Register.KP (2*K) ρ)
    (hu : 0≤u23 N (2*K) (Physical.S ρ)) :
    let u := u23 N (2*K) (Physical.S ρ)
    u≤1 ∧ (spinLength N : ℝ)*G (2*K) u ≤ Physical.V ρ := by
  dsimp only
  let J : ℝ := spinLength N
  let u : ℝ := u23 N (2*K) (Physical.S ρ)
  let V := Physical.V ρ
  let S := Physical.S ρ
  let X : ℝ := xBound N (2*K)
  have hK : 0<K := by omega
  have J5 : 5≤J := by
    have hN : (10:ℝ)≤N := by exact_mod_cast hn
    change 5≤(N:ℝ)/2
    linarith
  have J0 : 0<J := by linarith
  have K0 : (0:ℝ)<K := by exact_mod_cast hK
  have KJ : (K:ℝ)≤J := by
    have he : ((2*K:ℕ):ℝ) ≤ N := by exact_mod_cast hkN.le
    push_cast at he
    change (K:ℝ)≤(N:ℝ)/2
    linarith
  have JK : J≤(K:ℝ)+1 := by
    have z : (N:ℝ)≤((2*K+2:ℕ):ℝ) := by exact_mod_cast hclose
    push_cast at z
    change (N:ℝ)/2≤(K:ℝ)+1
    linarith
  have hX : J*(J-1)≤X := by
    have r := fullBlock_le_x hK hkN.le
    have m := mul_nonneg (show 0≤(K:ℝ)+1-J by linarith) (show 0≤(K:ℝ)+J by positivity)
    linarith only [m,r]
  have hS : S ≤ J*(J+1) := by
    have p := Physical.physical_rBound ρ
    rw [rBound_formula] at p
    exact p.trans (sub_le_self _ (by positivity))
  have hUV : u*J^2 = S-X := div_mul_cancel₀ _ (pow_ne_zero 2 J0.ne')
  have uJ : u*J≤2 := by
    apply le_of_mul_le_mul_right _ J0
    linarith only [hUV,hS,hX]
  have uMax : u≤2/5 := by
    have p := mul_le_mul_of_nonneg_left J5 hu
    linarith only [p,uJ]
  have lower : 25/36*u≤V := by
    have budget := density_budget (show 0<2*K by omega) h
    change S ≤ X + (J+1)^2 * V at budget
    have sq : 25/36*(J+1)^2≤J^2 := by
      nlinarith only [mul_nonneg (show 0≤J-5 by linarith) (show 0≤11*J+5 by positivity)]
    have m := mul_le_mul_of_nonneg_right sq hu
    apply le_of_mul_le_mul_right _ (by positivity : 0<(J+1)^2)
    linarith only [budget,hUV,m]
  let v : ℝ := (25/36)*((K:ℝ)/J)*u
  have v0 : 0≤v := mul_nonneg (mul_nonneg (by norm_num) (div_nonneg K0.le J0.le)) hu
  have vBound : v≤5/18 := by
    have hr := (div_le_one J0).mpr KJ
    have hl : v≤25/36*u := by
      unfold v
      linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num : (0:ℝ)≤25/36) hu)]
    linarith only [hl,uMax]
  have vJ : J*v = 25/36*(K:ℝ)*u := by
    unfold v
    field_simp
  have vCap : (K:ℝ)^2*u ≤ 2*(K:ℝ)*(K+1)*v*(1-v) := by
    have p : (K:ℝ)*u ≤ 2*J*v*(1-v) := by
      have c : 1≤2*(25/36)*(1-v) := by linarith
      have z := mul_le_mul_of_nonneg_right c (mul_nonneg K0.le hu)
      have y : 2*J*v*(1-v) = 2*(25/36*(K:ℝ)*u)*(1-v) := by
        rw [←vJ]; ring
      linarith only [z,y]
    have q := mul_le_mul_of_nonneg_right JK (mul_nonneg v0 (by linarith : 0≤1-v))
    have s : (K:ℝ)*u ≤ 2*(K+1)*v*(1-v) := by linarith only [p,q]
    linarith only [mul_le_mul_of_nonneg_left s K0.le]
  have upper := mul_le_mul_of_nonneg_left (G_trial hK hu v0 (by linarith) vCap) J0.le
  have e : J*(v/(K:ℝ)) = 25/36*u := by
    rw [←mul_div_assoc,vJ]
    field_simp
  rw [e] at upper
  exact ⟨by linarith,upper.trans lower⟩

local instance : DecidableEq (Physical.Basis 12) := Physical.basisDecidableEq 12

-- ZH 十二粒子、块上限十，是上述原式（23）数学定理的一个完整合法域实例。
theorem original23_twelve_ten {ρ : MState (Physical.Basis 12)} (h : Register.KP 10 ρ)
    (hu : 0≤u23 12 10 (Physical.S ρ)) :
    u23 12 10 (Physical.S ρ)≤1 ∧ 6*G 10 (u23 12 10 (Physical.S ρ))≤Physical.V ρ := by
  have t := original23_even_near_total (N:=12) (K:=5) (by decide) (by decide) (by decide) h hu
  change u23 12 10 (Physical.S ρ)≤1 ∧ ((12:ℝ)/2)*G 10 (u23 12 10 (Physical.S ρ))≤Physical.V ρ at t
  norm_num at t
  exact t

-- ZH 十二粒子、块上限十在 u22∈[0,2/15] 时，原式（22）由 u22≤u23 与已证的单调性推出。
theorem original22_twelve_ten_low {ρ : MState (Physical.Basis 12)} (h : Register.KP 10 ρ)
    (hu : 0≤u22 12 10 (Physical.S ρ)) (hu1 : u22 12 10 (Physical.S ρ)≤2/15) :
    6 * G 10 (u22 12 10 (Physical.S ρ)) ≤ Physical.V ρ := by
  have hu22 (S : ℝ) : u22 12 10 S = (S-36)/6 := by norm_num [u22,spinLength]
  have hX : x4 12 10 = 128 := by decide +kernel
  have hu23 (S : ℝ) : u23 12 10 S = (S-32)/36 := by norm_num [u23,xBound,spinLength,hX]
  have hle : u22 12 10 (Physical.S ρ) ≤ u23 12 10 (Physical.S ρ) := by
    simp only [hu22,hu23] at hu1 ⊢
    linarith
  obtain ⟨hs,hv⟩ := original23_twelve_ten h (hu.trans hle)
  exact (mul_le_mul_of_nonneg_left (G_mono hle hs) (by norm_num : (0:ℝ)≤6)).trans hv

#print axioms original23_even_near_total
#print axioms original23_twelve_ten
#print axioms original22_twelve_ten_low
end Quensen.ExactNear
