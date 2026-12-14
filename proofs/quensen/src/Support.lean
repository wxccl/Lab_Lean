import Global
noncomputable section
open Physical Matrix
open scoped Matrix BigOperators MatrixOrder ComplexOrder
namespace Register
open Quensen.Extreme
set_option maxHeartbeats 1600000
variable {n k : ℕ}

-- ZH 任意混态的纵向二阶矩为零，当且仅当其密度矩阵像空间位于 Jz 的核中。
theorem zero_support (ρ : MState (Basis n)) :
    expect ρ (J .z n * J .z n) = 0 ↔ J .z n * ρ.m = 0 := by
  let Z := J .z n
  have hZ := (J_hermitian .z n).eq
  have hh : (Z*Z).IsHermitian := by
    unfold IsHermitian Z
    rw [conjTranspose_mul,hZ]
  have hr := trace_real ρ.Hermitian hh
  change expectMatrix ρ.m (Z*Z) = 0 ↔ Z*ρ.m = 0
  constructor
  · intro h
    have hc : (ρ.m * (Z*Z)).trace = 0 := by
      rw [← hr,show (ρ.m * (Z*Z)).trace.re = 0 from h,Complex.ofReal_zero]
    rw [← mul_assoc,trace_mul_cycle] at hc
    obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ρ.psd.nonneg
    rw [star_eq_conjTranspose] at hY
    have he : (Y*Z)ᴴ * (Y*Z) = Z*ρ.m*Z := by
      rw [conjTranspose_mul,show Zᴴ=Z from hZ,hY,mul_assoc,mul_assoc,mul_assoc]
    rw [← he,trace_conjTranspose_mul_self_eq_zero_iff] at hc
    have hd : Z * Yᴴ = 0 := by
      rw [← show (Y*Z)ᴴ = Z*Yᴴ by rw [conjTranspose_mul,show Zᴴ=Z from hZ],hc,conjTranspose_zero]
    rw [hY,← mul_assoc,hd,zero_mul]
  · intro h
    unfold expectMatrix
    rw [← mul_assoc,trace_mul_cycle,h,zero_mul,trace_zero,Complex.zero_re]

-- ZH 从真正的零磁化支撑条件直接推出式（27），未假设最优值或横向均值。
theorem supported27 {ρ : MState (Basis n)} (h : KP k ρ) (hk : 0 < k)
    (hz : J .z n * ρ.m = 0) : S ρ ≤ xBound n k :=
  global27 h hk ((zero_support ρ).mpr hz)

-- ZH 奇数站点没有满足零磁化支撑的归一化密度态。
theorem odd_no_support (ρ : MState (Basis n)) (ho : n % 2 = 1) : J .z n * ρ.m ≠ 0 := by
  intro h
  have b := zLower ρ
  rw [ho,(zero_support ρ).mpr h] at b
  norm_num at b

-- ZH 任意 k 的两个仿射保守见证共同适用于全空间的任意 k 可生成态。
theorem global_conservative {ρ : MState (Basis n)} (h : KP k ρ) (hk : 0 < k) (hn : k < n)
    (u : ℝ) (hu : u ≤ 1) :
    (spinLength n : ℝ)*tangent (spinLength k) u (u22 n k (S ρ)) ≤ V ρ ∧
    (spinLength n : ℝ)*tangent (spinLength k) u (u23 n k (S ρ)) ≤ V ρ := by
  obtain ⟨e,hq,_⟩ := global_bridge h
  have s := conservative e hk hn u hu
  rw [hq] at s
  exact s

-- ZH N=12 的两个中心值若确属同一量子态，则该态没有块上限为 10 的生成分解。
theorem depth12 {ρ : MState (Basis n)} (hn : n=12) (hs : S ρ = 607/18)
    (hp : |expect ρ (parity .z n)| = 25/29) : ¬ KP 10 ρ := by
  intro h
  have a := global4 h (by omega) (by omega)
  rw [hs,hp,show (n:ℝ)=12 by exact_mod_cast hn] at a
  norm_num at a

-- ZH 任意赤道方向与正交方向的二阶矩合为 S，不需要假定态横向旋转对称。
theorem equator_sum (ρ : MState (Basis n)) (c s : ℝ) (h : c^2+s^2=1) :
    let X := J .x n
    let Y := J .y n
    let A := c • X + s • Y
    let B := c • Y - s • X
    expect ρ (A*A) + expect ρ (B*B) = S ρ := by
  simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,Matrix.mul_smul,S,
    expect_add,expect_sub,expect_smul]
  linarith only [congrArg (fun x => x * expect ρ (J .x n * J .x n)) h,
    congrArg (fun x => x * expect ρ (J .y n * J .y n)) h]

-- ZH 只凭经校准的单赤道轴二阶矩下界和纵向方差上界即可排除完全可分，无须把单轴值翻倍。
theorem one_axis {ρ : MState (Basis n)} (hn : 2 ≤ n) (c s T W : ℝ) (h : c^2+s^2=1)
    (ht : T ≤ expect ρ ((c • J .x n + s • J .y n)*(c • J .x n + s • J .y n)))
    (hw : V ρ ≤ W) (gap : ((n:ℝ)-1)*W < T-(n:ℝ)/2) : ¬ FullySep ρ := by
  intro sep
  let B := c • J .y n - s • J .x n
  have hb : Bᴴ = B := by
    simp only [B,conjTranspose_sub,conjTranspose_smul,star_trivial,(J_hermitian _ _).eq]
  have hp := expect_adjoint_mul_nonneg ρ B
  rw [hb] at hp
  have eq := equator_sum ρ c s h
  have hs := sep_bound28 (by omega : 1 ≤ n) sep
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv := mul_le_mul_of_nonneg_left hw (show 0 ≤ (n:ℝ)-1 by linarith)
  linarith

-- ZH 十二粒子中心值作为同一态的单轴下界和方差上界时，已足以排除完全可分。中心估计是否是可靠的界需另验。
theorem one_axis12 {ρ : MState (Basis n)} (hn : n=12) (c s : ℝ) (h : c^2+s^2=1)
    (ht : 607/36 ≤ expect ρ ((c • J .x n + s • J .y n)*(c • J .x n + s • J .y n)))
    (hw : V ρ ≤ 27/406) : ¬ FullySep ρ := by
  apply one_axis (by omega) c s _ _ h ht hw
  rw [show (n:ℝ)=12 by exact_mod_cast hn]
  norm_num

end Register
