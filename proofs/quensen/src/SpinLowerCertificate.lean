import SpinChain

noncomputable section
open scoped BigOperators
namespace OriginalSpin
set_option maxHeartbeats 1800000

-- ZH 减去一条 slope·⟨Lx⟩ 后，方差的中心参数仍是实际态的纵向均值。
def centered (k : ℕ) (a : SpinBasis k → ℝ) (z : ℝ) : ℝ :=
  ∑ i, a i ^ 2 * (magnetic k i-z)^2

def center (k : ℕ) (a : SpinBasis k → ℝ) : ℝ := ∑ i, a i ^ 2 * magnetic k i

theorem centered_identity {k : ℕ} (a : SpinBasis k → ℝ) (h : (∑ i, a i^2)=1) (z : ℝ) :
    centered k a z = variance k a + (z-center k a)^2 := by
  unfold centered variance center
  simp_rw [show ∀ (m s : ℝ), s ^ 2 * (m-z)^2 =
    s^2*m^2-2*z*(s^2*m)+z^2*s^2 from fun m s => by ring,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h]
  ring

-- ZH 真实方差的中心落在整个谱区间内，无须假设纵向均值为零。
theorem center_mem {k : ℕ} (a : SpinBasis k → ℝ) (h : (∑ i, a i^2)=1) :
    -angle k ≤ center k a ∧ center k a ≤ angle k := by
  have hl (i : SpinBasis k) : -angle k ≤ magnetic k i := by
    unfold magnetic; linarith [show (0:ℝ) ≤ i.val by positivity]
  have hu (i : SpinBasis k) : magnetic k i ≤ angle k := by
    have hi : (i.val:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    unfold magnetic angle; linarith
  have l := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hl i) (sq_nonneg (a i)))
  have u := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hu i) (sq_nonneg (a i)))
  simp only [←Finset.sum_mul,h,one_mul] at l u
  exact ⟨l,u⟩

-- ZH 矩阵对角用二项式计数作合同变换后全为有理运算。k=2j，ζ 是检验中心。
def diagQ (k : ℕ) (ζ ev : Rat) (i : ℕ) : Rat :=
  ((k.choose i : ℕ) : Rat) * (((i:Rat)-(k:Rat)/2-ζ)^2-ev)

-- ZH 同一次合同变换后，非对角元的根号正好相消。
def offQ (k : ℕ) (slope : Rat) (i : ℕ) : Rat :=
  -slope*((k:Rat)-i)*((k.choose i : ℕ) : Rat)/2

def diagR (k : ℕ) (ζ ev : ℝ) (i : ℕ) : ℝ :=
  ((k.choose i : ℕ) : ℝ) * (((i:ℝ)-(k:ℝ)/2-ζ)^2-ev)

def offR (k : ℕ) (slope : ℝ) (i : ℕ) : ℝ :=
  -slope*((k:ℝ)-i)*((k.choose i : ℕ) : ℝ)/2

-- ZH 有理数的主元及其精确实数嵌入相同。
theorem pivots_cast (k : ℕ) (ζ ev slope : Rat) (i : ℕ) :
    ((pivots (R := Rat) (diagQ k ζ ev) (offQ k slope) i : Rat) : ℝ) =
      pivots (diagR k ζ ev) (offR k slope) i := by
  induction i with
  | zero => simp [pivots,diagQ,diagR]
  | succ i ih => simp [pivots,diagQ,diagR,offQ,offR,ih]

-- ZH 原始实振幅和去根号后的有理系数矩阵给出完全相同的二次型。
theorem chain_rewrite {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i^2) = 1)
    (ζ ev slope : ℝ) :
    let w := fun i : ℕ => if h : i < k+1 then
      a ⟨i,h⟩/Real.sqrt (((k.choose i : ℕ) : ℝ)) else 0
    centered k a ζ - slope * capacity k a - ev =
      chainForm k (diagR k ζ ev) (offR k slope) w := by
  intro w
  have hpos (i : ℕ) (h : i≤k) : 0 < Real.sqrt (((k.choose i : ℕ) : ℝ)) := by
    exact Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos h)
  have hw (i : ℕ) (h : i<k+1) : w i = a ⟨i,h⟩ / Real.sqrt (((k.choose i : ℕ) : ℝ)) :=
    dite_eq_left h
  have hc : (∑ i : SpinBasis k, (a i)^2*((magnetic k i-ζ)^2-ev)) = centered k a ζ - ev := by
    simp only [centered,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,ha,one_mul]
  have dEq : (∑ i ∈ Finset.range (k+1), diagR k ζ ev i * w i^2) =
      centered k a ζ - ev := by
    rw [← Fin.sum_univ_eq_sum_range,←hc]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw i.val i.isLt,diagR,div_pow,Real.sq_sqrt (by positivity)]
    have pp : ((k.choose i.val : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
    unfold magnetic angle
    field_simp [pp]
  have eEq : (∑ i ∈ Finset.range k, 2 * offR k slope i * w i * w (i+1)) = -slope*capacity k a := by
    rw [← Fin.sum_univ_eq_sum_range,capacity_chain,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw _ (by omega : i.val<k+1),hw _ (by omega : i.val+1<k+1)]
    have hp := hpos i.val (by omega)
    have hn := hpos (i.val+1) (by omega)
    have edge := binomial_edge k i.val i.isLt
    unfold offR
    change (2 * (-slope * ((k:ℝ)-i.val) * ((k.choose i.val : ℕ) : ℝ)/2) *
      (a i.castSucc / Real.sqrt (((k.choose i.val : ℕ) : ℝ))) *
      (a i.succ / Real.sqrt (((k.choose (i.val+1) : ℕ) : ℝ)))) =
      -slope * (2 * OriginalSpin.edge k i.val * a i.castSucc * a i.succ)
    field_simp [hp.ne',hn.ne']
    calc
      _ = -(slope * a i.castSucc * a i.succ) * (((k:ℝ)-i.val)*((k.choose i.val : ℕ) : ℝ)) := by ring
      _ = _ := by rw [←edge]; ring
  rw [chainForm,dEq,eEq]
  ring

-- ZH 一个中心端点的精确 LDL 检验，推出所有真实振幅同一端点的二次型下界。
theorem centered_endpoint {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i^2) = 1)
    (ζ ev slope : Rat) (h : ∀ i ≤ k, 0 < pivots (diagQ k ζ ev) (offQ k slope) i) :
    (ev:ℝ) ≤ centered k a ζ - (slope:ℝ)*capacity k a := by
  have p := chain_rewrite a ha (ζ:ℝ) (ev:ℝ) (slope:ℝ)
  dsimp only at p
  let w := fun i : ℕ => if h : i < k+1 then
      a ⟨i,h⟩/Real.sqrt (((k.choose i : ℕ) : ℝ)) else 0
  have hr (i : ℕ) (hi : i≤k) : 0 < pivots (diagR k ζ ev) (offR k slope) i := by
    rw [←pivots_cast]
    exact_mod_cast h i hi
  have hh := chain_of_pivots k _ _ w hr
  change centered k a ζ - (slope:ℝ)*capacity k a - (ev:ℝ) = _ at p
  rw [← p] at hh
  linarith

-- ZH 两个相邻证书端点之间，中心二次型至多比线性插值小一个区间长度平方的四分之一。
theorem centered_cell {k : ℕ} (a : SpinBasis k → ℝ) (ha : (∑ i, a i^2) = 1)
    {l r z D : ℝ} (hl : l≤z) (hr : z≤r) (w : ℝ)
    (eL : D+(r-l)^2/4 ≤ centered k a l-w)
    (eR : D+(r-l)^2/4 ≤ centered k a r-w) :
    D ≤ centered k a z-w := by
  by_cases h : r=l
  · have e : z=l := by linarith
    rw [e]
    linarith only [eL,sq_nonneg (r-l)]
  · let b := (z-l)/(r-l)
    have hrl : 0<r-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) (Ne.symm h))
    have h0 : 0≤b := div_nonneg (sub_nonneg.mpr hl) hrl.le
    have h1 : b≤1 := (div_le_one hrl).mpr (by linarith)
    have hlr : z=(1-b)*l+b*r := by
      have hh := div_mul_cancel₀ (z-l) hrl.ne'
      change b*(r-l)=z-l at hh
      linarith
    have p := add_le_add (mul_le_mul_of_nonneg_left eL (sub_nonneg.mpr h1))
      (mul_le_mul_of_nonneg_left eR h0)
    simp only [centered_identity _ ha] at p ⊢
    have ident :
        (1-b)*(l-center k a)^2+b*(r-center k a)^2 =
          (z-center k a)^2+b*(1-b)*(r-l)^2 := by
      rw [hlr]
      ring
    have margin : b*(1-b)*(r-l)^2 ≤ (r-l)^2/4 := by
      have e : b*(1-b) ≤ 1/4 := by nlinarith only [sq_nonneg (b-1/2)]
      linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (r-l))]
    linarith only [p,ident,margin]

-- ZH 给定覆盖实际中心范围的二次型证书，得到原 F 的严格方向下界。这里没有使用 F 的凸性。
theorem F_lower_from_centers {k : ℕ} (hk : 0<k) {x slope ev : ℝ} (hx : 0≤x) (hSlope : 0≤slope)
    (hne : (values k x).Nonempty)
    (hCenters : ∀ a : SpinBasis k → ℝ, (∑ i, a i^2)=1 →
      ∀ ζ : ℝ, -angle k ≤ ζ → ζ ≤ angle k → ev ≤ centered k a ζ - slope * capacity k a) :
    (ev+slope*angle k*x)/angle k ≤ F k x := by
  apply le_csInf hne
  rw [exact_polynomial_values hx]
  rintro v ⟨a,_,ha,hcap,rfl⟩
  have h := center_mem a ha
  have q := hCenters a ha (center k a) h.1 h.2
  rw [centered_identity a ha,sub_self,zero_pow (by decide : 2≠0),add_zero] at q
  have hr := mul_le_mul_of_nonneg_left hcap hSlope
  apply div_le_div_of_nonneg_right _ (angle_pos hk).le
  linarith

#print axioms chain_rewrite
#print axioms centered_endpoint
#print axioms centered_cell
#print axioms F_lower_from_centers
end OriginalSpin
