import Support

noncomputable section
namespace Quensen.Extreme
set_option maxHeartbeats 1800000

def blockSecond (bs : List (Block ℝ)) := (bs.map Block.s).sum
def crossBudget (J : ℝ) (bs : List (Block ℝ)) :=
  (bs.map fun b => b.j*(J-b.j)*b.t).sum

-- ZH 全部分块的横向二阶矩和受离散量 X 控制。
theorem block_second_sum {k : ℕ} (hk : 0<k) (bs : List (Block ℝ))
    (h : ∀ b ∈ bs, BlockConditions k b) :
    blockSecond bs ≤ xBound (sizes bs).sum k := by
  have hcap : ∀ n ∈ sizes bs, n≤k := by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hn
    exact (h b hb).cap
  have he := discrete_partition_bound hk _ hcap
  have heR : (((sizes bs).map r4).sum : ℝ) ≤ (x4 (sizes bs).sum k:ℝ) := by exact_mod_cast he
  have hc : blockSecond bs ≤ (((sizes bs).map r4).sum:ℝ)/4 := by
    clear hcap he heR
    induction bs with
    | nil => simp [blockSecond,sizes]
    | cons b bs ih =>
      have a := (block_rBound (h b (List.mem_cons_self ..))).1
      have t := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [blockSecond,List.map_cons,List.sum_cons,sizes,Int.cast_add] at t ⊢
      change b.s ≤ (r4 b.n:ℝ)/4 at a
      linarith
  exact hc.trans (div_le_div_of_nonneg_right heR (by norm_num))

theorem j_nonneg (b : Block ℝ) : 0≤b.j := by
  change 0≤(b.n:ℝ)/2
  positivity

theorem j_le_weights (bs : List (Block ℝ)) (b : Block ℝ) (h : b ∈ bs) : b.j ≤ weights bs := by
  induction bs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with h | h
    · subst a
      have j : 0≤weights as := List.sum_nonneg (by
        intro x hx
        obtain ⟨x',_,rfl⟩ := List.mem_map.mp hx
        exact j_nonneg x')
      change b.j ≤ b.j + weights as
      linarith
    · have hA := j_nonneg a
      have q := ih h
      change b.j ≤ a.j+weights as
      linarith

-- ZH 把总体横向均值平方按站点自旋长度加权，展开后只剩跨块预算。
theorem mean_cross_budget (bs : List (Block ℝ)) :
    transverse bs ≤ blockSecond bs + crossBudget (weights bs) bs := by
  have identity (J : ℝ) : tvSum bs + J*weightedT bs = blockSecond bs + crossBudget J bs := by
    induction bs with
    | nil => simp [tvSum,weightedT,blockSecond,crossBudget]
    | cons b bs ih =>
      change b.tv + tvSum bs + J*(b.j*b.t + weightedT bs) =
        b.s+blockSecond bs+(b.j*(J-b.j)*b.t + crossBudget J bs)
      unfold Block.tv
      linarith only [ih]
  have hMax := weighted_norm bs
  unfold transverse
  linarith [identity (weights bs)]

-- ZH 由局域对易不确定性及 Casimir 得跨块预算系数不超过 (J+1)²。
theorem local_budget {k : ℕ} {b : Block ℝ} {J : ℝ}
    (h : BlockConditions k b) (hr : RobertsonData b) (hJ : b.j≤J) :
    b.j*(J-b.j)*b.t ≤ (J+1)^2*b.v := by
  have j0 : 0<b.j := by
    have hp := h.pos
    change 0<(b.n:ℝ)/2
    positivity
  have t0 : 0≤b.t := by unfold Block.t; positivity
  obtain ⟨Vy,hV,hY⟩ := hr
  have hY' : Vy ≤ b.j*(b.j+1) := by linarith only [hY,mul_nonneg (sq_nonneg b.j) t0,h.variance]
  have p := mul_le_mul_of_nonneg_left hY' h.variance
  have b1 : b.j*b.t ≤ 4*(b.j+1)*b.v := by
    apply le_of_mul_le_mul_left _ j0
    linarith only [p,hV]
  have p1 := mul_le_mul_of_nonneg_right b1 (sub_nonneg.mpr hJ)
  have r : 4*(b.j+1)*(J-b.j) ≤ (J+1)^2 := by
    nlinarith only [sq_nonneg (J-2*b.j-1)]
  have rr := mul_le_mul_of_nonneg_right r h.variance
  linarith only [p1,rr]

-- ZH 任意 k 可生成量子态满足 S≤X+(J+1)²V。混合使用方差的凹性。
theorem variance_budget {N k : ℕ} {m : Outcome ℝ} (hk : 0<k)
    (h : Produced RobertsonData N k m) :
    m.s ≤ xBound N k + ((spinLength N : ℝ)+1)^2*m.v := by
  let J : ℝ := spinLength N
  change m.s ≤ xBound N k + (J+1)^2*m.v
  induction h with
  | tensor bs hn hc hg =>
    have H : weights bs = J := (weights_eq bs).trans (congrArg (spinLength (R:=ℝ)) hn)
    have hB := block_second_sum hk bs hc
    rw [hn] at hB
    have hw := mean_cross_budget bs
    rw [H] at hw
    have hm : crossBudget J bs ≤ (J+1)^2 * totalV bs := by
      have hh (b : Block ℝ) (hb : b ∈ bs) : b.j*(J-b.j)*b.t ≤ (J+1)^2*b.v := by
        apply local_budget (hc b hb) (hg b hb)
        rw [←H]
        exact j_le_weights bs b hb
      clear hB hw hc hg H hn
      induction bs with
      | nil => simp [crossBudget,totalV]
      | cons b bs ih =>
        have bb := hh b (List.mem_cons_self ..)
        have pp := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
        change b.j*(J-b.j)*b.t + crossBudget J bs ≤ (J+1)^2*(b.v+totalV bs)
        linarith
    rw [variance_product]
    change transverse bs ≤ _
    linarith
  | @mix a b l r ha hb hab _ _ hl hr =>
    have hL := mul_le_mul_of_nonneg_left hl ha
    have hR := mul_le_mul_of_nonneg_left hr hb
    have ex := mul_nonneg (sq_nonneg (J+1)) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (l.z-r.z)))
    have he := congrArg (fun v : ℝ => v * (xBound N k : ℝ)) hab
    rw [variance_mixture _ _ _ _ hab]
    change a*l.s+b*r.s ≤ _
    linarith only [hL,hR,ex,he]

-- ZH 把预算定理接到实际密度矩阵和 Register.KP 的全局物理分块定义。
theorem density_budget {N k : ℕ} {ρ : MState (Physical.Basis N)} (hk : 0<k) (h : Register.KP k ρ) :
    Physical.S ρ ≤ xBound N k + ((spinLength N : ℝ)+1)^2 * Physical.V ρ := by
  obtain ⟨e,hout,_⟩ := Register.global_bridge h
  have budget := variance_budget hk (Register.toExtreme (fun b _ => Register.robertsonData b) e)
  rw [hout] at budget
  exact budget

#print axioms density_budget
end Quensen.Extreme
