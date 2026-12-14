import ParityDepth
noncomputable section
open Physical Matrix
open scoped Matrix BigOperators Kronecker
namespace Register
set_option maxHeartbeats 1800000

-- ZH 布局把计算基双射到逐个站点的比特串，不携带压缩或深度结论。
structure Chart (d : Type) where
  I : Type
  fi : Fintype I
  di : DecidableEq I
  enc : d ≃ (I → Fin 2)
attribute [instance] Chart.fi Chart.di

variable {d : Type}
def cell (c : Chart d) (a : Axis) (i : c.I) (p q : d) :=
  ∏ j : c.I, (if j = i then pauli a else 1) (c.enc p j) (c.enc q j)

def total (c : Chart d) (a : Axis) (p q : d) := (1/2:ℂ) * ∑ i, cell c a i p q
def evenZ (c : Chart d) (p q : d) := ∏ j, pauli .z (c.enc p j) (c.enc q j)

-- ZH 逐格单位矩阵元乘积恰为整个计算基的 Kronecker δ。
theorem unit_cells [DecidableEq d] (c : Chart d) (p q : d) :
    (∏ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (c.enc p j) (c.enc q j)) =
    (1 : Matrix d d ℂ) p q := by
  by_cases h : p=q
  · subst q; simp
  · rw [Matrix.one_apply,ite_eq_right_iff.mpr (fun e => (h e).elim)]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (fun e => h (c.enc.injective e))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def canonical (n : ℕ) : Chart (Basis n) :=
  ⟨Fin n,inferInstance,inferInstance,basisEquiv n⟩

-- ZH 逐站点泡利矩阵元与全比特串的乘积表达严格相同。
theorem cell_eq (a : Axis) (n : ℕ) (i : Fin n) (p q : Basis n) :
    onSite a n i p q = cell (canonical n) a i p q := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨p,r⟩ := p
    obtain ⟨q,s⟩ := q
    cases i using Fin.cases with
    | zero =>
      have u := unit_cells (canonical n) r s
      change pauli a p q * (1 : Matrix (Basis n) (Basis n) ℂ) r s =
        ∏ j : Fin (n+1), (if j=0 then pauli a else 1)
          (Fin.cons (α := fun _ => Fin 2) p (basisEquiv n r) j) (Fin.cons (α := fun _ => Fin 2) q (basisEquiv n s) j)
      rw [Fin.prod_univ_succ,← u]
      simp [canonical]
      left; rfl
    | succ i =>
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) p q * onSite a n i r s =
        ∏ j : Fin (n+1), (if j=i.succ then pauli a else 1)
          (Fin.cons (α := fun _ => Fin 2) p (basisEquiv n r) j) (Fin.cons (α := fun _ => Fin 2) q (basisEquiv n s) j)
      rw [Fin.prod_univ_succ,ih]
      simp [cell,canonical,Ne.symm (Fin.succ_ne_zero i)]
      rfl

-- ZH N 体集体自旋与计算基上逐格求和的定义相同。
theorem total_eq (n : ℕ) (a : Axis) (p q : Basis n) : J a n p q = total (canonical n) a p q := by
  rw [J,twiceJ_eq_sum,Matrix.smul_apply,Matrix.sum_apply]
  simp only [cell_eq,Complex.real_smul]
  push_cast
  rfl

-- ZH N 体宇称在计算基中等于所有局域 Z 矩阵元的积。
theorem evenZ_eq (n : ℕ) (p q : Basis n) : parity .z n p q = evenZ (canonical n) p q := by
  induction n with
  | zero =>
    change (1 : Matrix PUnit PUnit ℂ) p q = ∏ _i : Fin 0, _
    simp [Subsingleton.elim p q]
  | succ n ih =>
    obtain ⟨p,r⟩ := p
    obtain ⟨q,s⟩ := q
    change pauli .z p q * parity .z n r s = ∏ j : Fin (n+1), pauli .z
      (Fin.cons (α := fun _ => Fin 2) p (basisEquiv n r) j) (Fin.cons (α := fun _ => Fin 2) q (basisEquiv n s) j)
    rw [Fin.prod_univ_succ,ih]
    simp [evenZ,canonical]
    left; rfl

variable {g : Type}
def join (c : Chart d) (t : Chart g) : Chart (d × g) where
  I := c.I ⊕ t.I
  fi := inferInstance
  di := inferInstance
  enc := (c.enc.prodCongr t.enc).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

-- ZH 按左块和右块分拆站点乘积。
theorem split_prod (c : Chart d) (t : Chart g) (f : (join c t).I → ℂ) :
    (∏ i, f i) = (∏ i : c.I, f (Sum.inl i)) * ∏ i : t.I, f (Sum.inr i) :=
  Fintype.prod_sum_type (α₁ := c.I) (α₂ := t.I) f

-- ZH 左块读取左侧比特。
theorem left_enc (c : Chart d) (t : Chart g) (p : d × g) (i : c.I) :
    (join c t).enc p (Sum.inl i) = c.enc p.1 i := rfl

-- ZH 右块读取右侧比特。
theorem right_enc (c : Chart d) (t : Chart g) (p : d × g) (i : t.I) :
    (join c t).enc p (Sum.inr i) = t.enc p.2 i := rfl

-- ZH 站点标签不相交并集对应张量和，未预设角动量变换规则。
theorem total_join [DecidableEq d] [DecidableEq g] (c : Chart d) (t : Chart g)
    (a : Axis) (p q : d × g) : total (join c t) a p q =
    total c a p.1 q.1 * (1 : Matrix g g ℂ) p.2 q.2 +
    (1 : Matrix d d ℂ) p.1 q.1 * total t a p.2 q.2 := by
  have l (i : c.I) : cell (join c t) a (Sum.inl i) p q =
      cell c a i p.1 q.1 * (1 : Matrix g g ℂ) p.2 q.2 := by
    rw [← unit_cells t]
    unfold cell
    rw [split_prod c t]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro j _
    change (if (Sum.inl j : c.I ⊕ t.I) = Sum.inl i then pauli a else 1)
      (c.enc p.1 j) (c.enc q.1 j) = _
    simp
  have r (i : t.I) : cell (join c t) a (Sum.inr i) p q =
      (1 : Matrix d d ℂ) p.1 q.1 * cell t a i p.2 q.2 := by
    rw [← unit_cells c p.1 q.1]
    unfold cell
    rw [split_prod c t]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro j _
    change (if (Sum.inr j : c.I ⊕ t.I) = Sum.inr i then pauli a else 1)
      (t.enc p.2 j) (t.enc q.2 j) = _
    simp
  unfold total
  have h : (∑ i : (join c t).I, cell (join c t) a i p q) =
      (∑ i : c.I, cell (join c t) a (Sum.inl i) p q) +
      (∑ i : t.I, cell (join c t) a (Sum.inr i) p q) :=
    Fintype.sum_sum_type (α₁ := c.I) (α₂ := t.I) (fun i => cell (join c t) a i p q)
  rw [h]
  simp only [l,r,← Finset.sum_mul,← Finset.mul_sum]
  ring

-- ZH 任意分块的标签并集只记录真实站点，空分块没有站点。
def layout : (bs : List Chunk) → Chart (pack bs).d
  | [] => canonical 0
  | b::bs => join (canonical b.n) (layout bs)

-- ZH 并集的势等于粒子总数。
theorem layout_card (bs : List Chunk) : Fintype.card (layout bs).I = (bs.map Chunk.n).sum := by
  induction bs with
  | nil => exact Fintype.card_fin 0
  | cons b bs ih =>
    change Fintype.card (Fin b.n ⊕ (layout bs).I) = _
    rw [Fintype.card_sum,Fintype.card_fin,ih,List.map_cons,List.sum_cons]

-- ZH 逐块构造的总自旋与按站点并集求和的矩阵元恒等。
theorem layout_op (bs : List Chunk) (a : Axis) (p q : (pack bs).d) :
    (pack bs).op a p q = total (layout bs) a p q := by
  induction bs with
  | nil =>
    change (0:ℂ) = (1/2:ℂ) * ∑ i : Fin 0, cell (canonical 0) a i p q
    simp
  | cons b bs ih =>
    change Basis b.n × (pack bs).d at p q
    change J a b.n p.1 q.1 * (1 : Matrix (pack bs).d (pack bs).d ℂ) p.2 q.2 +
      (1 : Matrix (Basis b.n) (Basis b.n) ℂ) p.1 q.1 * (pack bs).op a p.2 q.2 =
      total (join (canonical b.n) (layout bs)) a p q
    rw [total_join,total_eq,ih]

-- ZH 逐块构造的总宇称与按站点并集求积的矩阵元恒等。
theorem layout_par (bs : List Chunk) (p q : (pack bs).d) :
    (pack bs).P p q = evenZ (layout bs) p q := by
  induction bs with
  | nil => exact evenZ_eq 0 p q
  | cons b bs ih =>
    change Basis b.n × (pack bs).d at p q
    change parity .z b.n p.1 q.1 * (pack bs).P p.2 q.2 = evenZ (join (canonical b.n) (layout bs)) p q
    rw [evenZ_eq,ih]
    unfold evenZ
    rw [split_prod (canonical b.n) (layout bs)]
    simp only [left_enc,right_enc]

end Register
