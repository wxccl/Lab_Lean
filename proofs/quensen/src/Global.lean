import Layout
import ExtremeClosed
noncomputable section
open Physical Matrix
open scoped Matrix BigOperators Kronecker
namespace Register
set_option maxHeartbeats 1900000
variable {d g : Type}

-- ZH 唯一允许的重标是由逐站点双射诱导的计算基置换，不允许任意的多体酉。
def relabel (c : Chart d) (t : Chart g) (e : c.I ≃ t.I) : d ≃ g :=
  (c.enc.trans (e.arrowCongr (Equiv.refl (Fin 2)))).trans t.enc.symm

-- ZH 重标前后相应的站点读取相同的比特。
theorem relabel_read (c : Chart d) (t : Chart g) (e : c.I ≃ t.I) (p : d) (i : c.I) :
    t.enc (relabel c t e p) (e i) = c.enc p i := by
  unfold relabel
  simp

-- ZH 任意站点置换保持集体自旋，因每个张量因子被双射重排。
theorem total_relabel (c : Chart d) (t : Chart g) (e : c.I ≃ t.I) (a : Axis) (p q : d) :
    total c a p q = total t a (relabel c t e p) (relabel c t e q) := by
  unfold total
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  unfold cell
  refine Fintype.prod_equiv e _ _ ?_
  intro j
  rw [relabel_read,relabel_read]
  simp

-- ZH 任意站点置换保持纵向宇称。
theorem even_relabel (c : Chart d) (t : Chart g) (e : c.I ≃ t.I) (p q : d) :
    evenZ c p q = evenZ t (relabel c t e p) (relabel c t e q) := by
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  rw [relabel_read,relabel_read]

-- ZH 同时置换观测量和态不改变迹期望。
theorem expect_relabel [Fintype d] [Fintype g] [DecidableEq d] [DecidableEq g]
    (ρ : MState g) (e : d ≃ g) (A : Matrix g g ℂ) :
    expect (ρ.relabel e) (A.submatrix e e) = expect ρ A := by
  unfold expect expectMatrix
  rw [MState.relabel_m,Matrix.submatrix_mul_equiv]
  have h : ((ρ.m * A).submatrix e e).trace = (ρ.m * A).trace :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [h]

open Quensen.Extreme
variable {N k : ℕ}
def assign (bs : List Chunk) (e : Fin N ≃ (layout bs).I) :=
  relabel (canonical N) (layout bs) e

-- ZH 所有总大小正确的量子块都能装入 N 站点计算基。
theorem exists_layout (bs : List Chunk) (hs : (bs.map Chunk.n).sum = N) :
    Nonempty (Fin N ≃ (layout bs).I) := by
  exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin,layout_card,hs])⟩

-- ZH 统一空间上的三轴集体自旋正是重标之后的寄存器张量和。
theorem site_reindex (bs : List Chunk) (e : Fin N ≃ (layout bs).I) (a : Axis) :
    J a N = ((pack bs).op a).submatrix (assign bs e) (assign bs e) := by
  ext p q
  rw [total_eq,submatrix_apply,layout_op]
  exact total_relabel (canonical N) (layout bs) e a p q

-- ZH 统一空间的纵向宇称正是重标之后的寄存器宇称。
theorem parity_reindex (bs : List Chunk) (e : Fin N ≃ (layout bs).I) :
    parity .z N = (pack bs).P.submatrix (assign bs e) (assign bs e) := by
  ext p q
  rw [evenZ_eq,submatrix_apply,layout_par]
  exact even_relabel (canonical N) (layout bs) e p q

def arranged (bs : List Chunk) (e : Fin N ≃ (layout bs).I) : MState (Basis N) :=
  (pack bs).ρ.relabel (assign bs e)

def measured (ρ : MState (Basis N)) : Q :=
  ⟨S ρ,expect ρ (J .x N),expect ρ (J .y N),expect ρ (J .z N),expect ρ (J .z N * J .z N)⟩

-- ZH 单个分块乘积态的全局五个矩和有符号宇称与物理寄存器的读出相同。
theorem arranged_eq (bs : List Chunk) (e : Fin N ≃ (layout bs).I) :
    measured (arranged bs e) = dataQ (pack bs) ∧ expect (arranged bs e) (parity .z N) = par (pack bs) := by
  have f (a : Axis) : expect (arranged bs e) (J a N) = mean (pack bs) a := by
    rw [site_reindex bs e a]; exact expect_relabel _ _ _
  have s (a : Axis) : expect (arranged bs e) (J a N * J a N) = second (pack bs) a := by
    rw [site_reindex bs e a,submatrix_mul_equiv]; exact expect_relabel _ _ _
  constructor
  · simp only [measured,S,expect_add,f,s,dataQ]
  · rw [parity_reindex bs e]; exact expect_relabel _ _ _

-- ZH k 可生成态。每个乘积分量携带任意分块与站点双射。混合构造要求密度矩阵逐元素相等。
inductive KP (k : ℕ) : MState (Basis N) → Prop where
  | tensor (bs : List Chunk) (size : (bs.map Chunk.n).sum = N) (cap : ∀ b ∈ bs, b.n ≤ k)
      (e : Fin N ≃ (layout bs).I) : KP k (arranged bs e)
  | mix {l r ρ : MState (Basis N)} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
      (matrix : ρ.m = a • l.m + b • r.m) (first : KP k l) (other : KP k r) : KP k ρ

-- ZH 增大允许块上限不会减少可表示的态。
theorem monotone {ρ : MState (Basis N)} (h : KP k ρ) {K : ℕ} (hle : k ≤ K) : KP K ρ := by
  induction h with
  | tensor bs hn hc e => exact .tensor bs hn (fun b hb => (hc b hb).trans hle) e
  | mix a b ha hb hs hm _ _ il ir => exact .mix a b ha hb hs hm il ir

-- ZH 同一 N 体密度矩阵的五矩和宇称全部来自同一分解，混合矩通过迹的线性得到。
theorem global_bridge {ρ : MState (Basis N)} (h : KP k ρ) :
    ∃ e : Ensemble N k, out e = measured ρ ∧ signed e = expect ρ (parity .z N) := by
  induction h with
  | tensor bs hn hc e =>
    exact ⟨.tensor bs hn hc,(arranged_eq bs e).1.symm,(arranged_eq bs e).2.symm⟩
  | @mix l r ρ a b ha hb hs hm _ _ il ir =>
    obtain ⟨p,hp,hp'⟩ := il
    obtain ⟨q,hq,hq'⟩ := ir
    refine ⟨.mix a b ha hb hs p q,?_,?_⟩
    · rw [out,hp,hq]
      simp only [measured,S,expect,hm,expectMatrix_mix,weightedOutcome]
    · rw [signed,hp',hq']
      simp only [expect,hm,expectMatrix_mix]

-- ZH 式（4）对任意 N 站点 k 可生成密度矩阵成立，N/2≤k<N。
theorem global4 {ρ : MState (Basis N)} (h : KP k ρ) (hl : N ≤ 2*k) (hu : k < N) :
    S ρ + k*((N:ℝ)-k)*|expect ρ (parity .z N)|/2 ≤ (N:ℝ)*(N+2)/4 := by
  obtain ⟨e,hq,hp⟩ := global_bridge h
  have s := eq4 e hl hu
  rw [hq,hp] at s
  exact s

-- ZH 式（27）对任意 N 站点 k 可生成密度矩阵成立。零磁化支撑写成 Jz 的二阶矩为零。
theorem global27 {ρ : MState (Basis N)} (h : KP k ρ) (hk : 0 < k)
    (hz : expect ρ (J .z N * J .z N) = 0) : S ρ ≤ xBound N k := by
  obtain ⟨e,hq,_⟩ := global_bridge h
  have s := eq27 e hk (by rw [hq]; exact hz)
  rw [hq] at s
  exact s

-- ZH k=1 时每个合法根号域的式（22）和（23）分别成立。
theorem global1 {ρ : MState (Basis N)} (h : KP 1 ρ) (hn : 1 < N) :
    (0 ≤ u22 N 1 (S ρ) → u22 N 1 (S ρ) ≤ 1 ∧ (spinLength N : ℝ)*(u22 N 1 (S ρ)/2) ≤ V ρ) ∧
    (0 ≤ u23 N 1 (S ρ) → u23 N 1 (S ρ) ≤ 1 ∧ (spinLength N : ℝ)*(u23 N 1 (S ρ)/2) ≤ V ρ) := by
  obtain ⟨e,hq,_⟩ := global_bridge h
  have s := ensemble_k1 e hn
  rw [hq] at s
  exact s

-- ZH k=2 时每个合法根号域的式（22）和（23）分别成立，使用自旋一闭式。
theorem global2 {ρ : MState (Basis N)} (h : KP 2 ρ) (hn : 2 < N) :
    (0 ≤ u22 N 2 (S ρ) → u22 N 2 (S ρ) ≤ 1 ∧
      (spinLength N : ℝ)*spinOneG realRoots (u22 N 2 (S ρ)) ≤ V ρ) ∧
    (0 ≤ u23 N 2 (S ρ) → u23 N 2 (S ρ) ≤ 1 ∧
      (spinLength N : ℝ)*spinOneG realRoots (u23 N 2 (S ρ)) ≤ V ρ) := by
  obtain ⟨e,hq,_⟩ := global_bridge h
  have s := ensemble_k2 e hn
  rw [hq] at s
  exact s

end Register
