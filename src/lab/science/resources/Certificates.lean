import Std

/- Finite certificate logic at the exact integer (ppm) boundary.
   A separate numeric argument must establish that a physical/model quantity
   belongs to each enclosure. Acceptance never supplies that premise. -/
namespace LabLean.Certificates

abbrev Row := Nat × Int × Int

def check (first count : Nat) (lower upper : Int) (rows : List Row) : Bool :=
  match count, rows with
  | 0, [] => true
  | n + 1, (id, lo, hi) :: rest =>
    decide (id = first ∧ lower ≤ lo ∧ lo ≤ hi ∧ hi ≤ upper) &&
      check (first + 1) n lower upper rest
  | _, _ => false

def Valid (first count : Nat) (lower upper : Int) (rows : List Row) : Prop :=
  match count, rows with
  | 0, [] => True
  | n + 1, (id, lo, hi) :: rest =>
    (id = first ∧ lower ≤ lo ∧ lo ≤ hi ∧ hi ≤ upper) ∧
      Valid (first + 1) n lower upper rest
  | _, _ => False

theorem check_sound (first count : Nat) (lower upper : Int) (rows : List Row)
    (accepted : check first count lower upper rows = true) :
    Valid first count lower upper rows := by
  induction count generalizing first rows with
  | zero => cases rows <;> simp_all [check, Valid]
  | succ n ih =>
    cases rows with
    | nil => simp [check] at accepted
    | cons row rest =>
      rcases row with ⟨id, lo, hi⟩
      simp [check] at accepted
      exact ⟨accepted.1, ih (first + 1) rest accepted.2⟩

theorem coverage (first count offset : Nat) (lower upper : Int) (rows : List Row)
    (valid : Valid first count lower upper rows) (inside : offset < count) :
    ∃ lo hi : Int, (first + offset, lo, hi) ∈ rows ∧
      lower ≤ lo ∧ lo ≤ hi ∧ hi ≤ upper := by
  induction count generalizing first rows offset with
  | zero => omega
  | succ count ih =>
    cases rows with
    | nil => simp [Valid] at valid
    | cons row rest =>
      rcases row with ⟨id, lo, hi⟩
      simp only [Valid] at valid
      rcases valid with ⟨⟨hid,hlo,hmid,hhi⟩,valid⟩
      subst id
      cases offset with
      | zero => exact ⟨lo, hi, by simp, hlo, hmid, hhi⟩
      | succ offset =>
        have h : offset < count := by omega
        obtain ⟨a,b,mem,hal,hm,hau⟩ := ih (first+1) offset rest valid h
        have heq : first + (offset + 1) = first + 1 + offset := by omega
        rw [heq]
        exact ⟨a,b,List.mem_cons_of_mem _ mem,hal,hm,hau⟩

theorem checked_domain (first count : Nat) (lower upper : Int) (rows : List Row)
    (accepted : check first count lower upper rows = true) :
    ∀ offset : Nat, offset < count →
      ∃ lo hi : Int, (first + offset, lo, hi) ∈ rows ∧
        lower ≤ lo ∧ lo ≤ hi ∧ hi ≤ upper := by
  intro offset inside
  exact coverage first count offset lower upper rows
    (check_sound first count lower upper rows accepted) inside

/- Exact outward test for num/den expressed at a fixed scale. -/
def outward (scale num den lo hi : Int) : Bool :=
  decide (0 < scale ∧ 0 < den ∧ lo ≤ hi ∧
    lo * den ≤ scale * num ∧ scale * num ≤ hi * den)

theorem outward_sound (scale num den lo hi : Int)
    (h : outward scale num den lo hi = true) :
    0 < scale ∧ 0 < den ∧ lo ≤ hi ∧ lo * den ≤ scale * num ∧
      scale * num ≤ hi * den := of_decide_eq_true h

theorem compose_integer_bounds (a b alo ahi blo bhi : Int)
    (ha : alo ≤ a ∧ a ≤ ahi) (hb : blo ≤ b ∧ b ≤ bhi) :
    alo + blo ≤ a + b ∧ a + b ≤ ahi + bhi := by omega

/-- Translate an enclosing interval into a threshold statement about every
    compatible exact rational. The proof uses cross multiplication with den>0.
    Here the caller's scale is 10⁶, but the argument works at any scale. -/
theorem threshold_from_outward (scale num den lo hi lower upper : Int)
    (h : outward scale num den lo hi = true) (hlo : lower ≤ lo) (hhi : hi ≤ upper) :
    lower * den ≤ scale * num ∧ scale * num ≤ upper * den := by
  obtain ⟨_,hd,_,a,b⟩ := outward_sound scale num den lo hi h
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right hlo (Int.le_of_lt hd)) a,
         Int.le_trans b (Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt hd))⟩

/-- Exact finite comparison when finite counts use 10¹⁰ atoms and ideal
    counts use 10¹² atoms. The endpoints enclose the relative deviation
    calculated from the two supplied count intervals, in ppm. -/
def relativeOutward (finiteLo finiteHi idealLo idealHi lo hi : Int) : Bool :=
  decide (0 ≤ finiteLo ∧ finiteLo ≤ finiteHi ∧ 0 < idealLo ∧ idealLo ≤ idealHi ∧ lo ≤ hi ∧
    lo * idealLo ≤ 1000000 * (idealLo - 100 * finiteHi) ∧
    1000000 * (idealHi - 100 * finiteLo) ≤ hi * idealHi)

theorem relative_outward_sound (finiteLo finiteHi idealLo idealHi lo hi : Int)
    (accepted : relativeOutward finiteLo finiteHi idealLo idealHi lo hi = true) :
    0 ≤ finiteLo ∧ finiteLo ≤ finiteHi ∧ 0 < idealLo ∧ idealLo ≤ idealHi ∧ lo ≤ hi ∧
      lo * idealLo ≤ 1000000 * (idealLo - 100 * finiteHi) ∧
      1000000 * (idealHi - 100 * finiteLo) ≤ hi * idealHi := of_decide_eq_true accepted

/-- Lift outwards endpoint inequalities to arbitrary compatible values on
    the same integer grids. Cross multiplication keeps the denominator
    explicit and verifies its positivity. -/
theorem relative_outward_encloses
    (finiteLo finiteHi idealLo idealHi lo hi finite ideal : Int)
    (accepted : relativeOutward finiteLo finiteHi idealLo idealHi lo hi = true)
    (inFinite : finiteLo ≤ finite ∧ finite ≤ finiteHi)
    (inIdeal : idealLo ≤ ideal ∧ ideal ≤ idealHi)
    (ppmBound : hi ≤ 1000000) :
    0 < ideal ∧ lo * ideal ≤ 1000000 * (ideal - 100 * finite) ∧
      1000000 * (ideal - 100 * finite) ≤ hi * ideal := by
  obtain ⟨_,_,pos,_,ordered,left,right⟩ :=
    relative_outward_sound finiteLo finiteHi idealLo idealHi lo hi accepted
  rw [Int.mul_sub, ← Int.mul_assoc] at left right
  have lhs : 100000000 * finiteHi ≤ (1000000 - lo) * idealLo := by
    rw [Int.sub_mul]
    omega
  have rhs : (1000000 - hi) * idealHi ≤ 100000000 * finiteLo := by
    rw [Int.sub_mul]
    omega
  have lstep := Int.mul_le_mul_of_nonneg_left inIdeal.1 (show 0 ≤ 1000000-lo by omega)
  have rstep := Int.mul_le_mul_of_nonneg_left inIdeal.2 (show 0 ≤ 1000000-hi by omega)
  have lc : 100000000 * finite ≤ (1000000 - lo) * ideal := by omega
  have rc : (1000000 - hi) * ideal ≤ 100000000 * finite := by omega
  rw [Int.sub_mul] at lc rc
  simp only [Int.mul_sub, ← Int.mul_assoc]
  omega

structure RelativeRow where
  id : Nat
  finiteLo : Int
  finiteHi : Int
  idealLo : Int
  idealHi : Int
  lo : Int
  hi : Int

def RelativeRow.asRow (row : RelativeRow) : Row :=
  (row.id, row.lo, row.hi)

def RelativeRow.outwardChecked (row : RelativeRow) : Bool :=
  relativeOutward row.finiteLo row.finiteHi row.idealLo row.idealHi row.lo row.hi

def checkRelative (first count : Nat) (lower upper : Int) (rows : List RelativeRow) : Bool :=
  check first count lower upper (rows.map RelativeRow.asRow) &&
    rows.all RelativeRow.outwardChecked

theorem check_relative_sound (first count : Nat) (lower upper : Int) (rows : List RelativeRow)
    (accepted : checkRelative first count lower upper rows = true) :
    Valid first count lower upper (rows.map RelativeRow.asRow) ∧
      (∀ row ∈ rows, row.outwardChecked = true) := by
  simp only [checkRelative, Bool.and_eq_true, List.all_eq_true] at accepted
  exact ⟨check_sound first count lower upper _ accepted.1, accepted.2⟩

/-- All members of the requested finite domain have an independently
    checked count row, and every compatible count pair obeys the advertised
    relative ppm limits. The exact counts still require an external proof
    of inclusion in the input enclosures. -/
theorem check_relative_domain_sound
    (first count : Nat) (lower upper : Int) (rows : List RelativeRow)
    (accepted : checkRelative first count lower upper rows = true)
    (upperBound : upper ≤ 1000000) :
    ∀ offset : Nat, offset < count →
      ∃ row ∈ rows, row.id = first + offset ∧
        ∀ finite ideal : Int, (row.finiteLo ≤ finite ∧ finite ≤ row.finiteHi) →
        (row.idealLo ≤ ideal ∧ ideal ≤ row.idealHi) →
        0 < ideal ∧ lower * ideal ≤ 1000000 * (ideal - 100 * finite) ∧
          1000000 * (ideal - 100 * finite) ≤ upper * ideal := by
  intro offset inside
  obtain ⟨valid,outwardRows⟩ := check_relative_sound first count lower upper rows accepted
  obtain ⟨lo,hi,mem,hlo,_,hhi⟩ :=
    coverage first count offset lower upper _ valid inside
  obtain ⟨row,inRows,shape⟩ := List.mem_map.mp mem
  change (row.id, row.lo, row.hi) = (first + offset,lo,hi) at shape
  simp only [Prod.mk.injEq] at shape
  obtain ⟨idEq,loEq,hiEq⟩ := shape
  refine ⟨row,inRows,idEq,?_⟩
  intro finite ideal inFinite inIdeal
  have rowAccepted : relativeOutward row.finiteLo row.finiteHi row.idealLo row.idealHi
      row.lo row.hi = true := outwardRows row inRows
  have rowPpmBound : row.hi ≤ 1000000 := by omega
  obtain ⟨positive,left,right⟩ :=
    relative_outward_encloses _ _ _ _ _ _ finite ideal rowAccepted inFinite inIdeal rowPpmBound
  have l := Int.mul_le_mul_of_nonneg_right
    (show lower ≤ row.lo by omega) (Int.le_of_lt positive)
  have r := Int.mul_le_mul_of_nonneg_right
    (show row.hi ≤ upper by omega) (Int.le_of_lt positive)
  exact ⟨positive,Int.le_trans l left,Int.le_trans right r⟩

/-- If a numeric argument justifies the first omitted term and a geometric
    ratio r=numerator/denominator, this checks the proposed tail budget
    against first/(1-r). first and cap share a common positive scale. -/
def geometricTailCap (first numerator denominator cap : Int) : Bool :=
  decide (0 ≤ first ∧ 0 ≤ numerator ∧ numerator < denominator ∧
    0 ≤ cap ∧ first * denominator ≤ cap * (denominator - numerator))

theorem geometric_tail_cap_sound (first numerator denominator cap : Int)
    (accepted : geometricTailCap first numerator denominator cap = true) :
    0 ≤ first ∧ 0 ≤ numerator ∧ numerator < denominator ∧
      0 ≤ cap ∧ first * denominator ≤ cap * (denominator - numerator) :=
  of_decide_eq_true accepted

end LabLean.Certificates
