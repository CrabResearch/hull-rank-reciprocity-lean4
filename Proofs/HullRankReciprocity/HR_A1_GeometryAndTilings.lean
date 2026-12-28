import Mathlib

/-!
# Rank enumeration on a polygonal boundary

Boundary labels start at a corner. The label at the right end of the
last side is another occurrence of the first label.
-/

noncomputable section
open scoped Classical
open Finset Polynomial

namespace Proofs.HullRankReciprocity.HR_A1

abbrev P := Polynomial ℚ
abbrev B := Polynomial P
abbrev K := FractionRing P

def qInt {A : Type*} [CommRing A] (c : ℕ) (z : A) : A := ∑ r ∈ range c, z ^ r
def nar (j r : ℕ) : ℚ := 1 / (j : ℚ) * j.choose r * j.choose (r+1)
def N (j : ℕ) : P := ∑ r ∈ range j, C (nar j r) * X ^ r
def ι : P →+* K := algebraMap P K
def Z := ι X

theorem Z_ne : Z ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective P K)).2 X_ne_zero

def moments {A : Type*} [CommRing A] (f : ℕ → A) : Polynomial A →ₗ[A] A :=
  lsum fun j => LinearMap.mulRight A (f j)

theorem moments_term {A : Type*} [CommRing A] (f : ℕ → A) (a : A) (j : ℕ) :
    moments f (C a * X^j) = a * f j := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial j a).sum (fun i b => b * f i) = _
  exact sum_monomial_index a _ (zero_mul _)

def moment (j : ℕ) : K := if j = 0 then Z⁻¹ else ι (N j)
def L_z : Polynomial K →ₗ[K] K := moments moment

theorem functional (j : ℕ) : L_z (X^j) = if j = 0 then Z⁻¹ else ι (N j) := by
  simpa [L_z, moment] using moments_term moment 1 j

theorem nar_symm {j r : ℕ} (hr : r < j) : nar j (j - 1 - r) = nar j r := by
  unfold nar
  rw [show j - 1 - r + 1 = j - r by omega, show j - 1 - r = j - (r+1) by omega,
    Nat.choose_symm (by omega : r+1 ≤ j), Nat.choose_symm hr.le]
  ring

theorem narsym {A : Type*} [Field A] [Algebra ℚ A] (j : ℕ) (z : A) (hz : z ≠ 0) :
    z ^ (j-1) * aeval z⁻¹ (N j) = aeval z (N j) := by
  simp only [N, map_sum, map_mul, aeval_C, map_pow, aeval_X, mul_sum]
  rw [← sum_range_reflect (fun r => algebraMap ℚ A (nar j r) * z ^ r) j]
  refine sum_congr rfl ?_
  intro r hr
  have h := mem_range.mp hr
  rw [nar_symm h, inv_pow, ← div_eq_mul_inv, mul_div_assoc', div_eq_iff (pow_ne_zero _ hz)]
  rw [mul_assoc, ← pow_add, show j - 1 - r + r = j-1 by omega, mul_comm]

/-- Coefficient recurrence of the rational series in (boundarygf). -/
def Q : ℕ → B
  | 0 => 1
  | 1 => X
  | l+2 => (X + 1 + C X) * Q (l+1) - (X * (1 + C X) + C X) * Q l

@[simp] theorem Q_zero : Q 0 = 1 := rfl
@[simp] theorem Q_one : Q 1 = X := rfl
theorem Q_two : Q 2 = X^2 - C X := by rw [Q, Q_one, Q_zero]; ring
theorem Q_three : Q 3 = X^3 - 2*X*C X - C X*(1+C X) := by
  rw [Q, Q_two, Q_one]; ring

def n (c : List ℕ) := c.length + c.sum
def boundary (c : List ℕ) : B := (c.map fun a => Q (a+1)).prod
def tile (d : ℕ) : P := -X * (1+X)^(d-2)
def fullValue (c : List ℕ) : K := L_z ((boundary c).map ι)

theorem fullValue_perm {c c' : List ℕ} (h : c.Perm c') : fullValue c = fullValue c' := by
  unfold fullValue boundary
  rw [(h.map (fun a => Q (a+1))).prod_eq]

/-! ## Walks on the boundary edges

The open ends of blocks are a stack. An edge records an opening at
its left endpoint and a closing at its right endpoint. At depth zero
an opening is compulsory because the two copies of the cut are joined.
The four possibilities are an up step, a down step and two level steps.
-/

inductive Step where
  | up | down | join | stay
  deriving DecidableEq

open Step

def Step.start : Step → ℕ
  | up | join => 1
  | _ => 0

def Step.finish : Step → ℕ
  | down | join => 1
  | _ => 0

def Step.next (s : Step) (h : ℕ) := h + s.start - s.finish

def Step.allowed (s : Step) (h : ℕ) : Prop := 0 < h + s.start

/-- Unrestricted transfer on the half-line, acting on continuation weights. -/
def M (f : ℕ → P) (h : ℕ) : P :=
  X * (f (h+1) + f h) + if h = 0 then 0 else f (h-1) + f h

def delta (h : ℕ) : P := if h = 0 then 1 else 0
def walk : ℕ → ℕ → P
  | 0 => delta
  | j+1 => M (walk j)

/-- First-difference formula for the ballot numbers. The second binomial
chooses the closing positions other than the compulsory last closing. -/
def bin (n r : ℕ) : ℚ := n.choose r
def prev (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | r+1 => bin n r

def ballot (m h r : ℕ) : ℚ :=
  bin (m+1) r * prev m (r+h) - prev (m+1) r * bin m (r+h)

theorem bin_step (m r : ℕ) : bin (m+1) r = prev m r + bin m r := by
  cases r <;> simp [bin, prev, Nat.choose_succ_succ]

theorem prev_step (m r : ℕ) :
    prev (m+1) (r+1) = prev m r + bin m r := bin_step _ _

theorem ballot_zero (m h : ℕ) :
    ballot (m+1) (h+1) 0 = ballot m h 0 + ballot m (h+1) 0 := by
  simp [ballot, prev, bin, Nat.choose_succ_succ]
  cases h <;> simp [Nat.choose_succ_succ]

theorem ballot_step (m h r : ℕ) :
    ballot (m+1) (h+1) (r+1) =
      ballot m (h+2) r + ballot m (h+1) r + (ballot m h (r+1) + ballot m (h+1) (r+1)) := by
  unfold ballot
  rw [show r+1+(h+1) = r+h+1+1 by omega, show r+1+h = r+h+1 by omega]
  rw [bin_step (m+1) (r+1), prev_step (m+1) r, prev_step m (r+h+1),
    bin_step m (r+h+1+1)]
  simp only [← Nat.add_assoc, show ∀ a b, prev a (b+1) = bin a b from fun _ _ => rfl]
  ring

theorem ballot_boundary (m r : ℕ) :
    ballot (m+1) 0 (r+1) = ballot m 1 r + ballot m 0 r := by
  unfold ballot
  simp only [Nat.add_zero]
  rw [bin_step (m+1) (r+1), prev_step (m+1) r, prev_step m r, bin_step m (r+1)]
  simp only [prev]
  rw [bin_step m r]
  simp only [prev]
  ring

theorem ballot_nar (m r : ℕ) :
    ballot m 0 (r+1) = nar (m+1) r := by
  have h (k : ℕ) : ((m:ℚ)+1) * bin m k = bin (m+1) (k+1) * ((k:ℚ)+1) := by
    unfold bin
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  have h' : ((m:ℚ)+1) * bin m (r+1) = bin (m+1) (r+1) * ((m:ℚ)-r) := by
    have a := h r
    rw [bin_step m (r+1)] at a ⊢
    simp only [prev] at a ⊢
    linarith
  simp only [ballot, prev, Nat.add_zero, nar, Nat.cast_add, Nat.cast_one]
  change bin (m+1) (r+1) * bin m r - bin (m+1) r * bin m (r+1) =
    1 / ((m:ℚ)+1) * bin (m+1) r * bin (m+1) (r+1)
  field_simp
  have b : bin (m+1) (r+1) * ((r:ℚ)+1) = bin (m+1) r * ((m:ℚ)+1-r) := by
    have e := Nat.choose_succ_right_eq (m+1) r
    by_cases hr : r ≤ m+1
    · have e' := congrArg (Nat.cast : ℕ → ℚ) e
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_add, Nat.cast_add,
        Nat.cast_one] at e'
      exact e'
    · simp [bin, Nat.choose_eq_zero_of_lt (show m+1 < r by omega),
        Nat.choose_eq_zero_of_lt (show m+1 < r+1 by omega)]
  linear_combination bin (m+1) (r+1) * h r - bin (m+1) r * h' + bin (m+1) (r+1) * b


theorem walk_coeff (m h r : ℕ) : (walk (m+1) h).coeff r = ballot m h r := by
  induction m generalizing h r with
  | zero =>
    cases r with
    | zero =>
      cases h with
      | zero => simp [walk, M, delta, ballot, prev, bin]
      | succ h =>
        cases h <;> simp [walk, M, delta, ballot, prev, bin]
    | succ r =>
      rw [walk, M, coeff_add, coeff_X_mul]
      cases h <;> cases r <;>
        simp [walk, delta, ballot, prev, bin, coeff_one, Nat.choose_succ_succ] <;>
        split <;> simp [coeff_one, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm,
          show ∀ a b, Nat.choose 0 (a+(b+3)) = 0 from fun _ _ =>
            Nat.choose_eq_zero_of_lt (by omega)]
  | succ m ih =>
    rw [walk, M]
    cases h with
    | zero =>
      simp only [ite_true, add_zero]
      cases r with
      | zero => simp [ballot, prev]
      | succ r => rw [coeff_X_mul, coeff_add, ih, ih, ballot_boundary]
    | succ h =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, coeff_add]
      cases r with
      | zero => simp [ih, ballot_zero]
      | succ r => rw [coeff_X_mul, coeff_add, ih, ih, ih, ih, ballot_step]

theorem coeff_N (j r : ℕ) : (N j).coeff r = nar j r := by
  have e : (N j).coeff r = if r < j then nar j r else 0 := by
    simp [N, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [e]
  split
  · rfl
  · simp [nar, Nat.choose_eq_zero_of_lt (show j < r+1 by omega)]

theorem walk_narayana (m : ℕ) : walk (m+1) 0 = X * N (m+1) := by
  ext r
  rw [walk_coeff]
  cases r with
  | zero => simp [ballot, prev]
  | succ r => rw [coeff_X_mul, coeff_N, ballot_nar]

/-- The action of a polynomial in the unrestricted transfer, evaluated
at the terminal condition of returning to depth zero. -/
def act (p : B) (h : ℕ) : P := moments (fun j => walk j h) p

theorem act_term (a : P) (j h : ℕ) :
    act (C a * X^j) h = a * walk j h := moments_term _ _ _

theorem act_add (p q : B) (h : ℕ) : act (p+q) h = act p h + act q h :=
  map_add _ _ _

theorem act_X (p : B) (h : ℕ) : act (X * p) h = M (act p) h := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, act_add, hp, hq]
    simp only [M, act_add]
    split <;> ring
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', act_term, walk]
    simp only [M, act_term]
    split <;> ring

theorem act_C (a : P) (p : B) (h : ℕ) : act (C a * p) h = a * act p h := by
  rw [← smul_eq_C_mul]
  exact map_smul (moments (fun j => walk j h)) a p

theorem act_one (h : ℕ) : act 1 h = delta h := by
  simpa [walk] using act_term 1 0 h

theorem act_functional (p : B) : ι (act p 0) = Z * L_z (p.map ι) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [act_add, map_add, hp, hq, Polynomial.map_add, map_add, mul_add]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, act_term, map_mul, Polynomial.map_mul, map_C,
      Polynomial.map_pow, map_X, L_z, moments_term]
    cases j with
    | zero => simp [walk, delta, moment, mul_comm Z, Z_ne]
    | succ j => rw [walk_narayana, map_mul]; simp only [moment, Nat.succ_ne_zero, ite_false, Z]; ring

/-- On a side after a rise only flat steps and further rises are allowed. -/
def rising (f : ℕ → P) : ℕ → ℕ → P
  | 0 => f
  | l+1 => fun h => X * (rising f l (h+1) + rising f l h) +
      if h = 0 then 0 else rising f l h

def side (f : ℕ → P) : ℕ → ℕ → P
  | 0 => f
  | l+1 => fun h => X * (rising f l (h+1) + side f l h) +
      if h = 0 then 0 else side f l (h-1) + side f l h

theorem side_recurrence (f : ℕ → P) (l h : ℕ) :
    side f (l+2) h = M (side f (l+1)) h + (1+X) * side f (l+1) h -
      ((1+X) * M (side f l) h + X * side f l h) := by
  rw [side, M, M, rising]
  have rec₁ : side f (l+1) = fun k => X * (rising f l (k+1) + side f l k) +
      if k = 0 then 0 else side f l (k-1) + side f l k := rfl
  rw [rec₁]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  split <;> ring

theorem act_side (p : B) (l : ℕ) : act (Q l * p) = side (act p) l := by
  induction l using Nat.twoStepInduction with
  | zero => simp [side]
  | one => funext h; rw [Q_one, act_X]; rfl
  | more l h₀ h₁ =>
    funext h
    have hsub (a b : B) : act (a-b) h = act a h - act b h :=
      map_sub (moments (fun j => walk j h)) a b
    rw [Q, show ∀ a b : B, ((X + 1 + C X) * a - (X * (1 + C X) + C X) * b) * p =
        X * (a * p) + (a * p + C X * (a * p)) -
          (X * (b * p) + C X * (X * (b * p)) + C X * (b * p)) from fun _ _ => by ring,
      hsub, act_add, act_add, act_add, act_add, act_C, act_C, act_C, act_X, act_X,
      h₀, h₁, side_recurrence]
    ring

def polygonWalk : List ℕ → ℕ → P
  | [] => delta
  | a :: c => side (polygonWalk c) (a+1)

theorem boundary_action (c : List ℕ) : act (boundary c) = polygonWalk c := by
  induction c with
  | nil => exact funext act_one
  | cons a c ih =>
    change act (Q (a+1) * boundary c) = _
    rw [act_side, ih, polygonWalk]

theorem polygonWalk_full (c : List ℕ) :
    ι (polygonWalk c 0) = Z * fullValue c := by
  rw [← boundary_action, act_functional]; rfl

/-! ## Signed tilings

A tile is encoded by the number of edges after its first edge.
A side of length zero has the unique empty tiling. -/

def tilings : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | l+1 => (range (l+1)).attach.biUnion (fun d =>
      (tilings (l-d.val)).image (List.cons d.val))
termination_by l => l
decreasing_by omega

def spanTiles (t : List ℕ) := (t.map Nat.succ).sum

theorem mem_tilings (t : List ℕ) (l : ℕ) : t ∈ tilings l ↔ spanTiles t = l := by
  induction t generalizing l with
  | nil => cases l <;> simp [tilings, spanTiles]
  | cons d t ih =>
    cases l with
    | zero => simp [tilings, spanTiles]
    | succ l =>
      rw [tilings, mem_biUnion]
      change _ ↔ d+1 + spanTiles t = l+1
      constructor
      · rintro ⟨e, _, he⟩
        obtain ⟨u, hu, eq⟩ := mem_image.mp he
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        have h := (ih _).mp hu
        have := mem_range.mp e.property
        omega
      · intro h
        refine ⟨⟨d, mem_range.mpr (by omega)⟩, mem_attach _ _, mem_image.mpr ?_⟩
        exact ⟨t, (ih _).mpr (by simp; omega), rfl⟩

def weight : ℕ → B
  | 0 => X
  | d+1 => C (tile (d+2))

def sideSum (l : ℕ) := ∑ t ∈ tilings l, (t.map weight).prod

theorem first_tile (l : ℕ) :
    sideSum (l+1) = ∑ d ∈ range (l+1), weight d * sideSum (l-d) := by
  unfold sideSum
  rw [tilings, sum_biUnion, ← sum_attach (range (l+1)) (fun d => weight d * ∑ t ∈ tilings (l-d), (t.map weight).prod)]
  · refine sum_congr rfl ?_
    intro d _
    rw [sum_image (show Function.Injective (List.cons d.val : List ℕ → _) from List.cons_injective).injOn, mul_sum]
    simp
  · intro d _ e _ h
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht
    obtain ⟨b, _, he⟩ := mem_image.mp hu
    exact h (Subtype.ext (List.cons.inj he).1.symm)

theorem tilegf (l : ℕ) : sideSum l = Q l := by
  induction l using Nat.twoStepInduction with
  | zero => simp [sideSum, tilings]
  | one => rw [first_tile]; simp [sideSum, tilings, weight]
  | more l h₀ h₁ =>
    have h := first_tile l
    rw [sum_range_succ', Nat.sub_zero, weight] at h
    rw [first_tile, sum_range_succ', sum_range_succ', Nat.sub_zero,
      Nat.add_sub_cancel, weight, weight, h₀, h₁, Q]
    have e : (∑ i ∈ range l, weight (i+1+1) * sideSum (l+1-(i+1+1))) =
        (1+C X) * (∑ i ∈ range l, weight (i+1) * sideSum (l-(i+1))) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro i _
      rw [show l+1-(i+1+1) = l-(i+1) by omega, weight, weight]
      simp only [tile, Nat.add_sub_cancel, pow_succ, map_mul, map_pow, map_add, map_one]
      ring
    rw [e]
    rw [h₀, h₁] at h
    rw [show (∑ i ∈ range l, weight (i+1) * sideSum (l-(i+1))) =
        Q (l+1) - X * Q l by rw [h, add_sub_cancel_right]]
    simp only [tile, Nat.sub_self, pow_zero, mul_one, map_neg]
    ring

/-- The all-long case is accounted for by the constant moment, even
when the entire boundary reduces to a single block. -/
def units (t : List ℕ) := t.count 0
def longProduct (t : List ℕ) : P :=
  (t.map fun d => if d = 0 then 1 else tile (d+1)).prod

theorem tile_monomial (t : List ℕ) :
    (t.map weight).prod = C (longProduct t) * X ^ units t := by
  induction t with
  | nil => simp [longProduct, units]
  | cons d t ih =>
    cases d <;> simp [ih, weight, units, longProduct, pow_succ] <;> ring

theorem outer_weight (t : List ℕ) :
    L_z ((t.map weight).prod.map ι) =
      ι (longProduct t) * (if units t = 0 then Z⁻¹ else ι (N (units t))) := by
  rw [tile_monomial, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  exact moments_term _ _ _

theorem triangle_value :
    fullValue [1,1,1] = 1+12*Z+34*Z^2+35*Z^3+12*Z^4+Z^5 := by
  have e : boundary [1,1,1] = C 1 * X^6 - C (3*X) * X^4 +
      C (3*X^2) * X^2 - C (X^3) * X^0 := by
    simp [boundary, Q_two, map_ofNat]
    ring
  have e' : act (boundary [1,1,1]) 0 = X * (1+12*X+34*X^2+35*X^3+12*X^4+X^5) := by
    have sub (p q : B) : act (p-q) 0 = act p 0 - act q 0 :=
      map_sub (moments (fun j => walk j 0)) _ _
    rw [e, sub, act_add, sub, act_term, act_term, act_term, act_term]
    norm_num [walk, M, delta]
    ring
  apply mul_left_cancel₀ Z_ne
  rw [← polygonWalk_full, ← boundary_action, e']
  simp [Z, map_ofNat]

/-! ## Cyclic partitions

Indices 0 and n denote the same corner. The last position is included in
the successor test, so no special convention for a two-point block is
needed. Block names are their least indices. -/

@[ext]
structure Partition (n : ℕ) where
  label : ℕ → ℕ
  le : ∀ i, label i ≤ i
  idem : ∀ i, label (label i) = label i
  outside : ∀ i, n ≤ i → label i = 0

instance {m : ℕ} : Fintype (Partition m) :=
  Fintype.ofInjective (fun p : Partition m => fun i : Fin m =>
    (⟨p.label i, lt_of_le_of_lt (p.le i) i.isLt⟩ : Fin m)) (by
      intro p q eq
      ext i
      by_cases hi : i < m
      · exact congrArg Fin.val (congrFun eq ⟨i, hi⟩)
      · rw [p.outside i (by omega), q.outside i (by omega)])

variable {m : ℕ}

def Partition.blocks (p : Partition m) := (range m).image p.label
def Partition.rank (p : Partition m) := m - p.blocks.card

def CyclicNC (p : Partition m) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → d ≤ m →
    p.label a = p.label c → p.label b = p.label d → p.label a = p.label b

def Successor (p : Partition m) (a b : ℕ) : Prop :=
  a < b ∧ b ≤ m ∧ p.label a = p.label b ∧
    ∀ i, a < i → i < b → p.label a ≠ p.label i

/-- Each pair is the starting and ending index of a directed interval.
The offsets include the shared corner of consecutive sides. -/
def sameSide : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => False
  | c :: cs, a, b => b ≤ c+1 ∨ (c+1 ≤ a ∧ sameSide cs (a-(c+1)) (b-(c+1)))

theorem subSide {cs : List ℕ} {a b i j : ℕ} (h : sameSide cs a b)
    (ha : a ≤ i) (hb : j ≤ b) : sameSide cs i j := by
  induction cs generalizing a b i j with
  | nil => exact h
  | cons c cs ih =>
    rw [sameSide] at h ⊢
    rcases h with h|⟨h,h'⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega, ih h' (by omega) (by omega)⟩

def Forbidden (cs : List ℕ) (p : Partition m) (a b : ℕ) : Prop :=
  sameSide cs a b ∧ a+1 < b ∧ Successor p a b

def Clean (cs : List ℕ) (p : Partition m) := ∀ a b, ¬ Forbidden cs p a b

def IntervalClosed (cs : List ℕ) (p : Partition m) :=
  ∀ a i b, a < i → i < b → b ≤ m → sameSide cs a b →
    p.label a = p.label b → p.label a = p.label i

theorem clean_iff_interval (cs : List ℕ) (p : Partition m) :
    Clean cs p ↔ IntervalClosed cs p := by
  constructor
  · intro hc a i b hai hib hb hs he
    let L := (range i).filter fun j => p.label j = p.label a
    let R := (Ioc i b).filter fun j => p.label j = p.label a
    have l : a ∈ L := by simp [L, hai]
    have r : b ∈ R := by simp [R, hib, he]
    let u := L.max' ⟨a,l⟩
    let v := R.min' ⟨b,r⟩
    have hu : u ∈ L := max'_mem _ _
    have hv : v ∈ R := min'_mem _ _
    obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
    obtain ⟨hv₁,hv₂⟩ := mem_filter.mp hv
    have hui := mem_range.mp hu₁
    obtain ⟨hiv,hvb⟩ := mem_Ioc.mp hv₁
    have hau : a ≤ u := le_max' _ _ l
    by_contra h
    apply hc u v
    refine ⟨subSide hs hau hvb, by omega, by omega, by omega, hu₂.trans hv₂.symm, ?_⟩
    intro j hj hj' ej
    have eq := ej.symm.trans hu₂
    rcases lt_trichotomy j i with lt|rfl|gt
    · have : j ≤ u := le_max' L j (mem_filter.mpr ⟨mem_range.mpr lt, eq⟩)
      omega
    · exact h eq.symm
    · have : v ≤ j := min'_le R j (mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,by omega⟩,eq⟩)
      omega
  · rintro h a b ⟨hs,hab,_,hb,he,hno⟩
    exact hno (a+1) (by omega) hab (h a (a+1) b (by omega) hab hb hs he)

/-! ## The geometric carrier -/

abbrev Point := ℝ × ℝ
def area (a b x : Point) : ℝ :=
  (b.1-a.1)*(x.2-a.2) - (b.2-a.2)*(x.1-a.1)

theorem area_cyc (x y z : Point) : area x y z = area y z x := by unfold area; ring
theorem area_swap (x y z : Point) : area x y z = -area x z y := by unfold area; ring
theorem area_affine (a b x y : Point) (s t : ℝ) (h : s+t=1) :
    area a b (s • x + t • y) = s * area a b x + t * area a b y := by
  simp only [area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (a.2*b.1 - a.1*b.2) * h

/-- Coordinate along the line, chosen to increase from a to b. -/
def coord (a b x : Point) : ℝ :=
  (b.1-a.1)*(x.1-a.1) + (b.2-a.2)*(x.2-a.2)

theorem coord_affine (a b x y : Point) (s t : ℝ) (h : s+t=1) :
    coord a b (s • x + t • y) = s * coord a b x + t * coord a b y := by
  simp only [coord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (a.1*(b.1-a.1)+a.2*(b.2-a.2)) * h

theorem coord_pos {a b : Point} (hne : a ≠ b) : 0 < coord a b b := by
  unfold coord
  by_cases h : b.1 = a.1
  · have e : b.2 ≠ a.2 := fun e => hne (Prod.ext h.symm e.symm)
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e)]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (b.2-a.2)]

theorem line_ext {a b x y : Point} (hne : a ≠ b) (hx : area a b x = 0)
    (hy : area a b y = 0) (e : coord a b x = coord a b y) : x = y := by
  have H := (coord_pos hne).ne'
  apply Prod.ext
  · apply (mul_right_inj' H).mp
    unfold area at hx hy
    unfold coord at *
    linear_combination (b.1-a.1)*e - (b.2-a.2)*hx + (b.2-a.2)*hy
  · apply (mul_right_inj' H).mp
    unfold area at hx hy
    unfold coord at *
    linear_combination (b.2-a.2)*e + (b.1-a.1)*hx - (b.1-a.1)*hy

theorem line_between {a b x y z : Point} (hne : a ≠ b)
    (hx : area a b x = 0) (hy : area a b y = 0) (hz : area a b z = 0)
    (h₁ : coord a b x < coord a b y) (h₂ : coord a b y < coord a b z) :
    y ∈ segment ℝ x z := by
  let s := (coord a b z - coord a b y) / (coord a b z - coord a b x)
  let t := (coord a b y - coord a b x) / (coord a b z - coord a b x)
  have hd : 0 < coord a b z - coord a b x := by linarith
  have e : s+t=1 := by unfold s t; rw [← add_div, div_eq_iff hd.ne']; ring
  refine ⟨s,t,div_nonneg (by linarith) hd.le,div_nonneg (by linarith) hd.le,e,?_⟩
  apply line_ext hne _ hy
  · rw [coord_affine _ _ _ _ _ _ e]
    unfold s t
    field_simp
    ring
  · rw [area_affine _ _ _ _ _ _ e, hx, hz]; ring

/-- The cut of a straight side is allowed to use n as its final index. -/
def BetweenLabels (cs : List ℕ) (p : ℕ → Point) (x y z : Point) : Prop :=
  ∃ a i b, a < i ∧ i < b ∧ b ≤ n cs ∧ sameSide cs a b ∧
    p i = y ∧ ((p a = x ∧ p b = z) ∨ (p a = z ∧ p b = x))

/-- Oriented boundary data. The side incidences are specified by the actual
Euclidean segments. Nonnegative signed areas encode counterclockwise
order. Strictness away from a side is only needed off the cut. -/
structure Polygon (cs : List ℕ) where
  corners : 3 ≤ cs.length
  pt : ℕ → Point
  close : pt (n cs) = pt 0
  inj : Set.InjOn pt (Set.Iio (n cs))
  boundary : ∀ i, i < n cs → pt i ∈ frontier (convexHull ℝ (pt '' Set.Iio (n cs)))
  ccw : ∀ i j k, i < j → j < k → k < n cs → 0 ≤ area (pt i) (pt j) (pt k)
  strict : ∀ i j k, 0 < i → i < j → j < k → k < n cs → ¬sameSide cs i k →
    0 < area (pt i) (pt j) (pt k)
  straight : ∀ a i b, a < i → i < b → b ≤ n cs → sameSide cs a b →
    pt i ∈ segment ℝ (pt a) (pt b)
  incidence : ∀ a i b, a < n cs → i < n cs → b < n cs →
    pt i ≠ pt a → pt i ≠ pt b → pt i ∈ segment ℝ (pt a) (pt b) →
    BetweenLabels cs pt (pt a) (pt i) (pt b)

variable {cs : List ℕ}

def fibre (G : Polygon cs) (p : Partition (n cs)) (u : ℕ) : Set Point :=
  {x | ∃ i, i < n cs ∧ p.label i = u ∧ G.pt i = x}

def blockHull (G : Polygon cs) (p : Partition (n cs)) (u : ℕ) :=
  convexHull ℝ (fibre G p u)

def GeometricNC (G : Polygon cs) (p : Partition (n cs)) : Prop :=
  ∀ u v, u ≠ v → Disjoint (blockHull G p u) (blockHull G p v)

def NC (G : Polygon cs) := univ.filter (GeometricNC G)

def R (G : Polygon cs) : P := ∑ p ∈ NC G, X ^ p.rank

theorem Polygon.size_pos (G : Polygon cs) : 0 < n cs := by
  have := G.corners
  unfold n
  omega

theorem label_close (p : Partition m) : p.label m = p.label 0 := by
  rw [p.outside _ le_rfl]
  exact (Nat.eq_zero_of_le_zero (p.le 0)).symm

theorem at_vertex (G : Polygon cs) (p : Partition (n cs)) {i : ℕ} (hi : i ≤ n cs) :
    G.pt i ∈ fibre G p (p.label i) := by
  rcases hi.eq_or_lt with rfl|h
  · exact ⟨0,G.size_pos,(label_close p).symm,G.close.symm⟩
  · exact ⟨i,h,rfl,rfl⟩

theorem different {G : Polygon cs} {p : Partition (n cs)} {u v : ℕ} {x y : Point}
    (hx : x ∈ fibre G p u) (hy : y ∈ fibre G p v) (h : u ≠ v) : x ≠ y := by
  obtain ⟨i,hi,rfl,rfl⟩ := hx
  obtain ⟨j,hj,rfl,rfl⟩ := hy
  exact fun e => h (congrArg p.label (G.inj hi hj e))

theorem geom_interval (G : Polygon cs) (p : Partition (n cs)) (hg : GeometricNC G p) :
    IntervalClosed cs p := by
  intro a i b hai hib hb hs he
  by_contra h
  refine Set.disjoint_left.mp (hg _ _ h) (show G.pt i ∈ blockHull G p (p.label a) from ?_) ?_
  · have ha' := at_vertex G p (show a ≤ n cs by omega)
    have hb' := at_vertex G p hb
    rw [← he] at hb'
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha')
      (subset_convexHull ℝ _ hb') (G.straight _ _ _ hai hib hb hs)
  · exact subset_convexHull ℝ _ (at_vertex G p (by omega))

theorem cross_segments {a b c d : Point} (h₁ : 0 ≤ area a b c)
    (h₂ : 0 < area b c d) (h₃ : 0 ≤ area a c d) (h₄ : 0 ≤ area a b d) :
    ∃ x, x ∈ segment ℝ a c ∧ x ∈ segment ℝ b d := by
  let D := area b c d + area a b d
  have hp : 0 < D := add_pos_of_pos_of_nonneg h₂ h₄
  have he : area a c d + area a b c = D := by unfold D area; ring
  refine ⟨(area b c d/D) • a + (area a b d/D) • c,
    ⟨_,_,div_nonneg h₂.le hp.le,div_nonneg h₄ hp.le,?_,rfl⟩,
    ⟨_,_,div_nonneg h₃ hp.le,div_nonneg h₁ hp.le,?_,?_⟩⟩
  · rw [← add_div, div_self hp.ne']
  · rw [← add_div, he, div_self hp.ne']
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp <;> unfold area <;> ring

theorem geom_cyclic (G : Polygon cs) (p : Partition (n cs)) (hg : GeometricNC G p) :
    CyclicNC p := by
  have aux : ∀ a b c d, a < b → b < c → c < d → d < n cs →
      p.label a = p.label c → p.label b = p.label d → p.label a = p.label b := by
    intro a b c d hab hbc hcd hd hac hbd
    by_cases h : sameSide cs b d
    · exact hac.trans (geom_interval G p hg b c d hbc hcd hd.le h hbd).symm
    obtain ⟨x,hx,hy⟩ := cross_segments (G.ccw a b c hab hbc (by omega))
      (G.strict b c d (by omega) hbc hcd hd h) (G.ccw a c d (by omega) hcd hd)
      (G.ccw a b d hab (by omega) hd)
    by_contra hne
    have hc' := at_vertex G p (i := c) (by omega)
    have hd' := at_vertex G p hd.le
    rw [← hac] at hc'
    rw [← hbd] at hd'
    refine Set.disjoint_left.mp (hg _ _ hne)
      (show x ∈ blockHull G p (p.label a) from ?_) ?_
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (at_vertex G p (by omega))) (subset_convexHull ℝ _ hc') hx
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (at_vertex G p (by omega))) (subset_convexHull ℝ _ hd') hy
  intro a b c d hab hbc hcd hd hac hbd
  rcases hd.eq_or_lt with rfl|hlt
  · rw [label_close] at hbd
    by_cases ha : a = 0
    · exact ha.symm ▸ hbd.symm
    · exact (aux 0 a b c (by omega) hab hbc hcd hbd.symm hac).symm.trans hbd.symm
  · exact aux _ _ _ _ hab hbc hcd hlt hac hbd

theorem no_foreign {G : Polygon cs} {p : Partition (n cs)} {u v : ℕ} {x y z : Point}
    (hc : IntervalClosed cs p) (hne : u ≠ v) (hx : x ∈ fibre G p u)
    (hy : y ∈ fibre G p v) (hz : z ∈ fibre G p u) : y ∉ segment ℝ x z := by
  have h₁ := different hy hx hne.symm
  have h₂ := different hy hz hne.symm
  obtain ⟨a,ha,ea,rfl⟩ := hx
  obtain ⟨i,hi,ei,rfl⟩ := hy
  obtain ⟨b,hb,eb,rfl⟩ := hz
  intro hy
  obtain ⟨j,k,l,hjk,hkl,hl,hs,ek,ejl⟩ := G.incidence _ _ _ ha hi hb h₁ h₂ hy
  have hmap {r t : ℕ} (hr : r ≤ n cs) (ht : t < n cs) (e : G.pt r = G.pt t) :
      p.label r = p.label t := by
    rcases hr.eq_or_lt with rfl|h
    · rw [G.close] at e
      rw [label_close, G.inj G.size_pos ht e]
    · rw [G.inj h ht e]
  have hjl : p.label j = u ∧ p.label l = u := by
    rcases ejl with ⟨ej,el⟩|⟨ej,el⟩
    · exact ⟨(hmap (by omega) ha ej).trans ea, (hmap hl hb el).trans eb⟩
    · exact ⟨(hmap (by omega) hb ej).trans eb, (hmap hl ha el).trans ea⟩
  exact hne (hjl.1.symm.trans ((hc _ _ _ hjk hkl hl hs (hjl.1.trans hjl.2.symm)).trans
    ((hmap (by omega) hi ek).trans ei)))

/-- A strict lexicographic separator. On the chord itself the second
coordinate separates the two possibly nonempty exposed faces. -/
def Before (a b x y : Point) : Prop :=
  area a b y ≤ area a b x ∧ (area a b x = area a b y → coord a b x < coord a b y)

theorem before_mix {a b x y u v : Point} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s+t=1) (hx : Before a b x u) (hy : Before a b y v) :
    Before a b (s • x + t • y) (s • u + t • v) := by
  unfold Before
  rw [area_affine _ _ _ _ _ _ h, area_affine _ _ _ _ _ _ h,
    coord_affine _ _ _ _ _ _ h, coord_affine _ _ _ _ _ _ h]
  have h₁ := mul_le_mul_of_nonneg_left hx.1 hs
  have h₂ := mul_le_mul_of_nonneg_left hy.1 ht
  refine ⟨add_le_add h₁ h₂, fun e => ?_⟩
  rcases hs.eq_or_lt with es|ps
  · have et : t=1 := by linarith
    rw [← es, et, zero_mul, zero_mul, one_mul, one_mul, zero_add, zero_add] at e ⊢
    exact hy.2 e
  have ex := hx.2 ((mul_right_inj' ps.ne').mp (by linarith))
  rcases ht.eq_or_lt with et|pt
  · rw [← et, mul_comm (0:ℝ), mul_comm (0:ℝ), mul_zero, mul_zero, add_zero, add_zero]
    exact mul_lt_mul_of_pos_left ex ps
  have ey := hy.2 ((mul_right_inj' pt.ne').mp (by linarith))
  exact add_lt_add (mul_lt_mul_of_pos_left ex ps) (mul_lt_mul_of_pos_left ey pt)

theorem before_disjoint {a b : Point} {A B' : Set Point}
    (h : ∀ x ∈ A, ∀ y ∈ B', Before a b x y) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B') := by
  have fix (x : Point) (s t : ℝ) (e : s+t=1) : s • x + t • x = x := by
    rw [← add_smul, e, one_smul]
  have H (x : Point) (hx : x ∈ A) :
      convexHull ℝ B' ⊆ {y | Before a b x y} := by
    apply convexHull_min (fun y hy => h x hx y hy)
    intro y hy z hz s t hs ht hst
    have w := before_mix hs ht hst (show Before a b x y from hy) (show Before a b x z from hz)
    rwa [fix _ _ _ hst] at w
  apply Set.disjoint_left.mpr
  intro y hy hy'
  have J : convexHull ℝ A ⊆ {x | Before a b x y} := by
    apply convexHull_min (fun x hx => H x hx hy')
    intro x hx z hz s t hs ht hst
    have w := before_mix hs ht hst (show Before a b x y from hx) (show Before a b z y from hz)
    rwa [fix _ _ _ hst] at w
  exact lt_irrefl _ ((show Before a b y y from J hy).2 rfl)

theorem before_chord {G : Polygon cs} {p : Partition (n cs)} {u v : ℕ}
    (hc : IntervalClosed cs p) (huv : u ≠ v) {a b x y : Point}
    (ha : a ∈ fibre G p u) (hb : b ∈ fibre G p v)
    (hx : x ∈ fibre G p u) (hy : y ∈ fibre G p v)
    (ex : 0 ≤ area a b x) (ey : area a b y ≤ 0) : Before a b x y := by
  refine ⟨ey.trans ex, fun e => ?_⟩
  have hab := different ha hb huv
  have za : area a b a = 0 := by simp [area]
  have zb : area a b b = 0 := by unfold area; ring
  have zx : area a b x = 0 := by linarith
  have zy : area a b y = 0 := by linarith
  have ab : coord a b a < coord a b b := by simpa [coord] using coord_pos hab
  have ay : coord a b a < coord a b y := by
    rcases lt_trichotomy (coord a b a) (coord a b y) with h|h|h
    · exact h
    · exact (different ha hy huv (line_ext hab za zy h)).elim
    · exact (no_foreign hc huv.symm hy ha hb (line_between hab zy za zb h ab)).elim
  rcases lt_trichotomy (coord a b x) (coord a b y) with h|h|h
  · exact h
  · exact (different hx hy huv (line_ext hab zx zy h)).elim
  · exact (no_foreign hc huv ha hy hx (line_between hab za zy zx ay h)).elim

theorem ordered_disjoint {G : Polygon cs} {p : Partition (n cs)}
    (hn : CyclicNC p) (hc : IntervalClosed cs p) {u v : ℕ} (huv : u < v) :
    Disjoint (blockHull G p u) (blockHull G p v) := by
  by_cases hu : (fibre G p u).Nonempty
  swap
  · simp [blockHull, Set.not_nonempty_iff_eq_empty.mp hu]
  by_cases hv : (fibre G p v).Nonempty
  swap
  · simp [blockHull, Set.not_nonempty_iff_eq_empty.mp hv]
  obtain ⟨_,i,_,ei,_⟩ := hu
  obtain ⟨_,j,hj,ej,_⟩ := hv
  have eu : p.label u = u := by rw [← ei, p.idem]
  have ev : p.label v = v := by rw [← ej, p.idem]
  have hvn : v < n cs := by have := p.le j; omega
  let A := (range v).filter (fun k => p.label k = u)
  let B' := (range (n cs)).filter (fun k => p.label k = v)
  have ua : u ∈ A := by simp [A, huv, eu]
  have vb : v ∈ B' := by simp [B', hvn, ev]
  let a := A.max' ⟨u,ua⟩
  let b := B'.max' ⟨v,vb⟩
  obtain ⟨ha,ea⟩ := mem_filter.mp (show a ∈ A from max'_mem _ _)
  obtain ⟨hb,eb⟩ := mem_filter.mp (show b ∈ B' from max'_mem _ _)
  have av := mem_range.mp ha
  have bn := mem_range.mp hb
  have vb' : v ≤ b := le_max' _ _ vb
  have ap : G.pt a ∈ fibre G p u := ⟨a,by omega,ea,rfl⟩
  have bp : G.pt b ∈ fibre G p v := ⟨b,bn,eb,rfl⟩
  apply before_disjoint (a := G.pt a) (b := G.pt b)
  intro x hx y hy
  apply before_chord hc huv.ne ap bp hx hy
  · obtain ⟨k,hk,ek,rfl⟩ := hx
    by_cases h : k < v
    · have ka : k ≤ a := le_max' A k (mem_filter.mpr ⟨mem_range.mpr h,ek⟩)
      rcases ka.eq_or_lt with rfl|lt
      · simp [area]
      · rw [← area_cyc]
        exact G.ccw k a b lt (by omega) bn
    · have vk : v < k := lt_of_le_of_ne (by omega) (fun e => huv.ne (ek.symm.trans
        ((congrArg p.label e.symm).trans ev)))
      by_cases lt : k < b
      · have := hn a v k b av vk lt bn.le (ea.trans ek.symm) (ev.trans eb.symm)
        omega
      have bk : b < k := lt_of_le_of_ne (by omega) (fun e => huv.ne (ek.symm.trans
        ((congrArg p.label e.symm).trans eb)))
      exact G.ccw a b k (by omega) bk hk
  · obtain ⟨k,hk,ek,rfl⟩ := hy
    have kb : k ≤ b := le_max' B' k (mem_filter.mpr ⟨mem_range.mpr hk,ek⟩)
    have vk := p.le k
    rcases kb.eq_or_lt with rfl|lt
    · unfold area; exact le_of_eq (by ring)
    · rw [area_swap, neg_nonpos]
      exact G.ccw a k b (by omega) lt bn

/-- Lemma 2.1, including the successor into the second occurrence of 0. -/
theorem carrier (G : Polygon cs) (p : Partition (n cs)) :
    p ∈ NC G ↔ CyclicNC p ∧ Clean cs p := by
  simp only [NC, mem_filter, mem_univ, true_and, clean_iff_interval]
  constructor
  · exact fun hg => ⟨geom_cyclic G p hg, geom_interval G p hg⟩
  · rintro ⟨hn,hc⟩ u v h
    rcases h.lt_or_gt with lt|gt
    · exact ordered_disjoint hn hc lt
    · exact (ordered_disjoint hn hc gt).symm

abbrev Arc := ℕ × ℕ

def arcs (cs : List ℕ) : Finset Arc :=
  ((range (n cs)) ×ˢ range (n cs + 1)).filter (fun e =>
    e.1+1 < e.2 ∧ sameSide cs e.1 e.2)

def marked (cs : List ℕ) (p : Partition (n cs)) :=
  (arcs cs).filter fun e => Successor p e.1 e.2

def ordinary (m : ℕ) := (univ : Finset (Partition m)).filter CyclicNC

def F (cs : List ℕ) (S : Finset Arc) : P :=
  ∑ p ∈ ordinary (n cs) with S ⊆ marked cs p, X ^ p.rank

def Compatible (cs : List ℕ) (S : Finset Arc) := F cs S ≠ 0

theorem marked_empty (p : Partition (n cs)) : marked cs p = ∅ ↔ Clean cs p := by
  simp only [marked, arcs, filter_eq_empty_iff, mem_filter, mem_product,
    mem_range, Clean, Forbidden]
  constructor
  · intro h a b hab
    exact @h (a,b) ⟨⟨show a < n cs by have := hab.2.2.2.1; have := hab.2.1; omega,
      show b < n cs+1 by have := hab.2.2.2.1; omega⟩,hab.2.1,hab.1⟩ hab.2.2
  · rintro h ⟨a,b⟩ ⟨_,e,s⟩ l
    exact h a b ⟨s,e,l⟩

theorem ie_sign {α : Type*} (s : Finset α) :
    ∑ t ∈ s.powerset, (-1:P)^t.card = if s = ∅ then 1 else 0 := by
  have e := prod_one_add (f := fun _ : α => (-1:P)) s
  simp only [prod_const, add_neg_cancel] at e
  rw [← e]
  split
  · subst s; simp
  · exact zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr (by assumption)))

theorem inclusion_exclusion (G : Polygon cs) :
    R G = ∑ S ∈ (arcs cs).powerset, (-1:P)^S.card * F cs S := by
  have h : NC G = (ordinary (n cs)).filter (fun p => marked cs p = ∅) := by
    ext p
    simp [carrier, ordinary, marked_empty]
  rw [R, h, sum_filter]
  simp only [F, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := (arcs cs).powerset)]
  refine sum_congr rfl ?_
  intro p _
  have hp : ((arcs cs).powerset.filter (fun S => S ⊆ marked cs p)) = (marked cs p).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun e => e.trans (filter_subset _ _)
  rw [← sum_filter, hp, ← sum_mul, ie_sign]
  split <;> simp_all

/-- A maximal selected interval, with containment tested on the closed
intervals so that two tiles may be adjacent. -/
def outer (S : Finset Arc) := S.filter fun e =>
  ∀ d ∈ S, d.1 ≤ e.1 → e.2 ≤ d.2 → d = e

theorem outer_unique (S : Finset Arc) :
    ∃! T : Finset Arc, ∀ e, e ∈ T ↔ e ∈ S ∧ ∀ d ∈ S,
      d.1 ≤ e.1 → e.2 ≤ d.2 → d = e := by
  exact ⟨outer S, fun _ => mem_filter, fun T h => Finset.ext (fun e => (h e).trans (by simp only [outer, mem_filter]))⟩


/-! ## Endpoint coding

The two flags on each edge can be read without a choice of block names.
Nonalternation makes the two sets of endpoints determine the partition. -/

def Opens (p : Partition m) (i : ℕ) := ∃ j, Successor p i j
def Closes (p : Partition m) (j : ℕ) := ∃ i, Successor p i j

theorem opens_iff (p : Partition m) (i : ℕ) :
    Opens p i ↔ ∃ j, i < j ∧ j ≤ m ∧ p.label i = p.label j := by
  constructor
  · rintro ⟨j,hj,hj',he,_⟩
    exact ⟨j,hj,hj',he⟩
  · rintro ⟨j,hj,hj',he⟩
    let S := (Ioc i m).filter (fun k => p.label i = p.label k)
    have a : j ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hj,hj'⟩,he⟩
    let b := S.min' ⟨j,a⟩
    obtain ⟨hb,e⟩ := mem_filter.mp (show b ∈ S from min'_mem _ _)
    obtain ⟨h,h'⟩ := mem_Ioc.mp hb
    exact ⟨b,h,h',e,fun k hk hk' ek => not_le.mpr hk'
      (min'_le S k (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk,by omega⟩,ek⟩))⟩

theorem closes_iff (p : Partition m) {j : ℕ} (hj : j ≤ m) :
    Closes p j ↔ p.label j < j := by
  constructor
  · rintro ⟨i,hi,_,he,_⟩
    rw [← he]; exact lt_of_le_of_lt (p.le _) hi
  · intro h
    let S := (range j).filter (fun k => p.label k = p.label j)
    have a : p.label j ∈ S := mem_filter.mpr ⟨mem_range.mpr h,p.idem j⟩
    let b := S.max' ⟨_,a⟩
    obtain ⟨hb,e⟩ := mem_filter.mp (show b ∈ S from max'_mem _ _)
    exact ⟨b,mem_range.mp hb,hj,e,fun k hk hk' ek => not_le.mpr hk
      (le_max' S k (mem_filter.mpr ⟨mem_range.mpr hk',ek.symm.trans e⟩))⟩

theorem Successor.right_unique {p : Partition m} {a b d : ℕ}
    (h : Successor p a b) (g : Successor p a d) : b = d := by
  rcases lt_trichotomy b d with l|e|l
  · exact (g.2.2.2 _ h.1 l h.2.2.1).elim
  · exact e
  · exact (h.2.2.2 _ g.1 l g.2.2.1).elim

theorem Successor.left_unique {p : Partition m} {a b c : ℕ}
    (h : Successor p a b) (g : Successor p c b) : a = c := by
  rcases lt_trichotomy a c with l|e|l
  · exact (h.2.2.2 _ l g.1 (h.2.2.1.trans g.2.2.1.symm)).elim
  · exact e
  · exact (g.2.2.2 _ l h.1 (g.2.2.1.trans h.2.2.1.symm)).elim

theorem no_cross {p : Partition m} (hn : CyclicNC p) {a b c d : ℕ}
    (h : Successor p a b) (g : Successor p c d) (ac : a < c) (cb : c < b) : d < b := by
  rcases lt_trichotomy d b with lt|rfl|gt
  · exact lt
  · exact (ac.ne (h.left_unique g)).elim
  · exact (h.2.2.2 _ ac cb (hn a c b d ac cb gt g.2.1 h.2.2.1 g.2.2.1)).elim

theorem endpoints_unique {p q : Partition m} (hp : CyclicNC p) (hq : CyclicNC q)
    (ho : ∀ a, a < m → (Opens p a ↔ Opens q a))
    (hc : ∀ b, 0 < b → b ≤ m → (Closes p b ↔ Closes q b)) : p = q := by
  have E : ∀ a b, Successor p a b ↔ Successor q a b := by
    suffices ∀ k a, m-a ≤ k → ∀ b, Successor p a b ↔ Successor q a b by
      exact fun a => this m a (by omega)
    intro k
    induction k with
    | zero =>
      intro a ha b; unfold Successor; constructor <;> rintro ⟨_,_,_⟩ <;> omega
    | succ k ih =>
      intro a ha b
      have compare {s t : Partition m} (hs : CyclicNC s) (ht : CyclicNC t)
          (ho' : ∀ i, i < m → (Opens s i ↔ Opens t i))
          (hc' : ∀ j, 0 < j → j ≤ m → (Closes s j ↔ Closes t j))
          (ih' : ∀ i, m-i ≤ k → ∀ j, Successor s i j ↔ Successor t i j)
          {u v : ℕ} (su : Successor s a u) (tv : Successor t a v) : v ≤ u := by
        have au := su.1
        have um := su.2.1
        by_contra! uv
        obtain ⟨x,hx⟩ := (hc' u (by omega) um).mp ⟨a,su⟩
        have xu := hx.1
        rcases lt_trichotomy x a with xa|rfl|ax
        · have := no_cross ht hx tv xa au; omega
        · exact uv.ne (hx.right_unique tv)
        · have := no_cross hs su ((ih' x (by omega) u).mpr hx) ax xu
          omega
      have eq {d e : ℕ} (hd : Successor p a d) (he : Successor q a e) : d = e :=
        le_antisymm (compare hq hp (fun i hi => (ho i hi).symm)
          (fun j hj hj' => (hc j hj hj').symm) (fun i hi j => (ih i hi j).symm) he hd)
          (compare hp hq ho hc ih hd he)
      constructor
      · intro h
        obtain ⟨d,hd⟩ := (ho a (lt_of_lt_of_le h.1 h.2.1)).mp ⟨_,h⟩
        exact (eq h hd).symm ▸ hd
      · intro h
        obtain ⟨d,hd⟩ := (ho a (lt_of_lt_of_le h.1 h.2.1)).mpr ⟨_,h⟩
        exact (eq hd h) ▸ hd
  ext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < m
    swap
    · rw [p.outside i (by omega),q.outside i (by omega)]
    by_cases h : p.label i < i
    · obtain ⟨a,ha⟩ := (closes_iff p hi.le).mpr h
      exact ha.2.2.1.symm.trans ((ih a ha.1).trans ((E a i).mp ha).2.2.1)
    · have hq' : ¬q.label i < i := by
        intro hh
        obtain ⟨a,ha⟩ := (closes_iff q hi.le).mpr hh
        exact h ((closes_iff p hi.le).mp ⟨_,(E a i).mpr ha⟩)
      have := p.le i
      have := q.le i
      omega

def flags (u d : Prop) [Decidable u] [Decidable d] : Step :=
  if u then (if d then join else up) else (if d then down else stay)

def encode (p : Partition m) : List Step :=
  (List.range m).map (fun i => flags (Opens p i) (Closes p (i+1)))

def move (w : List Step) (i : ℕ) := w[i]?.getD stay

@[simp] theorem encode_length (p : Partition m) : (encode p).length = m := by simp [encode]

theorem encode_move (p : Partition m) {i : ℕ} (hi : i < m) :
    move (encode p) i = flags (Opens p i) (Closes p (i+1)) := by
  simp [move, encode, hi]

def ht (w : List Step) : ℕ → ℕ
  | 0 => 0
  | i+1 => (move w i).next (ht w i)

def topAt (w : List Step) (i : ℕ) := ht w i + (move w i).start

def Valid (w : List Step) := ht w w.length = 0 ∧ ∀ i, i < w.length → 0 < topAt w i

def active (p : Partition m) (i j : ℕ) : Finset ℕ :=
  (range i).filter (fun a => ∃ b, j < b ∧ Successor p a b)

theorem active_open (p : Partition m) (i : ℕ) :
    (active p (i+1) i).card = (active p i i).card + (if Opens p i then 1 else 0) := by
  have e : (∃ b, i < b ∧ Successor p i b) ↔ Opens p i :=
    ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩, fun ⟨b,h⟩ => ⟨b,h.1,h⟩⟩
  have ne : i ∉ active p i i := by simp [active]
  unfold active at *
  rw [range_add_one, filter_insert, e]
  split <;> simp [ne]

theorem active_close (p : Partition m) (i : ℕ) :
    (active p (i+1) i).card = (active p (i+1) (i+1)).card +
      (if Closes p (i+1) then 1 else 0) := by
  split
  next h =>
    obtain ⟨a,ha⟩ := h
    have eq : active p (i+1) i = insert a (active p (i+1) (i+1)) := by
      ext b
      simp only [active, mem_filter, mem_range, mem_insert]
      constructor
      · rintro ⟨hb,d,hd,he⟩
        rcases (show i+1 ≤ d by omega).eq_or_lt with rfl|lt
        · exact Or.inl (he.left_unique ha)
        · exact Or.inr ⟨hb,d,lt,he⟩
      · rintro (rfl|⟨hb,d,hd,he⟩)
        · exact ⟨ha.1,_,by omega,ha⟩
        · exact ⟨hb,d,by omega,he⟩
    rw [eq, card_insert_of_notMem]
    intro e
    obtain ⟨d,hd,he⟩ := (mem_filter.mp e).2
    exact hd.ne (ha.right_unique he)
  next h =>
    simp only [add_zero]
    refine congrArg (fun s : Finset ℕ => s.card) ?_
    ext b
    simp only [active, mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun ⟨d,hd,he⟩ => ⟨d,lt_of_le_of_ne hd (fun e => h ⟨b,e.symm ▸ he⟩),he⟩,
       fun ⟨d,hd,he⟩ => ⟨d,by omega,he⟩⟩

theorem encode_start (p : Partition m) {i : ℕ} (hi : i < m) :
    (move (encode p) i).start = if Opens p i then 1 else 0 := by
  rw [encode_move p hi]; unfold flags; split_ifs <;> rfl

theorem encode_finish (p : Partition m) {i : ℕ} (hi : i < m) :
    (move (encode p) i).finish = if Closes p (i+1) then 1 else 0 := by
  rw [encode_move p hi]; unfold flags; split_ifs <;> rfl

theorem encode_ht (p : Partition m) {i : ℕ} (hi : i ≤ m) :
    ht (encode p) i = (active p i i).card := by
  induction i with
  | zero => simp [ht,active]
  | succ i ih =>
    rw [ht, Step.next, ih (by omega), encode_start p hi, encode_finish p hi,
      ← active_open, active_close, Nat.add_sub_cancel]

theorem encode_valid (p : Partition m) : Valid (encode p) := by
  rw [Valid, encode_length]
  constructor
  · rw [encode_ht p le_rfl, card_eq_zero]
    apply filter_eq_empty_iff.mpr
    rintro a _ ⟨b,hb,h⟩
    exact hb.not_ge h.2.1
  · intro i hi
    rw [topAt,encode_ht p hi.le,encode_start p hi,← active_open,card_pos]
    let L := (range (i+1)).filter fun a => p.label a = 0
    have hm := p.outside m le_rfl
    have hl : 0 ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.eq_zero_of_le_zero (p.le 0)⟩
    let a := L.max' ⟨0,hl⟩
    obtain ⟨ha,ea⟩ := mem_filter.mp (show a ∈ L from max'_mem _ _)
    have ha' := mem_range.mp ha
    obtain ⟨b,hb⟩ := (opens_iff p a).mpr ⟨m,by omega,le_rfl,ea.trans hm.symm⟩
    refine ⟨a,mem_filter.mpr ⟨ha,b,?_,hb⟩⟩
    by_contra! h
    exact hb.1.not_ge (le_max' L b (mem_filter.mpr ⟨mem_range.mpr (by omega),
      hb.2.2.1.symm.trans ea⟩))

theorem encode_inj {p q : Partition m} (hp : CyclicNC p) (hq : CyclicNC q)
    (e : encode p = encode q) : p = q := by
  apply endpoints_unique hp hq
  · intro i hi
    have h := encode_start p hi
    rw [e, encode_start q hi] at h
    split_ifs at h <;> simp_all
  · intro i hi hi'
    obtain _|i := i
    · omega
    have h := encode_finish p hi'
    rw [e, encode_finish q hi'] at h
    split_ifs at h <;> simp_all

variable {w : List Step}

/-- A level is visible from both vertices precisely when no edge between
them falls to or below it. This defines the inverse block relation. -/
def Link (w : List Step) (i j : ℕ) : Prop :=
  ht w i = ht w j ∧ ∀ k, topAt w k ≤ ht w i → (i ≤ k ↔ j ≤ k)

theorem Link.refl (w : List Step) (i : ℕ) : Link w i i :=
  ⟨rfl,fun _ _ => Iff.rfl⟩

theorem Link.symm {i j : ℕ} (h : Link w i j) : Link w j i :=
  ⟨h.1.symm,fun k hk => (h.2 k (hk.trans h.1.ge)).symm⟩

theorem Link.trans {i j k : ℕ} (h : Link w i j) (g : Link w j k) : Link w i k :=
  ⟨h.1.trans g.1,fun a ha => (h.2 a ha).trans (g.2 a (ha.trans h.1.le))⟩

theorem link_iff {i j : ℕ} (h : i ≤ j) :
    Link w i j ↔ ht w i = ht w j ∧ ∀ k, i ≤ k → k < j → ht w i < topAt w k := by
  constructor
  · exact fun e => ⟨e.1,fun k hk hk' => lt_of_not_ge fun t => hk'.not_ge ((e.2 k t).mp hk)⟩
  · rintro ⟨e,l⟩
    exact ⟨e,fun k hk => ⟨fun a => le_of_not_gt fun b => hk.not_gt (l k a b),
      fun b => h.trans b⟩⟩

def root (w : List Step) (i : ℕ) := Nat.find (show ∃ j, Link w j i from ⟨i,Link.refl w i⟩)

theorem root_link (w : List Step) (i : ℕ) : Link w (root w i) i :=
  Nat.find_spec (show ∃ j, Link w j i from ⟨i,Link.refl w i⟩)

theorem root_le {i j : ℕ} (h : Link w j i) : root w i ≤ j :=
  Nat.find_min' (show ∃ j, Link w j i from ⟨i,Link.refl w i⟩) h

theorem root_eq {i j : ℕ} : root w i = root w j ↔ Link w i j := by
  constructor
  · intro e
    have h := root_link w i
    rw [e] at h
    exact h.symm.trans (root_link w j)
  · intro h
    exact le_antisymm (root_le ((root_link w j).trans h.symm))
      (root_le ((root_link w i).trans h))

theorem root_end (hw : Valid w) : root w w.length = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply root_le
  rw [link_iff (Nat.zero_le _),ht, hw.1]
  exact ⟨rfl, fun k _ hk => hw.2 k hk⟩

def decode (hw : Valid w) : Partition w.length where
  label i := if i ≤ w.length then root w i else 0
  le i := by split; exact root_le (Link.refl w i); omega
  idem i := by
    by_cases hi : i ≤ w.length
    · have hi' := (root_le (Link.refl w i)).trans hi
      simp only [hi, hi', ↓reduceIte]
      exact root_eq.mpr (root_link w i)
    · simp [hi, Nat.eq_zero_of_le_zero (root_le (Link.refl w 0))]
  outside i hi := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [root_end hw]
    · simp [lt.not_ge]

theorem decode_eq (hw : Valid w) {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    (decode hw).label i = (decode hw).label j ↔ Link w i j := by
  simp [decode, hi, hj, root_eq]

theorem ht_next (hw : Valid w) {i : ℕ} (hi : i < w.length) :
    ht w (i+1) + (move w i).finish = topAt w i := by
  rw [ht, Step.next, ← topAt]
  have h := hw.2 _ hi
  apply Nat.sub_add_cancel
  cases move w i <;> simp [Step.finish] <;> omega

theorem inside_link (hw : Valid w) {a b i : ℕ} (h : Link w a b) (ab : b ≤ w.length)
    (ai : a < i) (ib : i < b) : ht w a ≤ ht w i := by
  obtain _|i := i
  · omega
  have t := ((link_iff (by omega : a ≤ b)).mp h).2 i (by omega) (by omega)
  have u := ht_next hw (show i < w.length by omega)
  have v : (move w i).finish ≤ 1 := by cases move w i <;> decide
  omega

theorem decode_nc (hw : Valid w) : CyclicNC (decode hw) := by
  intro a b c d ab bc cd dw ac bd
  rw [decode_eq hw (by omega) (by omega)] at ac bd ⊢
  have eq := le_antisymm (inside_link hw ac (by omega) ab bc)
    ((inside_link hw bd dw bc cd).trans ac.1.ge)
  exact (link_iff ab.le).mpr ⟨eq,fun i hi hi' =>
    ((link_iff (ab.trans bc).le).mp ac).2 i hi (by omega)⟩

theorem decode_open (hw : Valid w) {i : ℕ} (hi : i < w.length) :
    Opens (decode hw) i ↔ (move w i).start = 1 := by
  rw [opens_iff]
  constructor
  · rintro ⟨j,hj,hj',e⟩
    have t := ((link_iff hj.le).mp ((decode_eq hw hi.le hj').mp e)).2 i le_rfl hj
    unfold topAt at t
    cases h : move w i <;> simp [h, Step.start] at *
  · intro u
    let S := (Ioc i w.length).filter fun j => ht w j ≤ ht w i
    have a : w.length ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi,le_rfl⟩,by rw [hw.1]; omega⟩
    let j := S.min' ⟨_,a⟩
    obtain ⟨hj,ej⟩ := mem_filter.mp (show j ∈ S from min'_mem _ _)
    obtain ⟨ij,jw⟩ := mem_Ioc.mp hj
    have t (k : ℕ) (ik : i ≤ k) (kj : k < j) : ht w i < topAt w k := by
      rcases ik.eq_or_lt with rfl|lt
      · simp [topAt,u]
      · have g : ht w i < ht w k := by
          by_contra! h
          exact kj.not_ge (min'_le S k (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,by omega⟩,h⟩))
        unfold topAt; omega
    refine ⟨j,ij,jw,(decode_eq hw hi.le jw).mpr ((link_iff ij.le).mpr ⟨?_,t⟩)⟩
    have q := t (j-1) (by omega) (by omega)
    have z := ht_next hw (show j-1 < w.length by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at z
    have : (move w (j-1)).finish ≤ 1 := by cases move w (j-1) <;> decide
    omega

theorem decode_close (hw : Valid w) {i : ℕ} (hi : i < w.length) :
    Closes (decode hw) (i+1) ↔ (move w i).finish = 1 := by
  rw [closes_iff _ hi]
  constructor
  · intro e
    let j := (decode hw).label (i+1)
    change j < i+1 at e
    have h := (decode_eq hw (show j ≤ w.length from e.le.trans hi) hi).mp ((decode hw).idem _)
    have t := ((link_iff e.le).mp h).2 i (by omega) (by omega)
    rw [h.1, ← ht_next hw hi] at t
    cases q : move w i <;> simp [q, Step.finish] at *
  · intro d
    let S := (range (i+1)).filter fun j => ht w j ≤ ht w (i+1)
    have a : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [ht]⟩
    let j := S.max' ⟨_,a⟩
    obtain ⟨hj,ej⟩ := mem_filter.mp (show j ∈ S from max'_mem _ _)
    have ji := mem_range.mp hj
    have t (k : ℕ) (jk : j ≤ k) (ki : k < i+1) : ht w (i+1) < topAt w k := by
      by_cases h : k = i
      · subst k; rw [← ht_next hw hi,d]; omega
      · have g : ht w (i+1) < ht w (k+1) := by
          by_contra! e
          have : k+1 ≤ j := le_max' S (k+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩)
          omega
        rw [← ht_next hw (show k < w.length by omega)]; omega
    have tj := t j le_rfl ji
    unfold topAt at tj
    have : (move w j).start ≤ 1 := by cases move w j <;> decide
    have eq : ht w j = ht w (i+1) := by omega
    have link := (link_iff (w := w) ji.le).mpr ⟨eq,by rw [eq]; exact t⟩
    rw [← (decode_eq hw (by omega) hi).mpr link]
    exact lt_of_le_of_lt ((decode hw).le j) ji

theorem encode_decode (hw : Valid w) : encode (decode hw) = w := by
  apply List.ext_getElem (encode_length _)
  intro i hi hi'
  suffices move (encode (decode hw)) i = move w i by
    simpa [move, hi, hi'] using this
  rw [encode_move _ hi']
  have h := decode_open hw hi'
  have g := decode_close hw hi'
  unfold flags
  cases e : move w i <;> simp [h,g,e,Step.start,Step.finish]

/-- A rise followed later by a descent on a single side is exactly the
obstruction. The intervening steps need not be flat. -/
def Quiet (w : List Step) (l : ℕ) : Prop :=
  ∀ i j, i < j → j < l → move w i = up → move w j ≠ down

def Good (w : List Step) : List ℕ → Prop
  | [] => True
  | a :: c => Quiet w (a+1) ∧ Good (w.drop (a+1)) c

theorem move_drop (w : List Step) (k i : ℕ) : move (w.drop k) i = move w (k+i) := by
  simp [move]

theorem good_iff (w : List Step) (cs : List ℕ) :
    Good w cs ↔ ∀ i j, i < j → j < n cs → sameSide cs i (j+1) →
      move w i = up → move w j ≠ down := by
  induction cs generalizing w with
  | nil => simp [Good,sameSide]
  | cons a cs ih =>
    have e : n (a::cs) = a+1+n cs := by simp [n]; omega
    rw [Good, ih, e]
    constructor
    · rintro ⟨h,g⟩ i j ij jn hs
      rw [sameSide] at hs
      rcases hs with hs|⟨ha,hs⟩
      · exact h i j ij (by omega)
      · have p := g (i-(a+1)) (j-(a+1)) (by omega) (by omega)
            (by rw [show j-(a+1)+1=j+1-(a+1) by omega]; exact hs)
        rwa [move_drop,move_drop,Nat.add_sub_of_le ha,Nat.add_sub_of_le (by omega : a+1 ≤ j)] at p
    · intro h
      constructor
      · intro i j ij ja
        exact h i j ij (by omega) (by rw [sameSide]; exact .inl ja)
      · intro i j ij jn hs
        rw [move_drop,move_drop]
        apply h _ _ (by omega) (by omega)
        rw [sameSide]
        exact .inr ⟨by omega,by rw [show a+1+i-(a+1)=i by omega, show a+1+j+1-(a+1)=j+1 by omega]; exact hs⟩

theorem adjacent {p : Partition m} (hn : CyclicNC p) {i : ℕ}
    (ho : Opens p i) (hc : Closes p (i+1)) : Successor p i (i+1) := by
  obtain ⟨j,hj⟩ := ho
  obtain ⟨k,hk⟩ := hc
  rcases (show k ≤ i from Nat.le_of_lt_succ hk.1).eq_or_lt with rfl|lt
  · exact hk
  · have := no_cross hn hk hj lt (by omega)
    have := hj.1
    omega

theorem encode_up (p : Partition m) {i : ℕ} (hi : i < m) :
    move (encode p) i = up ↔ Opens p i ∧ ¬Closes p (i+1) := by
  rw [encode_move p hi]
  unfold flags
  split_ifs <;> simp_all

theorem encode_down (p : Partition m) {i : ℕ} (hi : i < m) :
    move (encode p) i = down ↔ ¬Opens p i ∧ Closes p (i+1) := by
  rw [encode_move p hi]
  unfold flags
  split_ifs <;> simp_all

theorem ends_long {p : Partition m} (hn : CyclicNC p) {a b : ℕ}
    (s : Successor p a b) (h : a+1 < b) :
    move (encode p) a = up ∧ move (encode p) (b-1) = down := by
  have bm := s.2.1
  rw [encode_up p (by omega), encode_down p (by omega), Nat.sub_add_cancel (by omega : 1 ≤ b)]
  refine ⟨⟨⟨_,s⟩, fun e => h.ne (Successor.right_unique (adjacent hn ⟨_,s⟩ e) s)⟩,
    fun e => ?_, ⟨_,s⟩⟩
  have l : Closes p (b-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]; exact ⟨_,s⟩
  have r := adjacent hn e l
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at r
  have := r.left_unique s
  omega

theorem peak_arc {p : Partition m} (hn : CyclicNC p) {i j : ℕ}
    (ij : i < j) (jm : j < m) (u : move (encode p) i = up) (d : move (encode p) j = down) :
    ∃ a b, i ≤ a ∧ b ≤ j+1 ∧ a+1 < b ∧ Successor p a b := by
  obtain ⟨⟨b,hb⟩,hc⟩ := (encode_up p (by omega)).mp u
  obtain ⟨ho,a,ha⟩ := (encode_down p jm).mp d
  have ib := hb.1
  have aj := ha.1
  by_cases h : b ≤ j+1
  · refine ⟨i,b,le_rfl,h,?_,hb⟩
    by_contra! h
    have e : b = i+1 := by omega
    exact hc ⟨i,e ▸ hb⟩
  · refine ⟨a,j+1,?_,le_rfl,?_,ha⟩
    · by_contra! e
      have := no_cross hn ha hb e (by omega)
      omega
    · by_contra! e
      have eq : a = j := by omega
      exact ho ⟨_,eq ▸ ha⟩

theorem clean_good {p : Partition (n cs)} (hn : CyclicNC p) :
    Clean cs p ↔ Good (encode p) cs := by
  rw [good_iff]
  constructor
  · intro hc i j ij jn hs u d
    obtain ⟨a,b,ia,bj,h,s⟩ := peak_arc hn ij jn u d
    exact hc a b ⟨subSide hs ia bj,h,s⟩
  · rintro h a b ⟨hs,ab,s⟩
    obtain ⟨u,d⟩ := ends_long hn s ab
    have := s.2.1
    exact h a (b-1) (by omega) (by omega)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]; exact hs) u d

/-! ## The weight of the endpoint encoding -/

def run : List Step → ℕ → P
  | [], h => delta h
  | s::w, h => if s.allowed h then X ^ s.start * run w (s.next h) else 0

def stops (w : List Step) := (w.map Step.finish).sum

theorem move_cons (s : Step) (w : List Step) (i : ℕ) : move (s::w) (i+1) = move w i := by
  simp [move]

def follow (w : List Step) (h : ℕ) : ℕ → ℕ
  | 0 => h
  | i+1 => (move w i).next (follow w h i)

def Returns (w : List Step) (h : ℕ) :=
  follow w h w.length = 0 ∧ ∀ i, i < w.length → (move w i).allowed (follow w h i)

theorem follow_zero (w : List Step) (i : ℕ) : follow w 0 i = ht w i := by
  induction i <;> simp_all [ht,follow]

theorem follow_cons (s : Step) (w : List Step) (h i : ℕ) :
    follow (s::w) h (i+1) = follow w (s.next h) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [follow,move_cons,ih,follow]

theorem returns_cons (s : Step) (w : List Step) (h : ℕ) :
    Returns (s::w) h ↔ s.allowed h ∧ Returns w (s.next h) := by
  simp only [Returns,List.length_cons,follow_cons]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨b 0 (by omega),a,fun i hi => ?_⟩
    simpa only [move_cons,follow_cons] using b (i+1) (by omega)
  · rintro ⟨a,b,c⟩
    refine ⟨b,fun i hi => ?_⟩
    cases i with
    | zero => exact a
    | succ i => rw [move_cons,follow_cons]; exact c i (by omega)

theorem run_weight (w : List Step) (h : ℕ) :
    X ^ h * run w h = if Returns w h then X ^ stops w else 0 := by
  induction w generalizing h with
  | nil => cases h <;> simp [Returns,follow,run,delta,stops]
  | cons s w ih =>
    rw [run, returns_cons]
    by_cases hs : s.allowed h
    · have ht : s.next h + s.finish = h+s.start := by
        apply Nat.sub_add_cancel
        unfold Step.allowed at hs
        cases s <;> simp [Step.start,Step.finish] at *; omega
      simp only [hs, ↓reduceIte]
      rw [← mul_assoc, ← pow_add, ← ht, add_comm (s.next h), pow_add, mul_assoc, ih]
      simp [stops,pow_add, mul_ite]
    · simp [hs]

theorem run_zero (w : List Step) : run w 0 = if Valid w then X ^ stops w else 0 := by
  simpa [Valid, Returns, follow_zero, Step.allowed, topAt] using run_weight w 0

theorem stops_encode (p : Partition m) (hm : 0 < m) : stops (encode p) = p.rank + 1 := by
  have H : stops (encode p) =
      ∑ i ∈ range m, if p.label (i+1) < i+1 then 1 else (0:ℕ) := by
    simp only [stops,encode,List.map_map]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine sum_congr rfl ?_
    intro i hi
    simp only [Function.comp_apply]
    simp only [← closes_iff p (show i+1 ≤ m from mem_range.mp hi)]
    unfold flags; split_ifs <;> rfl
  have b : p.blocks = (range (m+1)).filter (fun i => ¬p.label i < i) := by
    ext i
    simp only [Partition.blocks,mem_image,mem_filter,mem_range,not_lt]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [p.idem]; have := p.le j; omega
    · rintro ⟨hi,he⟩
      have := p.le i
      have e : i < m := by
        by_contra! h
        have := p.outside i h
        omega
      exact ⟨i,e,by omega⟩
  have c := card_filter_add_card_filter_not (s := range (m+1)) (fun i => p.label i < i)
  have s : ((range (m+1)).filter fun i => p.label i < i).card =
      ∑ i ∈ range (m+1), if p.label i < i then 1 else (0:ℕ) := by simp
  rw [← b, card_range, s, sum_range_succ', ← H] at c
  simp only [not_lt_zero, ite_false, add_zero] at c
  have le : p.blocks.card ≤ m := (card_image_le.trans (card_range m).le)
  unfold Partition.rank
  omega

theorem run_encode (p : Partition m) (hm : 0 < m) :
    run (encode p) 0 = X * X ^ p.rank := by
  simp only [run_zero, encode_valid p, ↓reduceIte, stops_encode p hm, pow_succ']

/-! ## Finite sums over words -/

def alphabet : Finset Step := {up,down,join,stay}

def words : ℕ → Finset (List Step)
  | 0 => {[]}
  | k+1 => (alphabet ×ˢ words k).image (fun a => a.1 :: a.2)

theorem mem_words (w : List Step) (k : ℕ) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons s w =>
      have a : s ∈ alphabet := by cases s <;> simp [alphabet]
      simp [words,ih,a]

def total (k : ℕ) (f : List Step → Prop) (h : ℕ) : P :=
  ∑ w ∈ words k, if f w then run w h else 0

theorem total_congr (k : ℕ) {f g : List Step → Prop} (h : ℕ)
    (e : ∀ w, w.length = k → (f w ↔ g w)) : total k f h = total k g h := by
  apply sum_congr rfl
  intro w hw
  simp only [e w ((mem_words w k).mp hw)]

theorem total_succ (k : ℕ) (f : List Step → Prop) (h : ℕ) :
    total (k+1) f h =
      X * (total k (fun w => f (up::w)) (h+1) + total k (fun w => f (join::w)) h) +
      if h = 0 then 0 else total k (fun w => f (down::w)) (h-1) +
        total k (fun w => f (stay::w)) h := by
  unfold total
  have hinj : Function.Injective (fun a : Step × List Step => a.1 :: a.2) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e; simpa using e
  rw [words, sum_image hinj.injOn, sum_product]
  have hpos : 0 < h ↔ h ≠ 0 := Nat.pos_iff_ne_zero
  by_cases eh : h=0
  · subst h
    simp [alphabet,run,Step.allowed,Step.next,Step.start,Step.finish, mul_add, mul_sum, mul_ite]
  · simp [alphabet,run,Step.allowed,Step.next,Step.start,Step.finish, hpos,eh, mul_add, mul_sum,
      mul_ite]
    ring

theorem total_ordinary (k h : ℕ) : total k (fun _ => True) h = walk k h := by
  induction k generalizing h with
  | zero => simp [total,words,run,walk]
  | succ k ih => rw [total_succ,walk,M]; simp only [ih]

theorem total_encode (hm : 0 < m) (f : List Step → Prop) :
    total m f 0 = X * ∑ p ∈ ordinary m with f (encode p), (X:P)^p.rank := by
  have h : total m f 0 =
      ∑ w ∈ words m with Valid w ∧ f w, run w 0 := by
    rw [total,sum_filter]
    apply sum_congr rfl
    intro w _
    rw [run_zero]
    split_ifs <;> tauto
  rw [h, mul_sum]
  symm
  refine sum_bij (fun p _ => encode p) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨(mem_words _ _).mpr (encode_length p), encode_valid p,
      (mem_filter.mp hp).2⟩
  · intro p hp q hq
    exact encode_inj (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp (mem_filter.mp hq).1).2
  · intro w hw
    obtain ⟨h,hv,hf⟩ := mem_filter.mp hw
    obtain rfl := (mem_words _ _).mp h
    exact ⟨decode hv,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,decode_nc hv⟩,
      by rwa [encode_decode]⟩,encode_decode hv⟩
  · intro p _
    exact (run_encode p hm).symm

/-- Equality with the ordinary rank enumerator on any positive number
of cyclically ordered points. -/
theorem ordinary_narayana (j : ℕ) (hj : 0 < j) :
    ∑ p ∈ ordinary j, (X:P)^p.rank = N j := by
  apply mul_left_cancel₀ (show (X:P) ≠ 0 from X_ne_zero)
  have e := total_encode hj (fun _ => True)
  simp [total_ordinary] at e
  rw [← e]
  obtain _|k := j
  · omega
  exact walk_narayana k

def NoDown (w : List Step) (l : ℕ) := ∀ i, i < l → move w i ≠ down

theorem noDown_cons (s : Step) (w : List Step) (l : ℕ) :
    NoDown (s::w) (l+1) ↔ s ≠ down ∧ NoDown w l := by
  constructor
  · exact fun h => ⟨h 0 (by omega), fun i hi => by simpa only [move_cons] using h (i+1) (by omega)⟩
  · rintro ⟨h,g⟩ (_|i) hi
    · exact h
    · rw [move_cons]; exact g i (by omega)

theorem quiet_cons (s : Step) (w : List Step) (l : ℕ) :
    Quiet (s::w) (l+1) ↔ if s = up then NoDown w l else Quiet w l := by
  split
  next e =>
    subst s
    constructor
    · exact fun h i hi => by
        simpa only [move_cons] using h 0 (i+1) (by omega) (by omega) rfl
    · intro h i j ij hj _
      obtain _|j := j
      · omega
      rw [move_cons]; exact h _ (by omega)
  next e =>
    constructor
    · intro h i j ij hj
      simpa only [move_cons] using h (i+1) (j+1) (by omega) (by omega)
    · intro h i j ij hj
      cases i with
      | zero => exact fun hu => (e hu).elim
      | succ i =>
        obtain _|j := j
        · omega
        rw [move_cons,move_cons]; exact h _ _ (by omega) (by omega)

theorem rising_total (f : List Step → Prop) (l k h : ℕ) :
    total (l+k) (fun w => NoDown w l ∧ f (w.drop l)) h = rising (total k f) l h := by
  induction l generalizing h with
  | zero => simp [NoDown,rising]
  | succ l ih =>
    rw [Nat.succ_add,total_succ,rising]
    have z (b : ℕ) : total (l+k) (fun _ => False) b = 0 := by simp [total]
    simp [noDown_cons,ih,z]

theorem side_total (f : List Step → Prop) (l k h : ℕ) :
    total (l+k) (fun w => Quiet w l ∧ f (w.drop l)) h = side (total k f) l h := by
  induction l generalizing h with
  | zero => simp [Quiet,side]
  | succ l ih =>
    rw [Nat.succ_add,total_succ,side]
    simp [quiet_cons,ih,rising_total]

theorem polygon_total (c : List ℕ) (h : ℕ) :
    total (n c) (fun w => Good w c) h = polygonWalk c h := by
  induction c generalizing h with
  | nil => simp [n,Good,total,words,run,polygonWalk]
  | cons a c ih =>
    rw [show n (a::c) = (a+1)+n c by simp [n]; omega, polygonWalk]
    simp only [Good]
    rw [side_total (fun w => Good w c) (a+1) (n c) h, funext ih]

/-- Theorem 1.1. The left hand side is the sum over the geometric
partitions, with no enumerative hypotheses on the polygon. -/
theorem full (G : Polygon cs) : ι (R G) = L_z ((boundary cs).map ι) := by
  have h : polygonWalk cs 0 = X * R G := by
    rw [← polygon_total, total_encode G.size_pos, R]
    congr 2
    ext p
    simp only [mem_filter, ordinary, mem_univ, true_and, carrier]
    exact and_congr_right fun hn => (clean_good hn).symm
  apply mul_left_cancel₀ Z_ne
  rw [← show Z * fullValue cs = Z * L_z ((boundary cs).map ι) from rfl,
      ← polygonWalk_full, h, map_mul]
  rfl

theorem multiset_invariance {cs' : List ℕ} (G : Polygon cs) (G' : Polygon cs')
    (h : cs.Perm cs') : R G = R G' := by
  apply IsFractionRing.injective P K
  change ι (R G) = ι (R G')
  rw [full,full]
  exact fullValue_perm h

theorem triangle (G : Polygon [1,1,1]) :
    R G = 1+12*X+34*X^2+35*X^3+12*X^4+X^5 := by
  apply IsFractionRing.injective P K
  change ι (R G) = ι _
  rw [full, show L_z ((boundary [1,1,1]).map ι) = fullValue [1,1,1] from rfl, triangle_value]
  simp [map_ofNat,Z]

/-! ## Maximal intervals and cancellation inside them -/

def Subs (e d : Arc) := d.1 ≤ e.1 ∧ e.2 ≤ d.2

theorem Subs.refl (e : Arc) : Subs e e := ⟨le_rfl,le_rfl⟩
theorem Subs.trans {a b c : Arc} (h : Subs a b) (g : Subs b c) : Subs a c :=
  ⟨g.1.trans h.1,h.2.trans g.2⟩
theorem Subs.antisymm {a b : Arc} (h : Subs a b) (g : Subs b a) : a = b :=
  Prod.ext (le_antisymm g.1 h.1) (le_antisymm h.2 g.2)

def Separated (T : Finset Arc) : Prop :=
  ∀ e ∈ T, ∀ d ∈ T, e ≠ d → e.2 ≤ d.1 ∨ d.2 ≤ e.1

theorem mem_arcs {e : Arc} :
    e ∈ arcs cs ↔ e.1+1 < e.2 ∧ e.2 ≤ n cs ∧ sameSide cs e.1 e.2 := by
  simp only [arcs, mem_filter,mem_product,mem_range]
  grind

theorem outer_sub (S : Finset Arc) : outer S ⊆ S := filter_subset _ _

theorem above {S : Finset Arc} {e : Arc} (he : e ∈ S) :
    ∃ d ∈ outer S, Subs e d := by
  let U := S.filter (Subs e)
  obtain ⟨d,hd,hmax⟩ := exists_max_image U (fun x => x.2 + (S.sup Prod.fst - x.1))
    ⟨e,mem_filter.mpr ⟨he,Subs.refl _⟩⟩
  obtain ⟨hd',ed⟩ := mem_filter.mp hd
  refine ⟨d,mem_filter.mpr ⟨hd',?_⟩,ed⟩
  intro x hx h₁ h₂
  have h := hmax x (mem_filter.mpr ⟨hx,ed.trans ⟨h₁,h₂⟩⟩)
  have le : d.1 ≤ S.sup Prod.fst := le_sup (f := Prod.fst) hd'
  exact Prod.ext (by omega) (by omega)

theorem outer_iff (S T : Finset Arc) (ht : T ⊆ arcs cs) (hsep : Separated T) :
    outer S = T ↔ T ⊆ S ∧ ∀ e ∈ S, ∃ d ∈ T, Subs e d := by
  have anti : ∀ e ∈ T, ∀ d ∈ T, Subs e d → e = d := by
    intro e he d hd ed
    by_contra ne
    have := (mem_arcs.mp (ht he)).1
    obtain ⟨_,_⟩ := ed
    rcases hsep e he d hd ne with h|h <;> omega
  constructor
  · rintro rfl; exact ⟨outer_sub _, fun _ h => above h⟩
  · rintro ⟨h₁,h₂⟩
    apply Subset.antisymm
    · intro e he
      obtain ⟨he',h⟩ := mem_filter.mp he
      obtain ⟨d,hd,ed⟩ := h₂ e he'
      rwa [← h d (h₁ hd) ed.1 ed.2]
    · intro e he
      refine mem_filter.mpr ⟨h₁ he,?_⟩
      intro d hd hl hr
      obtain ⟨a,ha,da⟩ := h₂ d hd
      have ed : Subs e d := ⟨hl,hr⟩
      obtain rfl := anti _ he _ ha (ed.trans da)
      exact da.antisymm ed

theorem compatible_sep {S : Finset Arc} (h : Compatible cs S) :
    S ⊆ arcs cs ∧ Separated (outer S) := by
  have ne : ((ordinary (n cs)).filter fun p => S ⊆ marked cs p).Nonempty := by
    by_contra e
    exact h (by simp [F,not_nonempty_iff_eq_empty.mp e])
  obtain ⟨p,hp⟩ := ne
  obtain ⟨hn,hs⟩ := mem_filter.mp hp
  have nc := (mem_filter.mp hn).2
  refine ⟨hs.trans (filter_subset _ _),?_⟩
  have aux : ∀ e ∈ outer S, ∀ d ∈ outer S, e.1 ≤ d.1 → e ≠ d → e.2 ≤ d.1 := by
    intro e he d hd le ne
    have a := (mem_filter.mp (hs (outer_sub _ he))).2
    have b := (mem_filter.mp (hs (outer_sub _ hd))).2
    rcases le.eq_or_lt with eq|lt
    · have y := a
      rw [eq] at y
      exact (ne (Prod.ext eq (y.right_unique b))).elim
    by_contra! g
    exact ne ((mem_filter.mp hd).2 _ (outer_sub _ he) le (no_cross nc a b lt g).le)
  intro e he d hd ne
  exact (le_total e.1 d.1).imp (fun le => aux _ he _ hd le ne) (fun le => aux _ hd _ he le ne.symm)

/-- All unselected edges are unit tiles. Thus a tiling has a canonical
representation by just its long intervals. -/
def IsTiling (cs : List ℕ) (T : Finset Arc) := T ⊆ arcs cs ∧ Separated T

theorem unique_assignment {S : Finset Arc} (h : Compatible cs S) :
    ∃! T, IsTiling cs T ∧ ∀ e, e ∈ T ↔ e ∈ S ∧ ∀ d ∈ S,
      d.1 ≤ e.1 → e.2 ≤ d.2 → d = e := by
  obtain ⟨hs,hsep⟩ := compatible_sep h
  refine ⟨outer S,⟨⟨(outer_sub S).trans hs,hsep⟩,fun _ => mem_filter⟩,?_⟩
  intro T ht
  ext e
  exact (ht.2 e).trans (by simp only [outer,mem_filter])

def groupIE (cs : List ℕ) (T : Finset Arc) : P :=
  ∑ S ∈ (arcs cs).powerset with outer S = T, (-1:P)^S.card * F cs S

def innerFree (T U : Finset Arc) :=
  ∀ d ∈ T, d ∈ U ∧ ∀ e ∈ U, Subs e d → e = d

theorem sign_interval (U T : Finset Arc) :
    (∑ S ∈ U.powerset with T ⊆ S, (-1:P)^S.card) = if U = T then (-1:P)^T.card else 0 := by
  by_cases h : T ⊆ U
  · have eq : (∑ S ∈ U.powerset with T ⊆ S, (-1:P)^S.card) =
        (-1:P)^T.card * ∑ S ∈ (U \ T).powerset, (-1:P)^S.card := by
      rw [mul_sum]
      symm
      refine sum_bij (fun S _ => T ∪ S) ?_ ?_ ?_ ?_
      · intro S hs
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h
          ((mem_powerset.mp hs).trans sdiff_subset)),subset_union_left⟩
      · intro A ha B hb e
        have a := mem_powerset.mp ha
        have b := mem_powerset.mp hb
        ext x
        have t := Finset.ext_iff.mp e x
        simp only [mem_union] at t
        by_cases hx : x ∈ T
        · exact iff_of_false (fun z => (mem_sdiff.mp (a z)).2 hx)
            (fun z => (mem_sdiff.mp (b z)).2 hx)
        · simpa [hx] using t
      · intro S hs
        obtain ⟨g,t⟩ := mem_filter.mp hs
        exact ⟨S \ T,mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp g) le_rfl),
          union_sdiff_of_subset t⟩
      · intro S hs
        have d : Disjoint T S := disjoint_left.mpr fun _ x y =>
          (mem_sdiff.mp (mem_powerset.mp hs y)).2 x
        rw [card_union_of_disjoint d,pow_add]
    rw [eq,ie_sign]
    simp only [sdiff_eq_empty_iff_subset]
    by_cases e : U = T
    · subst U; simp
    · simp [e, show ¬U ⊆ T from fun g => e (Subset.antisymm g h)]
  · have e : (U.powerset.filter fun S => T ⊆ S) = ∅ :=
      filter_eq_empty_iff.mpr (fun _ hs g => h (g.trans (mem_powerset.mp hs)))
    rw [e,sum_empty]
    split <;> simp_all

theorem inner_cancel {T : Finset Arc} (ht : IsTiling cs T) (p : Partition (n cs)) :
    (∑ S ∈ (arcs cs).powerset with outer S = T,
      if S ⊆ marked cs p then (-1:P)^S.card else 0) =
      if innerFree T (marked cs p) then (-1:P)^T.card else 0 := by
  let U := (marked cs p).filter (fun e => ∃ d ∈ T, Subs e d)
  have seteq :
      (((arcs cs).powerset.filter (fun S => outer S = T)).filter
        (fun S => S ⊆ marked cs p)) = U.powerset.filter (fun S => T ⊆ S) := by
    ext S
    simp only [mem_filter,mem_powerset,outer_iff S T ht.1 ht.2]
    constructor
    · rintro ⟨⟨_,h,g⟩,r⟩
      exact ⟨fun e he => mem_filter.mpr ⟨r he,g e he⟩,h⟩
    · rintro ⟨h,g⟩
      have a : S ⊆ marked cs p := h.trans (filter_subset _ _)
      exact ⟨⟨a.trans (filter_subset _ _),g,fun _ he => (mem_filter.mp (h he)).2⟩,a⟩
  have eq : U = T ↔ innerFree T (marked cs p) := by
    constructor
    · intro e d hd
      have dm : d ∈ U := e.symm ▸ hd
      refine ⟨(mem_filter.mp dm).1,?_⟩
      intro a ha ad
      have at' : a ∈ U := mem_filter.mpr ⟨ha,d,hd,ad⟩
      rw [e] at at'
      by_contra ne
      have := (mem_arcs.mp (ht.1 at')).1
      obtain ⟨_,_⟩ := ad
      rcases ht.2 a at' d hd ne with h|h <;> omega
    · intro h
      apply Subset.antisymm
      · intro a ha
        obtain ⟨g,d,hd,ad⟩ := mem_filter.mp ha
        rwa [(h d hd).2 a g ad]
      · exact fun d hd => mem_filter.mpr ⟨(h d hd).1,d,hd,Subs.refl _⟩
  rw [← sum_filter,seteq,sign_interval]
  simp only [eq]

theorem group_cancel {T : Finset Arc} (ht : IsTiling cs T) :
    groupIE cs T = (-1:P)^T.card * ∑ p ∈ ordinary (n cs) with innerFree T (marked cs p),
      X ^ p.rank := by
  unfold groupIE F
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  have e (S : Finset Arc) : (if outer S = T then
      ∑ p ∈ ordinary (n cs), (if S ⊆ marked cs p then (-1:P)^S.card * X ^ p.rank else 0)
      else 0) = ∑ p ∈ ordinary (n cs),
        (if outer S = T then (if S ⊆ marked cs p then (-1:P)^S.card else 0) else 0) * X ^ p.rank := by
    by_cases h : outer S = T <;> simp [h,ite_mul]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p _
  rw [← sum_mul, ← sum_filter,inner_cancel ht]
  simp [ite_mul]

/-- Minimal intervals are precisely a rise, a (possibly empty) run of
level steps and a descent. -/
def Peak (w : List Step) (a b : ℕ) :=
  move w a = up ∧ move w (b-1) = down ∧
    ∀ k, a < k → k+1 < b → move w k ≠ up ∧ move w k ≠ down

theorem peak_iff {p : Partition (n cs)} (hn : CyclicNC p) {d : Arc} (hd : d ∈ arcs cs) :
    Peak (encode p) d.1 d.2 ↔ d ∈ marked cs p ∧ ∀ e ∈ marked cs p, Subs e d → e = d := by
  obtain ⟨ab,bm,hs⟩ := mem_arcs.mp hd
  have sub {i j : ℕ} (ij : i < j) (ai : d.1 ≤ i) (jb : j+1 ≤ d.2)
      (u : move (encode p) i = up) (v : move (encode p) j = down) :
      ∃ e ∈ marked cs p, i ≤ e.1 ∧ e.2 ≤ j+1 := by
    obtain ⟨a,b,ia,bj,h,s⟩ := peak_arc hn ij (by omega) u v
    have m : (a,b) ∈ arcs cs := mem_arcs.mpr ⟨h,s.2.1,subSide hs (ai.trans ia) (bj.trans jb)⟩
    exact ⟨(a,b),mem_filter.mpr ⟨m,s⟩,ia,bj⟩
  constructor
  · rintro ⟨u,v,g⟩
    have uniq (e : Arc) (he : e ∈ marked cs p) (ed : Subs e d) : e = d := by
      obtain ⟨z,s⟩ := mem_filter.mp he
      have l := (mem_arcs.mp z).1
      obtain ⟨x,y⟩ := ends_long hn s l
      obtain ⟨h₁,h₂⟩ := ed
      apply Prod.ext
      · by_contra ne
        exact (g e.1 (by omega) (by omega)).1 x
      · by_contra ne
        exact (g (e.2-1) (by omega) (by omega)).2 y
    obtain ⟨e,he,ae,eb⟩ := sub (by omega) le_rfl (by omega) u v
    exact ⟨uniq e he ⟨ae,by omega⟩ ▸ he, uniq⟩
  · rintro ⟨hd',g⟩
    obtain ⟨u,v⟩ := ends_long hn (mem_filter.mp hd').2 ab
    refine ⟨u,v,fun k ak kb => ⟨?_,?_⟩⟩
    · intro x
      obtain ⟨e,he,ke,eb⟩ := sub (by omega) ak.le (by omega) x v
      have eq := g e he ⟨by omega,by omega⟩
      rw [eq] at ke; omega
    · intro x
      obtain ⟨e,he,ae,ek⟩ := sub ak le_rfl kb.le u x
      have eq := g e he ⟨ae,by omega⟩
      rw [eq] at ek; omega

/-- Absolute positions of the long tiles. Units are implicit in the
complement. -/
def locs (o : ℕ) : List ℕ → Finset Arc
  | [] => ∅
  | 0::t => locs (o+1) t
  | (d+1)::t => insert (o,o+(d+2)) (locs (o+(d+2)) t)

theorem locs_bound {o : ℕ} {t : List ℕ} {e : Arc} (h : e ∈ locs o t) :
    o ≤ e.1 ∧ e.1+1 < e.2 ∧ e.2 ≤ o + spanTiles t := by
  induction t generalizing o with
  | nil => simp [locs] at h
  | cons d t ih =>
    have eq : spanTiles (d::t) = d+1 + spanTiles t := rfl
    rw [eq]
    cases d with
    | zero =>
      rw [locs] at h
      have := ih h; omega
    | succ d =>
      rw [locs,mem_insert] at h
      rcases h with rfl|h
      · dsimp; omega
      · have := ih h; omega

theorem locs_sep (o : ℕ) (t : List ℕ) : Separated (locs o t) := by
  induction t generalizing o with
  | nil => simp [locs,Separated]
  | cons d t ih =>
    cases d with
    | zero => exact ih _
    | succ d =>
      intro a ha b hb ne
      rw [locs,mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · contradiction
      · exact .inl (locs_bound hb).1
      · exact .inr (locs_bound ha).1
      · exact ih _ _ ha _ hb ne

/-- Subdivide at the leftmost edge. A forced interval begins there
if one exists, otherwise that edge is a unit. -/
theorem locs_exists (l o : ℕ) (T : Finset Arc) (hs : Separated T)
    (hb : ∀ e ∈ T, o ≤ e.1 ∧ e.1+1 < e.2 ∧ e.2 ≤ o+l) :
    ∃ t, spanTiles t = l ∧ locs o t = T := by
  induction l using Nat.strong_induction_on generalizing o T with
  | h l ih =>
    by_cases h : l = 0
    · refine ⟨[],by simp [spanTiles,h],?_⟩
      rw [locs]
      exact (eq_empty_iff_forall_notMem.mpr fun e he => by have := hb e he; omega).symm
    by_cases g : ∃ e ∈ T, e.1 = o
    · obtain ⟨⟨a,b⟩,he,rfl⟩ := g
      have h' := hb (a,b) he
      dsimp at h' ⊢
      let d := b-a-2
      have hd : a+(d+2) = b := by unfold d; omega
      have ht : Separated (T.erase (a,b)) := fun e x f y =>
        hs e (mem_of_mem_erase x) f (mem_of_mem_erase y)
      obtain ⟨t,st,et⟩ := ih (l-(d+2)) (by omega) b (T.erase (a,b)) ht (by
        intro e hmem
        obtain ⟨hne,hx⟩ := mem_erase.mp hmem
        have z := hb e hx
        have q := hs e hx (a,b) he hne
        dsimp at q
        omega)
      refine ⟨(d+1)::t,?_,?_⟩
      · change d+2 + spanTiles t = l
        omega
      · rw [locs,hd,et,insert_erase he]
    · obtain ⟨t,st,et⟩ := ih (l-1) (by omega) (o+1) T hs (by
        intro e he
        have := hb e he
        have ne : e.1 ≠ o := fun e' => g ⟨e,he,e'⟩
        omega)
      exact ⟨0::t,show 1 + spanTiles t = l by omega,et⟩

theorem locs_injective {t u : List ℕ} {o : ℕ}
    (hl : spanTiles t = spanTiles u) (he : locs o t = locs o u) : t = u := by
  induction t generalizing u o with
  | nil =>
    cases u
    · rfl
    · simp [spanTiles] at hl; omega
  | cons d t ih =>
    cases u with
    | nil => simp [spanTiles] at hl
    | cons e u =>
      change d+1 + spanTiles t = e+1 + spanTiles u at hl
      cases d <;> cases e
      · rw [locs,locs] at he
        exact congrArg (List.cons 0) (ih (by omega) he)
      · rename_i e
        rw [locs,locs] at he
        have h : (o,o+(e+2)) ∈ locs (o+1) t := by rw [he]; exact mem_insert_self _ _
        have := (locs_bound h).1
        simp at this
      · rename_i d
        rw [locs,locs] at he
        have h : (o,o+(d+2)) ∈ locs (o+1) u := by rw [← he]; exact mem_insert_self _ _
        have := (locs_bound h).1
        simp at this
      · rename_i d e
        rw [locs,locs] at he
        have h : (o,o+(d+2)) ∈ insert (o,o+(e+2)) (locs (o+(e+2)) u) := by
          rw [← he]; exact mem_insert_self _ _
        have eq : d = e := by
          rcases mem_insert.mp h with eq|h
          · simpa using eq
          · have := (locs_bound h).1
            dsimp at this; omega
        subst e
        have no (v : List ℕ) : (o,o+(d+2)) ∉ locs (o+(d+2)) v := by
          intro x
          have := (locs_bound x).1
          dsimp at this; omega
        have hh := congrArg (fun S : Finset Arc => S.erase (o,o+(d+2))) he
        simp only [erase_insert (no _)] at hh
        exact congrArg (List.cons _) (ih (by omega) hh)

def boundaryTilings (cs : List ℕ) :=
  (tilings (n cs)).filter fun t => locs 0 t ⊆ arcs cs

theorem unique_tiling {S : Finset Arc} (h : Compatible cs S) :
    ∃! t, t ∈ boundaryTilings cs ∧ locs 0 t = outer S := by
  obtain ⟨hs,sep⟩ := compatible_sep h
  have h' := (outer_sub S).trans hs
  obtain ⟨t,st,et⟩ := locs_exists (n cs) 0 (outer S) sep (by
    intro e he
    obtain ⟨a,b,_⟩ := mem_arcs.mp (h' he)
    exact ⟨by omega,a,by omega⟩)
  refine ⟨t,⟨mem_filter.mpr ⟨(mem_tilings _ _).mpr st,by rwa [et]⟩,et⟩,?_⟩
  rintro u ⟨hu,eu⟩
  exact locs_injective (((mem_tilings _ _).mp (mem_filter.mp hu).1).trans st.symm)
    (eu.trans et.symm)

/-! ## Evaluation of a fixed tiling -/

def Flat (s : Step) := s ≠ up ∧ s ≠ down

def Closing (d : ℕ) (w : List Step) :=
  move w d = down ∧ ∀ i, i < d → Flat (move w i)

theorem closing_cons (s : Step) (d : ℕ) (w : List Step) :
    Closing (d+1) (s::w) ↔ Flat s ∧ Closing d w := by
  rw [Closing,move_cons]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨g 0 (by omega), h, fun i hi => by simpa only [move_cons] using g (i+1) (by omega)⟩
  · rintro ⟨h,g,u⟩
    refine ⟨g,?_⟩
    rintro (_|i) hi
    · exact h
    · rw [move_cons]; exact u i (by omega)

theorem total_false (k h : ℕ) : total k (fun _ => False) h = 0 := by simp [total]

theorem closing_total (f : List Step → Prop) (d k h : ℕ) :
    total (d+1+k) (fun w => Closing d w ∧ f (w.drop (d+1))) (h+1) =
      (1+X)^d * total k f h := by
  induction d with
  | zero =>
    rw [Nat.succ_add, Nat.zero_add,total_succ]
    have e (s : Step) (w : List Step) : Closing 0 (s::w) ↔ s = down := by
      simp [Closing,move]
    simp [e,total_false]
  | succ d ih =>
    rw [Nat.succ_add,total_succ]
    simp [closing_cons,Flat,total_false,ih,pow_succ]
    ring

theorem peak_head (s : Step) (d : ℕ) (w : List Step) :
    Peak (s::w) 0 (d+2) ↔ s = up ∧ Closing d w := by
  unfold Peak
  constructor
  · rintro ⟨u,v,g⟩
    exact ⟨u,v,fun i hi => by
      simpa only [Flat,move_cons] using g (i+1) (by omega) (by omega)⟩
  · rintro ⟨u,v,g⟩
    refine ⟨u,v,?_⟩
    rintro (_|i) hi hi'
    · omega
    · rw [move_cons]; exact g i (by omega)

theorem peak_total (f : List Step → Prop) (d k h : ℕ) :
    total (d+2+k) (fun w => Peak w 0 (d+2) ∧ f (w.drop (d+2))) h =
      X * (1+X)^d * total k f h := by
  rw [Nat.succ_add,total_succ]
  simp [peak_head,total_false,closing_total, mul_assoc]

def Forced (o : ℕ) (t : List ℕ) (w : List Step) :=
  ∀ e ∈ locs o t, Peak w (e.1-o) (e.2-o)

theorem shifted_peak (w : List Step) (o l a b : ℕ) (ha : o+l ≤ a) (hb : a < b) :
    Peak w (a-o) (b-o) ↔ Peak (w.drop l) (a-(o+l)) (b-(o+l)) := by
  simp only [Peak,move_drop]
  rw [show l+(a-(o+l))=a-o by omega,show l+(b-(o+l)-1)=b-o-1 by omega]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro g i hi hi'; exact g _ (by omega) (by omega)
  · intro g i hi hi'
    have h := g (i-l) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (show l ≤ i by omega)] at h

theorem forced_shift (o l : ℕ) (t : List ℕ) (w : List Step) :
    (∀ e ∈ locs (o+l) t, Peak w (e.1-o) (e.2-o)) ↔ Forced (o+l) t (w.drop l) := by
  unfold Forced
  refine forall_congr' fun e => forall_congr' fun he => ?_
  obtain ⟨a,b,_⟩ := locs_bound he
  exact shifted_peak w o l _ _ a (by omega)

theorem forced_unit (o : ℕ) (t : List ℕ) (s : Step) (w : List Step) :
    Forced o (0::t) (s::w) ↔ Forced (o+1) t w := by
  rw [Forced,locs,forced_shift]
  rfl

theorem forced_long (o d : ℕ) (t : List ℕ) (w : List Step) :
    Forced o ((d+1)::t) w ↔ Peak w 0 (d+2) ∧ Forced (o+(d+2)) t (w.drop (d+2)) := by
  rw [Forced,locs,forall_mem_insert,forced_shift]
  simp

theorem forced_total (t : List ℕ) (o h : ℕ) :
    (-1:P)^(locs o t).card * total (spanTiles t) (Forced o t) h =
      longProduct t * walk (units t) h := by
  induction t generalizing h o with
  | nil =>
    simp [locs,spanTiles,Forced,longProduct,units,total,words,run,walk]
  | cons d t ih =>
    cases d with
    | zero =>
      have l : spanTiles (0::t) = spanTiles t + 1 := by
        change 1 + spanTiles t = _; omega
      have u : units (0::t) = units t + 1 := by simp [units]
      have prod : longProduct (0::t) = longProduct t := by simp [longProduct]
      rw [l,u,prod,locs,total_succ,walk,M]
      simp only [forced_unit]
      by_cases eh : h = 0
      · simp only [eh,ite_true,add_zero,mul_add,← mul_assoc]
        simp only [mul_right_comm _ X, mul_assoc,ih]
      · simp only [eh,ite_false,mul_add]
        linear_combination X * ih (o+1) (h+1) + X * ih (o+1) h +
          ih (o+1) (h-1) + ih (o+1) h
    | succ d =>
      have l : spanTiles ((d+1)::t) = d+2+spanTiles t := rfl
      have u : units ((d+1)::t) = units t := by simp [units]
      have prod : longProduct ((d+1)::t) = -X * (1+X)^d * longProduct t := by
        simp [longProduct,tile]
      have ne : (o,o+(d+2)) ∉ locs (o+(d+2)) t := by
        intro e; have := (locs_bound e).1; dsimp at this; omega
      rw [l,u,prod,locs,card_insert_of_notMem ne,pow_succ]
      have g : Forced o ((d+1)::t) =
          fun w => Peak w 0 (d+2) ∧ Forced (o+(d+2)) t (w.drop (d+2)) :=
        funext fun w => propext (forced_long _ _ _ _)
      rw [g,peak_total, mul_assoc (-X * (1+X)^d), ← ih (o+(d+2)) h]
      ring

theorem forced_empty_inside {t : List ℕ} (ht : t ∈ boundaryTilings cs)
    {p : Partition (n cs)} (hn : CyclicNC p) :
    Forced 0 t (encode p) ↔ innerFree (locs 0 t) (marked cs p) := by
  have sub := (mem_filter.mp ht).2
  unfold Forced innerFree
  simp only [Nat.sub_zero]
  exact forall_congr' fun d => forall_congr' fun hd => peak_iff hn (sub hd)

/-- Contraction before dividing out the extra join at the cut. At zero
units the residual walk is empty and has weight one. -/
theorem outer_contraction {t : List ℕ} (hm : 0 < n cs) (ht : t ∈ boundaryTilings cs) :
    X * groupIE cs (locs 0 t) = longProduct t * walk (units t) 0 := by
  have st := (mem_tilings _ _).mp (mem_filter.mp ht).1
  have h := forced_total t 0 0
  rw [st,total_encode hm] at h
  have eq : ((ordinary (n cs)).filter fun p => Forced 0 t (encode p)) =
      ((ordinary (n cs)).filter fun p => innerFree (locs 0 t) (marked cs p)) := by
    ext p
    simp only [ordinary,mem_filter,mem_univ,true_and]
    exact and_congr_right fun hn => forced_empty_inside ht hn
  rw [group_cancel ⟨(mem_filter.mp ht).2,locs_sep _ _⟩, mul_left_comm,← eq]
  exact h

theorem walk_moment (j : ℕ) : ι (walk j 0) = Z * moment j := by
  cases j with
  | zero => simp [walk,delta,moment,Z_ne]
  | succ j => rw [walk_narayana,map_mul]; rfl

/-- Lemma 3.1, for the actual sum of inclusion-exclusion terms with
the prescribed maximal intervals. -/
theorem lemma_outer {t : List ℕ} (hm : 0 < n cs) (ht : t ∈ boundaryTilings cs) :
    ι (groupIE cs (locs 0 t)) = ι (longProduct t) *
      (if units t = 0 then Z⁻¹ else ι (N (units t))) := by
  apply mul_left_cancel₀ Z_ne
  have h := congrArg ι (outer_contraction hm ht)
  rw [map_mul,map_mul,walk_moment,mul_left_comm (ι (longProduct t))] at h
  exact h

theorem outer_positive {t : List ℕ} (hm : 0 < n cs) (ht : t ∈ boundaryTilings cs)
    (hj : 0 < units t) : groupIE cs (locs 0 t) = longProduct t * N (units t) := by
  apply IsFractionRing.injective P K
  change ι _ = ι _
  rw [lemma_outer hm ht, map_mul]
  simp [hj.ne']

theorem outer_cycle {t : List ℕ} (hm : 0 < n cs) (ht : t ∈ boundaryTilings cs)
    (hj : units t = 0) : X * groupIE cs (locs 0 t) = longProduct t := by
  rw [outer_contraction hm ht,hj]
  simp [walk,delta]

theorem ie_by_tiling (G : Polygon cs) :
    R G = ∑ t ∈ boundaryTilings cs, groupIE cs (locs 0 t) := by
  rw [inclusion_exclusion]
  simp only [groupIE, sum_filter]
  rw [sum_comm (s := boundaryTilings cs)]
  refine sum_congr rfl ?_
  intro S _
  by_cases h : Compatible cs S
  · obtain ⟨t,⟨ht,e⟩,hu⟩ := unique_tiling h
    rw [sum_eq_single_of_mem t ht]
    · simp [e]
    · intro u huu ne
      have g : outer S ≠ locs 0 u := fun he => ne (hu u ⟨huu,he.symm⟩)
      simp [g]
  · have e : F cs S = 0 := not_ne_iff.mp h
    simp [e]

theorem signed_tiling_formula (G : Polygon cs) :
    ι (R G) = L_z ((∑ t ∈ boundaryTilings cs, (t.map weight).prod : B).map ι) := by
  rw [ie_by_tiling, map_sum, Polynomial.map_sum, map_sum]
  refine sum_congr rfl ?_
  intro t ht
  rw [lemma_outer G.size_pos ht,outer_weight]

/-! ## Reassembling the product along the corners -/

theorem n_cons (c : ℕ) (cs : List ℕ) : n (c::cs) = c+1 + n cs := by
  simp [n]; omega

theorem span_append (t u : List ℕ) :
    spanTiles (t ++ u) = spanTiles t + spanTiles u := by simp [spanTiles]

theorem locs_append (o : ℕ) (t u : List ℕ) :
    locs o (t ++ u) = locs o t ∪ locs (o + spanTiles t) u := by
  induction t generalizing o with
  | nil => simp [locs,spanTiles]
  | cons d t ih =>
    have h : spanTiles (d::t) = d+1+spanTiles t := rfl
    rw [h, ← Nat.add_assoc]
    cases d <;> simp [locs,ih,insert_union]

def translate (l : ℕ) (e : Arc) : Arc := (l+e.1,l+e.2)

theorem locs_translate (o l : ℕ) (t : List ℕ) :
    locs (l+o) t = (locs o t).image (translate l) := by
  induction t generalizing o with
  | nil => simp [locs]
  | cons d t ih =>
    cases d <;> simp [locs,translate,Nat.add_assoc,ih]

theorem cut_at (t : List ℕ) (o l : ℕ) (hl : l ≤ spanTiles t)
    (hc : ∀ e ∈ locs o t, e.2 ≤ o+l ∨ o+l ≤ e.1) :
    ∃ u v, t = u ++ v ∧ spanTiles u = l := by
  induction t generalizing o l with
  | nil =>
    simp [spanTiles] at hl
    exact ⟨[],[],rfl,hl.symm⟩
  | cons d t ih =>
    by_cases h : l = 0
    · exact ⟨[], d::t,rfl,h.symm⟩
    change l ≤ d+1+spanTiles t at hl
    have hd : d+1 ≤ l := by
      cases d with
      | zero => omega
      | succ d =>
        have g := hc (o,o+(d+2)) (by simp [locs])
        dsimp at g; omega
    obtain ⟨u,v,eq,hu⟩ := ih (o+(d+1)) (l-(d+1)) (by omega) (by
      intro e he
      rw [show o+(d+1)+(l-(d+1)) = o+l by omega]
      apply hc
      cases d with
      | zero => exact he
      | succ d => exact mem_insert_of_mem he)
    exact ⟨d::u,v,by simp [eq],show d+1+spanTiles u=l by omega⟩

theorem split_unique {u v s t : List ℕ} (h : u ++ v = s ++ t) (l : spanTiles u = spanTiles s) :
    u = s ∧ v = t := by
  induction u generalizing s with
  | nil =>
    cases s with
    | nil => exact ⟨rfl,h⟩
    | cons d s => simp [spanTiles] at l; omega
  | cons a u ih =>
    cases s with
    | nil => simp [spanTiles] at l
    | cons b s =>
      obtain ⟨rfl,h'⟩ := List.cons.inj h
      change a+1 + spanTiles u = a+1 + spanTiles s at l
      exact ⟨congrArg _ (ih h' (Nat.add_left_cancel l)).1,(ih h' (Nat.add_left_cancel l)).2⟩

theorem append_side {c : ℕ} {u v : List ℕ} (hu : spanTiles u = c+1) :
    u ++ v ∈ boundaryTilings (c::cs) ↔ v ∈ boundaryTilings cs := by
  simp only [boundaryTilings,mem_filter,mem_tilings,span_append,hu,n_cons,
    Nat.add_right_inj,locs_append,zero_add]
  have shift : locs (c+1) v = (locs 0 v).image (translate (c+1)) := by
    simpa using locs_translate 0 (c+1) v
  rw [shift]
  refine and_congr_right fun hv => ?_
  constructor
  · intro sub e he
    have h := mem_arcs.mp (sub (mem_union_right _ (mem_image_of_mem _ he)))
    simp only [translate,sameSide, n_cons] at h
    obtain ⟨a,b,g⟩ := h
    refine mem_arcs.mpr ⟨by omega,by omega,?_⟩
    rcases g with h|⟨_,h⟩
    · omega
    · simpa using h
  · intro sub
    apply union_subset
    · intro e he
      obtain ⟨_,a,b⟩ := locs_bound he
      rw [hu] at b
      rw [mem_arcs, n_cons,sameSide]
      exact ⟨a,by omega,.inl (by omega)⟩
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      obtain ⟨a,b,g⟩ := mem_arcs.mp (sub hf)
      simp only [mem_arcs,translate,n_cons,sameSide]
      exact ⟨by omega,by omega,.inr ⟨by omega,by simpa⟩⟩

theorem split_side {c : ℕ} {t : List ℕ} (ht : t ∈ boundaryTilings (c::cs)) :
    ∃ u ∈ tilings (c+1), ∃ v ∈ boundaryTilings cs, u ++ v = t := by
  obtain ⟨h,g⟩ := mem_filter.mp ht
  rw [mem_tilings,n_cons] at h
  obtain ⟨u,v,rfl,hu⟩ := cut_at t 0 (c+1) (by omega) (by
    intro e he
    have z := (mem_arcs.mp (g he)).2.2
    rw [sameSide] at z
    omega)
  exact ⟨u,(mem_tilings _ _).mpr hu,v,(append_side hu).mp ht,rfl⟩

theorem boundary_product (cs : List ℕ) :
    ∑ t ∈ boundaryTilings cs, (t.map weight).prod = boundary cs := by
  induction cs with
  | nil => simp [boundaryTilings,n,tilings,sum_filter,locs,boundary]
  | cons c cs ih =>
    change _ = Q (c+1) * boundary cs
    rw [← tilegf, ← ih,sideSum,sum_mul]
    simp only [mul_sum]
    rw [← sum_product']
    symm
    refine sum_bij (fun a _ => a.1 ++ a.2) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨u,v⟩ := mem_product.mp ha
      exact (append_side ((mem_tilings _ _).mp u)).mpr v
    · intro a ha b hb e
      have x := (mem_tilings _ _).mp (mem_product.mp ha).1
      have y := (mem_tilings _ _).mp (mem_product.mp hb).1
      exact Prod.ext_iff.mpr (split_unique e (x.trans y.symm))
    · intro t ht
      obtain ⟨u,hu,v,hv,e⟩ := split_side ht
      exact ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,e⟩
    · intro a _
      simp

/-- A second derivation of the full rank formula, directly by grouping
the signs of selected successor intervals. -/
theorem full_by_tilings (G : Polygon cs) : ι (R G) = L_z ((boundary cs).map ι) := by
  rw [signed_tiling_formula, boundary_product]

/-! ## The directed cyclic convention -/

def openGap (a b i : ℕ) : Prop :=
  if a < b then a < i ∧ i < b else a < i ∨ i < b

def CyclicSuccessor (p : Partition m) (a b : ℕ) :=
  a < m ∧ b < m ∧ a ≠ b ∧ p.label a = p.label b ∧
  ∀ i, i < m → openGap a b i → p.label a ≠ p.label i

theorem singleton_no_successor (p : Partition m) {a : ℕ}
    (h : ∀ i, i < m → p.label a = p.label i → i = a) (b : ℕ) :
    ¬CyclicSuccessor p a b := by
  rintro ⟨_,hb,ne,e,_⟩
  exact ne (h b hb e).symm

theorem two_point_successors (p : Partition m) {a b : ℕ} (ha : a < m) (hb : b < m)
    (hne : a ≠ b) (he : p.label a = p.label b)
    (h : ∀ i, i < m → p.label a = p.label i → i = a ∨ i = b) :
    CyclicSuccessor p a b ∧ CyclicSuccessor p b a := by
  refine ⟨⟨ha,hb,hne,he,?_⟩,⟨hb,ha,hne.symm,he.symm,?_⟩⟩
  · intro i hi g e
    have := h i hi e
    unfold openGap at g; split at g <;> omega
  · intro i hi g e
    have := h i hi (he.trans e)
    unfold openGap at g; split at g <;> omega

theorem closing_successor (p : Partition m) {a : ℕ} (ha : 0 < a) :
    Successor p a m ↔ CyclicSuccessor p a 0 := by
  simp only [CyclicSuccessor,Successor,openGap,not_lt_zero,ite_false,or_false,label_close]
  constructor
  · rintro ⟨h,_,e,g⟩
    exact ⟨h,by omega,ha.ne',e,fun i hi hai => g i hai hi⟩
  · rintro ⟨h,_,_,e,g⟩
    exact ⟨h,le_rfl,e,fun i hai hi => g i hi hai⟩

theorem forward_successor (p : Partition m) {a b : ℕ} (h : a < b) (hb : b < m) :
    Successor p a b ↔ CyclicSuccessor p a b := by
  simp only [CyclicSuccessor,Successor,openGap,h,ite_true]
  constructor
  · rintro ⟨_,_,e,g⟩
    exact ⟨by omega,hb,h.ne,e,fun i _ a => g i a.1 a.2⟩
  · rintro ⟨_,_,_,e,g⟩
    exact ⟨trivial,hb.le,e,fun i hi hi' => g i (by omega) ⟨hi,hi'⟩⟩

theorem no_full_side (G : Polygon cs) : ¬sameSide cs 0 (n cs) := by
  have h := G.corners
  cases cs with
  | nil => simp at h
  | cons c cs =>
    simp only [List.length_cons] at h
    rw [n_cons,sameSide]
    unfold n
    omega

/-- A directed interval with positive length can end at the cut, but
cannot contain it in its interior since the cut is a corner. -/
theorem cyclic_forbidden (G : Polygon cs) (p : Partition (n cs)) {a b : ℕ} :
    Forbidden cs p a b ↔ sameSide cs a b ∧ a+1 < b ∧ b ≤ n cs ∧
      CyclicSuccessor p a (if b = n cs then 0 else b) := by
  by_cases h : b = n cs
  · subst b
    by_cases e : a = 0
    · simp [e,Forbidden,no_full_side G]
    · simp [Forbidden,closing_successor p (show 0 < a by omega)]
  · by_cases lt : b < n cs
    · by_cases ab : a+1 < b
      · simp [Forbidden,ab,h,lt.le,forward_successor p (show a < b by omega) lt]
      · simp [Forbidden,ab]
    · simp [Forbidden,Successor,show ¬b ≤ n cs by omega]


/-! ## Geometric interpretation of the parameters -/

def cuts : List ℕ → Finset ℕ
  | [] => ∅
  | c :: cs => insert 0 ((cuts cs).image (fun i => c+1+i))

theorem cuts_card (cs : List ℕ) : (cuts cs).card = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [cuts,card_insert_of_notMem,card_image_of_injective,ih,List.length_cons]
    · exact fun i j e => Nat.add_left_cancel e
    · simp

theorem cut_lt {i : ℕ} (h : i ∈ cuts cs) : i < n cs := by
  induction cs generalizing i with
  | nil => simp [cuts] at h
  | cons c cs ih =>
    rw [n_cons]
    rw [cuts,mem_insert] at h
    rcases h with rfl|h
    · omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := ih hj
    omega

theorem cut_not_inside {a i b : ℕ} (h : i ∈ cuts cs) (hs : sameSide cs a b)
    (ha : a < i) (hb : i < b) : False := by
  induction cs generalizing a i b with
  | nil => exact hs
  | cons c cs ih =>
    rw [cuts,mem_insert] at h
    rcases h with rfl|h
    · omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [sameSide] at hs
    rcases hs with z|⟨z,g⟩
    · omega
    exact ih hj g (by omega) (by omega)

theorem between_cuts {i : ℕ} (h : i < n cs) :
    ∃ a b, a ∈ cuts cs ∧ (b ∈ cuts cs ∨ b = n cs) ∧
      a ≤ i ∧ i < b ∧ b ≤ n cs ∧ sameSide cs a b := by
  induction cs generalizing i with
  | nil => simp [n] at h
  | cons c cs ih =>
    rw [n_cons] at h ⊢
    by_cases hi : i < c+1
    · refine ⟨0,c+1,by simp [cuts],?_,by omega,hi,by omega,by simp [sameSide]⟩
      cases cs with
      | nil => simp [n]
      | cons d ds =>
        left
        rw [cuts]
        exact mem_insert_of_mem (mem_image.mpr ⟨0,by simp [cuts],rfl⟩)
    obtain ⟨a,b,ha,hb,u,v,z,s⟩ := ih (show i-(c+1) < n cs by omega)
    refine ⟨c+1+a,c+1+b,?_,?_,by omega,by omega,by omega,?_⟩
    · rw [cuts]; exact mem_insert_of_mem (mem_image_of_mem _ ha)
    · rcases hb with e|rfl
      · rw [cuts]; exact .inl (mem_insert_of_mem (mem_image_of_mem _ e))
      · exact .inr rfl
    · rw [sameSide]
      exact .inr ⟨by omega,by simpa⟩

def points (G : Polygon cs) := (range (n cs)).image G.pt
def vertices (G : Polygon cs) := (cuts cs).image G.pt

theorem points_card (G : Polygon cs) : (points G).card = cs.length + cs.sum := by
  unfold points
  rw [card_image_of_injOn,card_range]
  · rfl
  · exact fun _ hi _ hj => G.inj (mem_range.mp hi) (mem_range.mp hj)

theorem vertices_card (G : Polygon cs) : (vertices G).card = cs.length := by
  unfold vertices
  rw [card_image_of_injOn,cuts_card]
  exact fun _ hi _ hj => G.inj (cut_lt hi) (cut_lt hj)

theorem vertices_subset (G : Polygon cs) : vertices G ⊆ points G :=
  image_mono G.pt (fun _ hi => mem_range.mpr (cut_lt hi))

theorem contains_boundary (G : Polygon cs) :
    (points G : Set Point) ⊆ frontier (convexHull ℝ (points G : Set Point)) := by
  have e : (points G : Set Point) = G.pt '' Set.Iio (n cs) := by
    ext x
    simp [points,Set.mem_image]
  rw [e]
  rintro _ ⟨i,hi,rfl⟩
  exact G.boundary i hi

theorem hull_vertices (G : Polygon cs) :
    convexHull ℝ (points G : Set Point) = convexHull ℝ (vertices G : Set Point) := by
  apply Set.Subset.antisymm _ (convexHull_mono (Finset.coe_subset.mpr (vertices_subset G)))
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨a,b,ha,hb,u,v,z,s⟩ := between_cuts (cs := cs) (mem_range.mp hi)
  have pa : G.pt a ∈ (vertices G : Set Point) := mem_image_of_mem _ ha
  rcases u.eq_or_lt with rfl|l
  · exact subset_convexHull ℝ _ pa
  have pb : G.pt b ∈ (vertices G : Set Point) := by
    rcases hb with e|rfl
    · exact mem_image_of_mem _ e
    rw [G.close]
    apply mem_image_of_mem
    have h := G.corners
    cases cs <;> simp_all [cuts]
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ pa)
    (subset_convexHull ℝ _ pb) (G.straight _ _ _ l v z s)

theorem blockHull_closed (G : Polygon cs) (p : Partition (n cs)) (u : ℕ) :
    IsClosed (blockHull G p u) := by
  have h : (fibre G p u).Finite := (points G).finite_toSet.subset (by
    rintro x ⟨i,hi,_,rfl⟩
    exact mem_image_of_mem _ (mem_range.mpr hi))
  exact h.isClosed_convexHull ℝ

theorem side_count (G : Polygon cs) (left right : List ℕ) (c : ℕ)
    (e : cs = left ++ c::right) :
    ((Ioo (n left) (n left + (c+1))).image G.pt).card = c ∧
    ∀ i ∈ Ioo (n left) (n left + (c+1)),
      G.pt i ∈ segment ℝ (G.pt (n left)) (G.pt (n left + (c+1))) := by
  subst cs
  have h : n left + (c+1) ≤ n (left ++ c::right) := by simp [n]; omega
  have s : sameSide (left ++ c::right) (n left) (n left+(c+1)) := by
    clear G h
    induction left with
    | nil => simp [n,sameSide]
    | cons d l ih =>
      rw [List.cons_append,n_cons,sameSide]
      exact .inr ⟨by omega,by rw [Nat.add_sub_cancel_left, Nat.add_assoc (d+1),
        Nat.add_sub_cancel_left]; exact ih⟩
  constructor
  · rw [card_image_of_injOn,Nat.card_Ioo]
    · omega
    · exact fun _ hi _ hj => G.inj ((mem_Ioo.mp hi).2.trans_le h) ((mem_Ioo.mp hj).2.trans_le h)
  · intro i hi
    exact G.straight _ _ _ (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2 h s


/-- Split off index i, keeping canonical least representatives. -/
def isolate (m i : ℕ) : Partition m where
  label j := if j < m then (if i = 0 then min j 1 else if j = i then i else 0) else 0
  le j := by split_ifs <;> omega
  idem j := by split_ifs <;> omega
  outside j h := by simp [h.not_gt]

theorem isolate_eq {i j k : ℕ} (hi : i < m) (hj : j ≤ m) (hk : k ≤ m) :
    (isolate m i).label j = (isolate m i).label k ↔
      ((j = i ∨ j = m ∧ i = 0) ↔ (k = i ∨ k = m ∧ i = 0)) := by
  simp only [isolate]
  split_ifs <;> omega

theorem isolate_mem (G : Polygon cs) {i : ℕ} (hi : i ∈ cuts cs) :
    isolate (n cs) i ∈ NC G := by
  have h := cut_lt hi
  rw [carrier,clean_iff_interval]
  constructor
  · intro a b c d ab bc cd hd
    rw [isolate_eq h (by omega) (by omega),isolate_eq h (by omega) hd,
        isolate_eq h (by omega) (by omega)]
    omega
  · intro a j b aj jb hb hs
    rw [isolate_eq h (by omega) hb,isolate_eq h (by omega) (by omega)]
    have h₁ : j ≠ i := by
      rintro rfl
      exact cut_not_inside hi hs aj jb
    have h₂ : a ≠ 0 ∨ b ≠ n cs := by
      by_contra! g
      exact no_full_side G (by rwa [g.1,g.2] at hs)
    omega

theorem vertex_essential (G : Polygon cs) {i : ℕ} (hi : i ∈ cuts cs) :
    G.pt i ∉ convexHull ℝ ((points G : Set Point) \ {G.pt i}) := by
  let p := isolate (n cs) i
  let r := if i = 0 then 1 else 0
  have hn : 3 ≤ n cs := by have := G.corners; unfold n; omega
  have ri : r ≠ i := by unfold r; split <;> omega
  have rm : r < n cs := by unfold r; split <;> omega
  have im := cut_lt hi
  have ne : p.label i ≠ p.label r := by
    rw [ne_eq,show p = isolate (n cs) i from rfl, isolate_eq im im.le rm.le]
    omega
  have hg : GeometricNC G p := (mem_filter.mp (isolate_mem G hi)).2
  have sub : ((points G : Set Point) \ {G.pt i}) ⊆ fibre G p (p.label r) := by
    rintro x ⟨hx,hne⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have ji : j ≠ i := fun e => hne (congrArg G.pt e)
    have jm := mem_range.mp hj
    refine ⟨j,jm,(isolate_eq im jm.le rm.le).mpr ?_,rfl⟩
    omega
  exact fun hx => Set.disjoint_left.mp (hg _ _ ne)
    (subset_convexHull ℝ _ (at_vertex G p im.le)) (convexHull_mono sub hx)

/-- The corners specified by the side counts are exactly the indispensable
points of the finite generating set of the polygon. -/
theorem vertices_exact (G : Polygon cs) (x : Point) :
    x ∈ vertices G ↔ x ∈ points G ∧ x ∉ convexHull ℝ ((points G : Set Point) \ {x}) := by
  constructor
  · intro h
    refine ⟨vertices_subset G h,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact vertex_essential G hi
  · rintro ⟨h,he⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,ha,hb,u,v,z,s⟩ := between_cuts (cs := cs) (mem_range.mp hi)
    by_contra h
    have l : a < i := lt_of_le_of_ne u (fun e => h (e ▸ mem_image_of_mem G.pt ha))
    have pa : G.pt a ∈ vertices G := mem_image_of_mem _ ha
    have pb : G.pt b ∈ vertices G := by
      rcases hb with t|rfl
      · exact mem_image_of_mem _ t
      rw [G.close]
      have := G.corners
      apply mem_image_of_mem
      cases cs <;> simp_all [cuts]
    have sub : (vertices G : Set Point) ⊆ (points G : Set Point) \ {G.pt i} := by
      intro y hy
      exact ⟨vertices_subset G hy, fun e => h ((show y = G.pt i from e) ▸ hy)⟩
    apply he
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (sub pa)) (subset_convexHull ℝ _ (sub pb))
      (G.straight _ _ _ l v z s)

/-! ## Generating series and summary -/

def gfDen : PowerSeries B :=
  1 - PowerSeries.C (X+1+C X) * PowerSeries.X +
    PowerSeries.C (X*(1+C X)+C X) * PowerSeries.X^2

def gfNum : PowerSeries B := 1 - PowerSeries.C (1+C X) * PowerSeries.X

theorem boundarygf : PowerSeries.mk Q = gfNum * PowerSeries.invOfUnit gfDen 1 := by
  have hden : PowerSeries.constantCoeff gfDen = ↑(1 : Bˣ) := by simp [gfDen]
  have he : gfDen * PowerSeries.mk Q = gfNum := by
    rw [gfDen, gfNum, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
    apply PowerSeries.ext
    intro i
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow_mul']
    cases i with
    | zero => simp
    | succ i =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      cases i with
      | zero => simp; ring
      | succ i =>
        rw [ite_eq_left (by omega), show i.succ.succ - 2 = i by omega,
          PowerSeries.coeff_mk, Q]
        simp only [Nat.succ_ne_zero, ite_false, Nat.succ.injEq]
        ring
  rw [← he, mul_comm gfDen, mul_assoc, PowerSeries.mul_invOfUnit _ _ hden, mul_one]

theorem triangle_expansion (G : Polygon [1,1,1]) :
    R G = N 6 - 3*X*N 4 + 3*X^2*N 2 - X^2 := by
  apply mul_left_cancel₀ (show (X:P) ≠ 0 from X_ne_zero)
  rw [triangle]
  have h₆ : X * N 6 = walk 6 0 := (walk_narayana 5).symm
  have h₄ : X * N 4 = walk 4 0 := (walk_narayana 3).symm
  have h₂ : X * N 2 = walk 2 0 := (walk_narayana 1).symm
  norm_num [walk,M,delta] at h₆ h₄ h₂
  rw [h₆,h₄,h₂]
  ring

@[simp] theorem qInt_zero {A : Type*} [CommRing A] (z : A) : qInt 0 z = 0 := by
  simp [qInt]

theorem qInt_succ {A : Type*} [CommRing A] (c : ℕ) (z : A) :
    qInt (c+1) z = qInt c z + z^c := sum_range_succ _ _

/-- The geometric and algebraic interfaces meet in the fraction field of
ℚ[z]. The product is formed in ℚ[z][x] before applying the coefficient
embedding, so the side polynomials can also be used integrally. -/
structure GeometryResults (G : Polygon cs) : Prop where
  count : (points G).card = cs.length + cs.sum
  corners : (vertices G).card = cs.length
  hull : convexHull ℝ (points G : Set Point) = convexHull ℝ (vertices G : Set Point)
  extreme : ∀ x, x ∈ vertices G ↔ x ∈ points G ∧
    x ∉ convexHull ℝ ((points G : Set Point) \ {x})
  closed : ∀ p u, IsClosed (blockHull G p u)
  geometric : ∀ p, p ∈ NC G ↔ CyclicNC p ∧ Clean cs p
  narayana : ∀ j, 0 < j → ∑ p ∈ ordinary j, (X:P)^p.rank = N j
  symmetry : ∀ j, Z^(j-1) * aeval Z⁻¹ (N j) = aeval Z (N j)
  inclusion : R G = ∑ S ∈ (arcs cs).powerset, (-1:P)^S.card * F cs S
  assignment : ∀ S, Compatible cs S →
    ∃! t, t ∈ boundaryTilings cs ∧ locs 0 t = outer S
  contribution : ∀ t ∈ boundaryTilings cs, ι (groupIE cs (locs 0 t)) =
    ι (longProduct t) * (if units t = 0 then Z⁻¹ else ι (N (units t)))
  series : PowerSeries.mk Q = gfNum * PowerSeries.invOfUnit gfDen 1
  moments_on_powers : ∀ j, L_z (X^j) = if j = 0 then Z⁻¹ else ι (N j)
  product : (∑ t ∈ boundaryTilings cs, (t.map weight).prod) = boundary cs
  polynomial : ι (R G) = L_z ((boundary cs).map ι)
  invariant : ∀ {c' : List ℕ} (G' : Polygon c'), cs.Perm c' → R G = R G'
  example_triangle : ∀ H : Polygon [1,1,1],
    R H = 1+12*X+34*X^2+35*X^3+12*X^4+X^5

theorem hr_a1_main (G : Polygon cs) : GeometryResults G where
  count := points_card G
  corners := vertices_card G
  hull := hull_vertices G
  extreme := vertices_exact G
  closed := blockHull_closed G
  geometric := carrier G
  narayana := ordinary_narayana
  symmetry := fun j => narsym j Z Z_ne
  inclusion := inclusion_exclusion G
  assignment := fun _ h => unique_tiling h
  contribution := fun _ ht => lemma_outer G.size_pos ht
  series := boundarygf
  moments_on_powers := functional
  product := boundary_product cs
  polynomial := full_by_tilings G
  invariant := fun G' h => multiset_invariance G G' h
  example_triangle := triangle

end Proofs.HullRankReciprocity.HR_A1
