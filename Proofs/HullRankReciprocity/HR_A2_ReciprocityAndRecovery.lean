import Mathlib

/-!
# Hull rank reciprocity and recovery

The inner indeterminate is z, the outer one x. We keep the regular part of
the moment functional over the polynomial ring, and compare the result
with the full functional over its fraction field.
-/
noncomputable section

namespace Proofs.HullRankReciprocity.HR_A2

open Polynomial Finset
open scoped BigOperators

abbrev P := Polynomial ℚ
abbrev B := Polynomial P
abbrev K := FractionRing P

def qInt {A : Type*} [CommRing A] (c : ℕ) (z : A) : A :=
  ∑ i ∈ range c, z ^ i

@[simp] theorem qInt_zero {A : Type*} [CommRing A] (z : A) : qInt 0 z = 0 := by
  simp [qInt]

theorem qInt_succ {A : Type*} [CommRing A] (c : ℕ) (z : A) :
    qInt (c+1) z = qInt c z + z^c := sum_range_succ _ _

def nar (j r : ℕ) : ℚ := 1 / (j : ℚ) * j.choose r * j.choose (r+1)

def N (j : ℕ) : P := ∑ r ∈ range j, C (nar j r) * X^r

/-- The coefficient recurrence of the rational generating function (boundarygf). -/
def Q : ℕ → B
  | 0 => 1
  | 1 => X
  | l+2 => (X + 1 + C X) * Q (l+1) - (X * (1 + C X) + C X) * Q l

@[simp] theorem Q_zero : Q 0 = 1 := rfl
@[simp] theorem Q_one : Q 1 = X := rfl
theorem Q_two : Q 2 = X^2 - C X := by rw [Q, Q_one, Q_zero]; ring
theorem Q_three : Q 3 = X^3 - 2*X*C X - C X*(1+C X) := by
  rw [Q, Q_two, Q_one]; ring

def gfDen : PowerSeries B :=
  1 - PowerSeries.C (X+1+C X) * PowerSeries.X +
    PowerSeries.C (X*(1+C X)+C X) * PowerSeries.X^2

def gfNum : PowerSeries B := 1 - PowerSeries.C (1+C X) * PowerSeries.X

/-- Equation (boundarygf) in the formal power series ring over ℚ[z][x].
The denominator has constant coefficient 1, so division is by a unit. -/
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

def moments {A : Type*} [CommRing A] (f : ℕ → A) : Polynomial A →ₗ[A] A :=
  lsum fun j => LinearMap.mulRight A (f j)

theorem moments_term {A : Type*} [CommRing A] (f : ℕ → A) (a : A) (j : ℕ) :
    moments f (C a * X^j) = a * f j := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial j a).sum (fun i b => b * f i) = _
  exact sum_monomial_index a _ (zero_mul _)

def ι : P →+* K := algebraMap P K
def L_z : Polynomial K →ₗ[K] K :=
  moments (fun j => if j = 0 then (ι X)⁻¹ else ι (N j))

theorem functional (j : ℕ) :
    L_z (X^j) = if j = 0 then (ι X)⁻¹ else ι (N j) := by
  simpa [L_z] using moments_term (fun i => if i = 0 then (ι X)⁻¹ else ι (N i)) 1 j

def regular : B →ₗ[P] P := moments N
def n (c : List ℕ) := c.length + c.sum
def S (c : List ℕ) : P := (c.map fun a => qInt a (X : P)).prod
def boundary (c : List ℕ) : B := (c.map fun a => Q (a+1)).prod
def cycle (c : List ℕ) : P := (-1)^c.length * X^(c.length-1) * S c
def R_alg (c : List ℕ) : P := regular (boundary c) + cycle c
def fullValue (c : List ℕ) : K := L_z ((boundary c).map ι)
def R_star (c : List ℕ) := reflect (n c - 1) (R_alg c)
def tile (d : ℕ) : P := -X * (1+X)^(d-2)

@[simp] theorem N_zero : N 0 = 0 := by simp [N]

theorem constant (c : ℕ) : (Q (c+1)).eval 0 = -X * qInt c X := by
  induction c using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Q_two, qInt_succ]
  | more c h₀ h₁ =>
    rw [Q, eval_sub, eval_mul, eval_mul, h₁, h₀]
    simp only [eval_add, eval_mul, eval_X, eval_one, eval_C, qInt_succ, pow_succ]
    ring

theorem boundary_constant (c : List ℕ) :
    (boundary c).eval 0 = (-X)^c.length * S c := by
  induction c with
  | nil => simp [boundary, S]
  | cons a c ih =>
    change eval 0 (Q (a+1) * boundary c) = (-X)^(c.length+1) * (qInt a X * S c)
    rw [eval_mul, constant, ih, pow_succ]
    ring

theorem cycle_cancel {c : List ℕ} (hc : 1 ≤ c.length) :
    (boundary c).eval 0 = X * cycle c := by
  rw [boundary_constant, neg_eq_neg_one_mul (X : P), mul_pow, cycle]
  have hx : (X : P)^c.length = X * X^(c.length-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hc]
  rw [hx]
  ring

theorem functional_split (p : B) :
    L_z (p.map ι) = ι (regular p) + (ι X)⁻¹ * ι (p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, hp, hq, map_add, map_add, eval_add, map_add]
    ring
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, map_C, Polynomial.map_pow,
      map_X, L_z, moments_term, regular, moments_term]
    cases j with
    | zero =>
      simp only [ite_true, N_zero, mul_zero, map_zero, zero_add, pow_zero, mul_one, eval_C]
      exact mul_comm _ _
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, map_mul, eval_mul, eval_C, eval_pow, eval_X,
        zero_pow (Nat.succ_ne_zero _), mul_zero, map_zero, add_zero]

/-- The apparent pole in (functional) cancels in the full product. -/
theorem full {c : List ℕ} (hc : 1 ≤ c.length) :
    L_z ((boundary c).map ι) = ι (R_alg c) := by
  have hx : ι X ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective P K)).2 X_ne_zero
  rw [functional_split, cycle_cancel hc, map_mul, inv_mul_cancel_left₀ hx, R_alg, map_add]

/-- Symmetry includes a degree bound, since reflect fixes indices above the bound. -/
def Pal (d : ℕ) (p : P) : Prop := p.natDegree ≤ d ∧ reflect d p = p

theorem Pal.add {d : ℕ} {p q : P} (hp : Pal d p) (hq : Pal d q) : Pal d (p+q) :=
  ⟨natDegree_add_le_of_degree_le hp.1 hq.1, by rw [reflect_add, hp.2, hq.2]⟩

theorem Pal.sub {d : ℕ} {p q : P} (hp : Pal d p) (hq : Pal d q) : Pal d (p-q) :=
  ⟨(natDegree_sub_le_of_le hp.1 hq.1).trans (max_le le_rfl le_rfl), by rw [reflect_sub, hp.2, hq.2]⟩

theorem Pal.mul {d e : ℕ} {p q : P} (hp : Pal d p) (hq : Pal e q) : Pal (d+e) (p*q) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1),
    by rw [reflect_mul _ _ hp.1 hq.1, hp.2, hq.2]⟩

theorem pal_zero (d : ℕ) : Pal d 0 := by simp [Pal]
theorem pal_one : Pal 0 1 := by simp [Pal, reflect_one]
theorem pal_X : Pal 2 X := by
  refine ⟨by simp, ?_⟩
  simpa [revAt_le (show 1 ≤ 2 by decide)] using reflect_monomial (R := ℚ) 2 1

theorem pal_one_add : Pal 1 (1+X) := by
  exact ⟨natDegree_add_le_of_degree_le (by simp) (by simp), by
    rw [reflect_add, reflect_one, reflect_one_X, pow_one, add_comm]⟩

theorem pal_power (d : ℕ) : Pal d ((1+X)^d) := by
  induction d with
  | zero => simpa using pal_one
  | succ d ih => rw [pow_succ]; exact ih.mul pal_one_add

theorem tilesym {d : ℕ} (hd : 2 ≤ d) : Pal d (tile d) := by
  have h := ( (pal_zero 2).sub pal_X).mul (pal_power (d-2))
  simpa [tile, Nat.add_sub_of_le hd] using h

theorem coeff_N (j r : ℕ) : (N j).coeff r = if r < j then nar j r else 0 := by
  simp [N, finsetSum_coeff, coeff_C_mul, coeff_X_pow]

theorem narsym {j : ℕ} (hj : 1 ≤ j) : Pal (j-1) (N j) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_N, ite_eq_right (by omega)]
  · ext i
    rw [coeff_reflect]
    by_cases hi : i ≤ j-1
    · rw [revAt_le hi, coeff_N, coeff_N, ite_eq_left (by omega), ite_eq_left (by omega), nar, nar,
        Nat.choose_symm_of_eq_add (show j = (j-1-i) + (i+1) by omega),
        Nat.choose_symm_of_eq_add (show j = (j-1-i+1) + i by omega)]
      ring
    · rw [revAt_eq_self_of_lt (by omega)]

/-- Each term of x-degree j has z-center (d-j)/2. This property propagates
directly through the denominator recurrence, without enumerating tilings. -/
inductive Balanced : ℕ → B → Prop
  | term {d : ℕ} {p : P} (j : ℕ) (hp : Pal d p) : Balanced (d+j) (C p * X^j)
  | add {d : ℕ} {p q : B} : Balanced d p → Balanced d q → Balanced d (p+q)
  | sub {d : ℕ} {p q : B} : Balanced d p → Balanced d q → Balanced d (p-q)

theorem Balanced.mul {d e : ℕ} {p q : B} (hp : Balanced d p) (hq : Balanced e q) :
    Balanced (d+e) (p*q) := by
  induction hp with
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | sub _ _ ih ih' => rw [sub_mul]; exact ih.sub ih'
  | @term a u i hu =>
    induction hq with
    | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
    | sub _ _ ih ih' => rw [mul_sub]; exact ih.sub ih'
    | @term b v j hv =>
      rw [show a+i+(b+j) = a+b+(i+j) by omega,
        show C u * (X : B)^i * (C v * X^j) = C (u*v) * X^(i+j) by
          rw [map_mul, pow_add]; ring]
      exact .term _ (hu.mul hv)

theorem balanced_one : Balanced 0 1 := by simpa using Balanced.term 0 pal_one
theorem balanced_X : Balanced 1 X := by simpa using Balanced.term 1 pal_one

theorem balanced_Q (l : ℕ) : Balanced l (Q l) := by
  have h₁ : Balanced 1 (1+C X) := by simpa using Balanced.term 0 pal_one_add
  have h₂ : Balanced 2 (C X) := by simpa using Balanced.term 0 pal_X
  induction l using Nat.twoStepInduction with
  | zero => exact balanced_one
  | one => exact balanced_X
  | more l h₀ ih =>
    rw [Q, add_assoc X, mul_comm _ (Q (l+1)), mul_comm _ (Q l)]
    exact (ih.mul (balanced_X.add h₁)).sub (h₀.mul ((balanced_X.mul h₁).add h₂))

theorem balanced_boundary (c : List ℕ) : Balanced (n c) (boundary c) := by
  induction c with
  | nil => exact balanced_one
  | cons a c ih =>
    change Balanced (n (a::c)) (Q (a+1) * boundary c)
    rw [show n (a::c) = a+1+n c by simp [n]; omega]
    exact (balanced_Q _).mul ih

theorem Balanced.parts {d : ℕ} {p : B} (hp : Balanced d p) :
    Pal (d-1) (regular p) ∧ Pal d (p.eval 0) := by
  induction hp with
  | add _ _ ih ih' =>
    rw [map_add, eval_add]; exact ⟨ih.1.add ih'.1, ih.2.add ih'.2⟩
  | sub _ _ ih ih' =>
    rw [map_sub, eval_sub]; exact ⟨ih.1.sub ih'.1, ih.2.sub ih'.2⟩
  | @term a u j hu =>
    rw [regular, moments_term, eval_mul, eval_C, eval_pow, eval_X]
    cases j with
    | zero => simpa using And.intro (pal_zero (a-1)) hu
    | succ j =>
      rw [zero_pow (Nat.succ_ne_zero _), mul_zero, Nat.add_succ, Nat.succ_sub_one]
      exact ⟨hu.mul (narsym (Nat.succ_pos j)), pal_zero _⟩

theorem cycle_reflect {c : List ℕ} (hc : 1 ≤ c.length) :
    (cycle c).natDegree ≤ n c - 1 ∧ reflect (n c-1) (cycle c) = X * cycle c := by
  have h := (balanced_boundary c).parts.2
  rw [cycle_cancel hc] at h
  have hd : (cycle c).natDegree ≤ n c - 1 := by
    by_cases hz : cycle c = 0
    · simp [hz]
    have hh := h.1
    rw [natDegree_X_mul hz] at hh
    omega
  refine ⟨hd, ?_⟩
  have he := h.2
  have hn : 1 + (n c - 1) = n c := by unfold n; omega
  rw [← hn, reflect_mul _ _ (show (X : P).natDegree ≤ 1 by simp) hd, reflect_one_X,
    one_mul] at he
  exact he

theorem rank_bound {c : List ℕ} (hc : 1 ≤ c.length) : (R_alg c).natDegree ≤ n c-1 :=
  natDegree_add_le_of_degree_le (balanced_boundary c).parts.1.1 (cycle_reflect hc).1

theorem reciprocity {c : List ℕ} (hc : 3 ≤ c.length) :
    R_star c - R_alg c = (-1)^(c.length+1) * X^(c.length-1) * (1-X) * S c := by
  rw [R_star, R_alg, reflect_add, (balanced_boundary c).parts.1.2,
    (cycle_reflect (by omega : 1 ≤ c.length)).2, cycle, pow_succ]
  ring

theorem qInt_at_zero {a : ℕ} (ha : 0 < a) : eval 0 (qInt a (X : P)) = 1 := by
  cases a with
  | zero => omega
  | succ a => simp [qInt, sum_range_succ', eval_finsetSum]

def Positive (c : List ℕ) : Prop := ∀ a ∈ c, 0 < a

@[simp] theorem positive_cons {a : ℕ} {c : List ℕ} :
    Positive (a::c) ↔ 0 < a ∧ Positive c := by simp [Positive]

theorem S_at_zero {c : List ℕ} (hp : Positive c) : eval 0 (S c) = 1 := by
  induction c with
  | nil => simp [S]
  | cons a c ih =>
    obtain ⟨ha,hc⟩ := positive_cons.mp hp
    change eval 0 (qInt a (X : P) * S c) = 1
    rw [eval_mul, qInt_at_zero ha, ih hc, one_mul]

theorem N_at_zero {j : ℕ} (hj : 0 < j) : eval 0 (N j) = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_N, ite_eq_left hj]
  simp [nar, hj.ne']

theorem regular_at_zero (p : B) :
    eval 0 (regular p) = eval 0 (p.eval 1) - eval 0 (p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    ring
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, regular, moments_term]
    cases j with
    | zero => simp
    | succ j => simp [N_at_zero (Nat.succ_pos j)]

theorem Q_at_one_zero (l : ℕ) : eval 0 ((Q l).eval 1) = 1 := by
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more l h₀ h₁ =>
    rw [Q]
    simp only [eval_sub, eval_mul, eval_add, eval_X, eval_C, eval_one, h₀, h₁]
    ring

theorem rank_zero {c : List ℕ} (hc : 3 ≤ c.length) : (R_alg c).coeff 0 = 1 := by
  have hb (l : List ℕ) : eval 0 ((boundary l).eval 1) = 1 := by
    induction l with
    | nil => simp [boundary]
    | cons a l ih =>
      change eval 0 (eval 1 (Q (a+1) * boundary l)) = 1
      rw [eval_mul, eval_mul, Q_at_one_zero, ih, one_mul]
  rw [coeff_zero_eq_eval_zero, R_alg, eval_add, regular_at_zero, hb,
    cycle_cancel (by omega : 1 ≤ c.length), eval_mul, eval_X, zero_mul, sub_zero]
  simp [cycle, zero_pow (by omega : c.length-1 ≠ 0)]

theorem rank_degree {c : List ℕ} (hc : 3 ≤ c.length) :
    (R_alg c).natDegree = n c-1 := by
  have h := congrArg (eval (0 : ℚ)) (reciprocity hc)
  rw [eval_sub, ← coeff_zero_eq_eval_zero, R_star, coeff_reflect, revAt_zero,
    ← coeff_zero_eq_eval_zero, rank_zero hc] at h
  simp only [eval_mul, eval_pow, eval_X, zero_pow (by omega : c.length-1 ≠ 0),
    mul_zero, zero_mul] at h
  exact natDegree_eq_of_le_of_coeff_ne_zero (rank_bound (by omega)) (by linarith)

/-- Geometric sums split into concentric chains. -/
theorem chains (a b : ℕ) :
    qInt (a+1) (X : P) * qInt (b+1) X =
    ∑ h ∈ range (min a b + 1), X^h * qInt (a+b-2*h+1) X := by
  have addQ (u v : ℕ) : qInt (u+v) (X : P) = qInt u X + X^u * qInt v X := by
    simp [qInt, sum_range_add, pow_add, Finset.mul_sum]
  have step (u v : ℕ) : qInt (u+1) (X : P) * qInt (v+1) X =
      X * (qInt u X * qInt v X) + qInt (u+v+1) X := by
    rw [show u+v+1 = u+(v+1) by omega, addQ u (v+1), qInt_succ u,
      show qInt (v+1) (X : P) = 1 + X * qInt v X by
        rw [Nat.add_comm, addQ]; simp [qInt]]
    ring
  induction a generalizing b with
  | zero => simp [qInt]
  | succ a ih =>
    cases b with
    | zero => simp [qInt]
    | succ b =>
      rw [step, show min (a+1) (b+1) = min a b + 1 by omega, sum_range_succ',
        ih, Finset.mul_sum]
      simp only [pow_zero, one_mul, mul_zero, tsub_zero]
      refine congrArg₂ (· + ·) ?_ rfl
      apply sum_congr rfl
      intro h _
      rw [show a+1+(b+1)-2*(h+1) = a+b-2*h by omega, pow_succ', mul_assoc]

def D (c : List ℕ) := n c - 2*c.length

theorem length_le_sum {c : List ℕ} (hp : Positive c) : c.length ≤ c.sum := by
  induction c with
  | nil => simp
  | cons a c ih =>
    obtain ⟨ha,hc⟩ := positive_cons.mp hp
    have := ih hc
    simp; omega

theorem D_cons (a : ℕ) {c : List ℕ} (hp : Positive c) : D ((a+1)::c) = D c + a := by
  have := length_le_sum hp
  simp [D, n]; omega

/-- A finite sum of intervals [h,h+m], each centered at the same d/2. -/
inductive Centered : ℕ → P → Prop
  | zero (d : ℕ) : Centered d 0
  | seg (h m : ℕ) : Centered (2*h+m) (X^h * qInt (m+1) X)
  | add {d : ℕ} {p q : P} : Centered d p → Centered d q → Centered d (p+q)

theorem Centered.sum {d b : ℕ} (f : ℕ → P) (hf : ∀ i < b, Centered d (f i)) :
    Centered d (∑ i ∈ range b, f i) := by
  induction b with
  | zero => simp; exact .zero _
  | succ b ih =>
    rw [sum_range_succ]
    exact (ih fun i hi => hf i (by omega)).add (hf b (by omega))

theorem Centered.mul_qInt {d : ℕ} {p : P} (h : Centered d p) (a : ℕ) :
    Centered (d+a) (p * qInt (a+1) X) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero _
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | seg b m =>
    rw [mul_assoc, chains, Finset.mul_sum]
    apply Centered.sum
    intro i hi
    rw [← mul_assoc, ← pow_add, show 2*b+m+a = 2*(b+i)+(m+a-2*i) by omega]
    exact .seg _ _

theorem S_centered {c : List ℕ} (hp : Positive c) : Centered (D c) (S c) := by
  induction c with
  | nil => simpa [S, D, n, qInt] using Centered.seg 0 0
  | cons a c ih =>
    obtain ⟨ha,hc⟩ := positive_cons.mp hp
    cases a with
    | zero => omega
    | succ a =>
      change Centered (D ((a+1)::c)) (qInt (a+1) X * S c)
      rw [D_cons a hc, mul_comm]
      exact (ih hc).mul_qInt a

/-- Coefficients extended by zero, including at negative indices. -/
def atRank (p : P) (i : ℤ) : ℚ := if 0 ≤ i then p.coeff i.toNat else 0

theorem atRank_add (p q : P) (i : ℤ) :
    atRank (p+q) i = atRank p i + atRank q i := by
  simp only [atRank, coeff_add]; split <;> simp

theorem atRank_seg (h m : ℕ) (i : ℤ) :
    atRank (X^h * qInt (m+1) X) i = if h ≤ i ∧ i ≤ (h:ℤ)+m then 1 else 0 := by
  have coeff_q (a j : ℕ) : (qInt a (X : P)).coeff j = if j < a then 1 else 0 := by
    simp [qInt, finsetSum_coeff, coeff_X_pow]
  rw [atRank, coeff_X_pow_mul', coeff_q]
  split_ifs <;> first | rfl | omega

theorem Centered.shape {d : ℕ} {p : P} (h : Centered d p) (i : ℤ) :
    atRank p ((d:ℤ)-i) = atRank p i ∧
    (2*i ≤ d → atRank p (i-1) ≤ atRank p i) ∧
    (d ≤ 2*i → atRank p (i+1) ≤ atRank p i) ∧
    (d < i → atRank p i = 0) := by
  induction h with
  | zero => simp [atRank]
  | add _ _ ih ih' =>
    simp only [atRank_add]
    exact ⟨congrArg₂ (· + ·) ih.1 ih'.1,
      fun hi => add_le_add (ih.2.1 hi) (ih'.2.1 hi),
      fun hi => add_le_add (ih.2.2.1 hi) (ih'.2.2.1 hi),
      fun hi => by rw [ih.2.2.2 hi, ih'.2.2.2 hi, add_zero]⟩
  | seg b m =>
    simp only [atRank_seg]
    refine ⟨?_, fun hi => ?_, fun hi => ?_, fun hi => ?_⟩ <;>
      split_ifs <;> norm_num <;> omega

theorem unimodality {c : List ℕ} (hp : Positive c) (i : ℤ) :
    atRank (S c) ((D c:ℤ)-i) = atRank (S c) i ∧
    (2*i ≤ D c → atRank (S c) (i-1) ≤ atRank (S c) i) ∧
    (D c ≤ 2*i → atRank (S c) (i+1) ≤ atRank (S c) i) ∧
    (D c < i → atRank (S c) i = 0) := (S_centered hp).shape i

theorem S_degree {c : List ℕ} (hp : Positive c) : (S c).natDegree = D c := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    simpa [atRank] using (unimodality hp j).2.2.2 (by omega)
  · have h := (unimodality hp 0).1
    simp [atRank, coeff_zero_eq_eval_zero, S_at_zero hp] at h
    exact h.trans_ne one_ne_zero

theorem shifted_coeff (p : P) (a b : ℕ) :
    (X^b * p).coeff a = atRank p ((a:ℤ)-b) := by
  rw [coeff_X_pow_mul', atRank]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem diffcoeff {c : List ℕ} (hc : 3 ≤ c.length) {a : ℕ} (ha : a ≤ n c-1) :
    (R_alg c).coeff (n c-1-a) - (R_alg c).coeff a =
      (-1 : ℚ)^(c.length+1) *
        (atRank (S c) ((a:ℤ)-c.length+1) - atRank (S c) ((a:ℤ)-c.length)) := by
  have he := congrArg (fun p : P => p.coeff a) (reciprocity hc)
  have ht : (-1 : P)^(c.length+1) * X^(c.length-1) * (1-X) * S c =
      C ((-1 : ℚ)^(c.length+1)) * (X^(c.length-1) * S c - X^c.length * S c) := by
    rw [map_pow, map_neg, map_one]
    have hx : (X : P)^c.length = X^(c.length-1) * X := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ c.length)]
    rw [hx]; ring
  rw [ht, coeff_sub, R_star, coeff_reflect, revAt_le ha, coeff_C_mul, coeff_sub,
    shifted_coeff, shifted_coeff, show (a:ℤ)-↑(c.length-1) = a-c.length+1 by omega] at he
  exact he

theorem below_first {c : List ℕ} (hc : 3 ≤ c.length) {a : ℕ} (ha : a < c.length-1) :
    (R_alg c).coeff (n c-1-a) = (R_alg c).coeff a := by
  apply sub_eq_zero.mp
  rw [diffcoeff hc (by unfold n; omega), atRank, atRank, ite_eq_right (by omega),
    ite_eq_right (by omega), sub_zero, mul_zero]

theorem first {c : List ℕ} (hc : 3 ≤ c.length) (hp : Positive c) :
    (R_alg c).coeff (n c-c.length) - (R_alg c).coeff (c.length-1) =
      (-1 : ℚ)^(c.length+1) := by
  have h := diffcoeff hc (a := c.length-1) (by unfold n; omega)
  rw [show n c-1-(c.length-1) = n c-c.length by unfold n; omega,
    show (↑(c.length-1) : ℤ) - c.length + 1 = 0 by omega,
    show (↑(c.length-1) : ℤ) - c.length = -1 by omega] at h
  simpa [atRank, coeff_zero_eq_eval_zero, S_at_zero hp] using h

theorem rank_symmetric_iff {c : List ℕ} (hc : 3 ≤ c.length) :
    R_star c = R_alg c ↔ 0 ∈ c := by
  constructor
  · intro h
    by_contra hz
    have hp : Positive c := fun a ha => Nat.pos_of_ne_zero (by rintro rfl; contradiction)
    have h₁ := first hc hp
    have h₂ := congrArg (fun p : P => p.coeff (c.length-1)) h
    dsimp only [R_star] at h₂
    rw [coeff_reflect, revAt_le (by unfold n; omega),
      show n c-1-(c.length-1) = n c-c.length by unfold n; omega] at h₂
    rw [h₂, sub_self] at h₁
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h₁.symm
  · intro hz
    have hs : S c = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨0,hz,qInt_zero _⟩)
    exact sub_eq_zero.mp (by rw [reciprocity hc, hs, mul_zero])

theorem rank_sign {c : List ℕ} (hc : 3 ≤ c.length) (hp : Positive c)
    {a : ℕ} (ha : 2*a < n c-1) :
    (Odd c.length → (R_alg c).coeff a ≤ (R_alg c).coeff (n c-1-a)) ∧
    (Even c.length → (R_alg c).coeff (n c-1-a) ≤ (R_alg c).coeff a) := by
  have hs := (unimodality hp ((a:ℤ)-c.length+1)).2.1 (by unfold D; omega)
  rw [add_sub_cancel_right] at hs
  have he := diffcoeff hc (a := a) (by omega)
  rw [pow_succ] at he
  constructor
  · intro ho
    rw [ho.neg_one_pow] at he
    linarith
  · intro heven
    rw [heven.neg_one_pow] at he
    linarith

theorem Pal.eval_inv {d : ℕ} {p : P} (hp : Pal d p) {A : Type*} [Field A]
    [Algebra ℚ A] (z : A) (hz : z ≠ 0) :
    z^d * p.eval₂ (algebraMap ℚ A) z⁻¹ = p.eval₂ (algebraMap ℚ A) z := by
  let _ := invertibleOfNonzero hz
  have h := eval₂_reflect_mul_pow (algebraMap ℚ A) z d p hp.1
  rw [hp.2, invOf_eq_inv, mul_comm] at h
  exact h

theorem narsym_eval {A : Type*} [Field A] [Algebra ℚ A] {j : ℕ} (hj : 1 ≤ j)
    (z : A) (hz : z ≠ 0) :
    z^(j-1) * aeval z⁻¹ (N j) = aeval z (N j) := (narsym hj).eval_inv z hz

theorem tilesym_eval {A : Type*} [Field A] [Algebra ℚ A] {d : ℕ} (hd : 2 ≤ d)
    (z : A) (hz : z ≠ 0) :
    z^d * aeval z⁻¹ (tile d) = aeval z (tile d) := (tilesym hd).eval_inv z hz

theorem reciprocal_eval {c : List ℕ} (hc : 3 ≤ c.length) {A : Type*} [Field A]
    [Algebra ℚ A] (z : A) (hz : z ≠ 0) :
    (R_star c).eval₂ (algebraMap ℚ A) z =
      z^(n c-1) * (R_alg c).eval₂ (algebraMap ℚ A) z⁻¹ := by
  let _ := invertibleOfNonzero hz
  have hd := rank_bound (by omega : 1 ≤ c.length)
  have hb : (R_star c).natDegree ≤ n c-1 :=
    natDegree_reflect_le.trans (max_le le_rfl hd)
  have h := eval₂_reflect_mul_pow (algebraMap ℚ A) z _ (R_star c) hb
  rw [invOf_eq_inv, R_star, reflect_reflect, mul_comm] at h
  exact h.symm

theorem derivative_reflect {d : ℕ} {p : P} (hd : p.natDegree ≤ d) :
    eval 1 (derivative (reflect d p)) = d * eval 1 p - eval 1 (derivative p) := by
  refine induction_with_natDegree_le (fun f : P =>
    eval 1 (derivative (reflect d f)) = d * eval 1 f - eval 1 (derivative f)) d
    ?_ ?_ ?_ p hd
  · simp
  · intro j a _ hj
    rw [reflect_C_mul_X_pow, revAt_le hj]
    simp only [derivative_mul, derivative_C, derivative_X_pow, eval_add, eval_mul, eval_zero,
      eval_C, eval_pow, eval_X, one_pow, Nat.cast_sub hj]
    ring
  · intro f g _ _ hf hg
    rw [reflect_add, map_add, map_add, eval_add, eval_add, eval_add, hf, hg]
    ring

theorem S_at_one (c : List ℕ) : eval 1 (S c) = (c.prod : ℚ) := by
  induction c with
  | nil => simp [S]
  | cons a c ih =>
    change eval 1 (qInt a X * S c) = _
    rw [eval_mul, ih]
    simp [qInt, eval_finsetSum]

theorem derivative_identity {c : List ℕ} (hc : 3 ≤ c.length) :
    ((n c : ℚ)-1) * eval 1 (R_alg c) - 2 * eval 1 (derivative (R_alg c)) =
      (-1 : ℚ)^c.length * c.prod := by
  have hd := congrArg (fun p : P => eval 1 (derivative p)) (reciprocity hc)
  have hn : 1 ≤ n c := by unfold n; omega
  change eval 1 (derivative (R_star c - R_alg c)) = _ at hd
  rw [map_sub, eval_sub, R_star, derivative_reflect (rank_bound (by omega : 1 ≤ c.length)),
    Nat.cast_sub hn, Nat.cast_one] at hd
  simp only [derivative_mul, map_sub, derivative_one, derivative_X, eval_add, eval_mul,
    eval_sub, eval_one, eval_X, eval_zero, eval_pow, eval_neg, one_pow, sub_self, mul_zero,
    zero_mul, add_zero, zero_add, S_at_one, pow_succ] at hd
  linarith

/-- Patel's all-ones specialization. -/
theorem allone {c : List ℕ} (ho : ∀ a ∈ c, a = 1) :
    R_alg c =
      (∑ h ∈ range c.length, (-1 : P)^h * (c.length.choose h : P) * X^h * N (2*c.length-2*h))
        + (-1)^c.length * X^(c.length-1) := by
  have aux : boundary c = (X^2 - C X)^c.length ∧ S c = 1 := by
    induction c with
    | nil => simp [boundary, S]
    | cons a c ih =>
      have ha := ho a (by simp)
      subst a
      obtain ⟨hb,hs⟩ := ih (fun x hx => ho x (by simp [hx]))
      change Q 2 * boundary c = _ ∧ qInt 1 X * S c = 1
      rw [Q_two, hb, hs, List.length_cons, pow_succ' (X^2 - C (X : P))]
      simp [qInt]
  have term (k h : ℕ) :
      regular ((-C (X : P))^h * ((X : B)^2)^(k-h) * (k.choose h : B)) =
        (-1 : P)^h * (k.choose h : P) * X^h * N (2*k-2*h) := by
    have e : (-C (X : P))^h * ((X : B)^2)^(k-h) * (k.choose h : B) =
        C ((-1 : P)^h * (k.choose h : P) * X^h) * X^(2*k-2*h) := by
      rw [← Nat.mul_sub_left_distrib, pow_mul, map_mul, map_mul, map_pow,
        map_neg, map_one, map_natCast, map_pow, neg_eq_neg_one_mul (C (X : P)), mul_pow]
      ring
    rw [e, regular, moments_term]
  rw [R_alg, cycle, aux.1, aux.2, mul_one, sub_eq_neg_add, add_pow, map_sum, sum_range_succ]
  simp only [term]
  rw [tsub_self, N_zero, mul_zero, add_zero]

/-! ## Divisor multiplicities and descending recovery -/

def e (c : List ℕ) (d : ℕ) : ℕ := (c.filter fun a => decide (d ∣ a)).length

theorem e_cons (a : ℕ) (c : List ℕ) (d : ℕ) :
    e (a::c) d = e c d + if d ∣ a then 1 else 0 := by
  by_cases h : d ∣ a <;> simp [e,h]

theorem e_one (c : List ℕ) : e c 1 = c.length := by simp [e]

theorem root_qInt {d a : ℕ} (hd : 2 ≤ d) (ha : 0 < a)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ (qInt a (X : ℂ[X])) = if d ∣ a then 1 else 0 := by
  have he : qInt a (X : ℂ[X]) * (X - C 1) = X^a - C 1 := by
    rw [map_one]; exact geom_sum_mul X a
  have hne := X_pow_sub_C_ne_zero ha (1 : ℂ)
  have hmul := rootMultiplicity_mul (x := ζ) (he.symm ▸ hne :
      qInt a (X : ℂ[X]) * (X - C 1) ≠ 0)
  rw [he, rootMultiplicity_X_sub_C, ite_eq_right (hζ.ne_one hd), add_zero] at hmul
  rw [← hmul]
  have hr : (X^a - C (1 : ℂ)).IsRoot ζ ↔ d ∣ a := by
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, hζ.pow_eq_one_iff_dvd]
  split
  next h =>
    have hlo := (rootMultiplicity_pos hne).2 (hr.2 h)
    have hhi := rootMultiplicity_le_one_of_separable
      (separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0) one_ne_zero) ζ
    omega
  next h => exact rootMultiplicity_eq_zero (mt hr.mp h)

theorem divisors {c : List ℕ} (hp : Positive c) {d : ℕ} (hd : 2 ≤ d)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    rootMultiplicity ζ ((S c).map (algebraMap ℚ ℂ)) = e c d := by
  induction c with
  | nil => simp [S, e, rootMultiplicity_eq_zero, IsRoot]
  | cons a c ih =>
    have hne : (S (a::c)).map (algebraMap ℚ ℂ) ≠ 0 := by
      intro hz
      have h := eval_map_apply (p := S (a::c)) (algebraMap ℚ ℂ) 0
      rw [hz, eval_zero, S_at_zero hp, map_one] at h
      exact zero_ne_one h
    obtain ⟨ha,hc⟩ := positive_cons.mp hp
    have hq : (qInt a (X : P)).map (algebraMap ℚ ℂ) = qInt a (X : ℂ[X]) := by
      simp [qInt, Polynomial.map_sum]
    change (qInt a X * S c).map (algebraMap ℚ ℂ) ≠ 0 at hne
    rw [Polynomial.map_mul, hq] at hne
    change rootMultiplicity ζ ((qInt a X * S c).map (algebraMap ℚ ℂ)) = _
    rw [Polynomial.map_mul, hq, rootMultiplicity_mul hne, root_qInt hd ha hζ, ih hc,
      e_cons, add_comm]

theorem side_bound {c : List ℕ} (hp : Positive c) : ∀ a ∈ c, a ≤ D c + 1 := by
  induction c with
  | nil => simp
  | cons b c ih =>
    obtain ⟨hb,hc⟩ := positive_cons.mp hp
    cases b with
    | zero => omega
    | succ b =>
      rw [D_cons b hc]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · omega
      · have := ih hc a h
        omega

/-- The index set in (recover), with upper bound B = D+1. -/
def multiples (B d : ℕ) := (Icc 2 B).filter fun q => q*d ≤ B

theorem mem_multiples {B d q : ℕ} :
    q ∈ multiples B d ↔ (2 ≤ q ∧ q ≤ B) ∧ q*d ≤ B := by simp [multiples]

theorem divisor_split {B d a : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : a ≤ B) :
    (if d ∣ a then 1 else 0 : ℕ) =
      (if a = d then 1 else 0) + ∑ q ∈ multiples B d, if a = q*d then 1 else 0 := by
  by_cases h : d ∣ a
  · obtain ⟨r,hr⟩ := h
    rw [mul_comm] at hr
    subst a
    have hrp : r ≠ 0 := by intro h; subst r; simp at ha
    have hrb : r ≤ B := (Nat.le_mul_of_pos_right r hd).trans hb
    rw [ite_eq_left (dvd_mul_left d r)]
    have he (q : ℕ) : r*d = q*d ↔ r = q :=
      ⟨Nat.eq_of_mul_eq_mul_right hd, fun hh => by rw [hh]⟩
    simp only [he, sum_ite_eq]
    by_cases hr1 : r = 1
    · subst r; simp [multiples]
    · have hm : r ∈ multiples B d := mem_multiples.mpr ⟨⟨by omega,hrb⟩,hb⟩
      have hn : r*d ≠ d := by
        intro h
        exact hr1 ((he 1).mp (by simpa using h))
      simp [hn,hm]
  · have hn : a ≠ d := by rintro rfl; exact h dvd_rfl
    have hq (q : ℕ) : a ≠ q*d := fun he => h (he ▸ dvd_mul_left d q)
    simp [h,hn,hq]

theorem e_decomposition {c : List ℕ} (hp : Positive c) {B : ℕ}
    (hb : ∀ a ∈ c, a ≤ B) {d : ℕ} (hd : 1 ≤ d) :
    e c d = c.count d + ∑ q ∈ multiples B d, c.count (q*d) := by
  induction c with
  | nil => simp [e]
  | cons a c ih =>
    obtain ⟨ha,hc⟩ := positive_cons.mp hp
    rw [e_cons, ih hc (fun x hx => hb x (by simp [hx])),
      divisor_split hd ha (hb a (by simp))]
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib]
    ring

theorem recover {c : List ℕ} (hp : Positive c) {d : ℕ} (hd : 2 ≤ d) :
    c.count d = e c d - ∑ q ∈ multiples (D c+1) d, c.count (q*d) := by
  rw [e_decomposition hp (side_bound hp) (by omega : 1 ≤ d), Nat.add_sub_cancel]

theorem recover_one {c : List ℕ} (hp : Positive c) :
    c.count 1 = c.length - ∑ q ∈ Icc 2 (D c+1), c.count q := by
  have h := e_decomposition hp (side_bound hp) (d := 1) le_rfl
  have he : multiples (D c+1) 1 = Icc 2 (D c+1) := by
    ext q
    simp [multiples]
  rw [e_one, he] at h
  simp only [mul_one] at h
  omega

theorem recover_counts {c c' : List ℕ} (hp : Positive c) (hp' : Positive c')
    (hk : c.length = c'.length) (hs : S c = S c') :
    (c : Multiset ℕ) = (c' : Multiset ℕ) := by
  have hD : D c = D c' := by rw [← S_degree hp, ← S_degree hp', hs]
  have he (d : ℕ) (hd : 1 ≤ d) : e c d = e c' d := by
    by_cases hd1 : d = 1
    · rw [hd1, e_one, e_one, hk]
    have hζ := Complex.isPrimitiveRoot_exp d (by omega)
    rw [← divisors hp (by omega : 2 ≤ d) hζ, ← divisors hp' (by omega : 2 ≤ d) hζ, hs]
  have down (r d : ℕ) (hd : 1 ≤ d) (hr : D c + 1 ≤ d+r) : c.count d = c'.count d := by
    induction r using Nat.strong_induction_on generalizing d with
    | h r ih =>
      have eq := e_decomposition hp (side_bound hp) hd
      have eq' := e_decomposition hp' (side_bound hp') hd
      rw [← hD] at eq'
      have hsum : (∑ q ∈ multiples (D c+1) d, c.count (q*d)) =
          ∑ q ∈ multiples (D c+1) d, c'.count (q*d) := by
        apply sum_congr rfl
        intro q hq
        obtain ⟨⟨hq,_⟩,hb⟩ := mem_multiples.mp hq
        have hlt : d < q*d := by
          simpa using Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) hd
        exact ih (r-1) (by omega) (q*d) (by omega) (by omega)
      rw [hsum, he d hd] at eq
      omega
  apply Multiset.coe_eq_coe.mpr
  apply List.perm_iff_count.mpr
  intro d
  cases d with
  | zero =>
    have h : 0 ∉ c := fun h => Nat.lt_irrefl _ (hp 0 h)
    have h' : 0 ∉ c' := fun h => Nat.lt_irrefl _ (hp' 0 h)
    rw [List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem h']
  | succ d => exact down (D c+1) _ (by omega) (by omega)

theorem length_le_of_difference {c c' : List ℕ}
    (hc : 3 ≤ c.length) (hc' : 3 ≤ c'.length) (hp' : Positive c')
    (he : R_star c - R_alg c = R_star c' - R_alg c') : c.length ≤ c'.length := by
  by_contra! hl
  have h := congrArg (fun p : P => p.coeff (c'.length-1)) he
  change (R_star c - R_alg c).coeff _ = (R_star c' - R_alg c').coeff _ at h
  rw [coeff_sub, coeff_sub, R_star, R_star, coeff_reflect, coeff_reflect,
    revAt_le (by unfold n; omega), revAt_le (by unfold n; omega),
    below_first hc (by omega : c'.length-1 < c.length-1), sub_self,
    show n c'-1-(c'.length-1) = n c'-c'.length by unfold n; omega, first hc' hp'] at h
  exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h.symm

theorem recovery {c c' : List ℕ}
    (hc : 3 ≤ c.length) (hc' : 3 ≤ c'.length) (hp : Positive c) (hp' : Positive c')
    (he : R_star c - R_alg c = R_star c' - R_alg c') :
    c.length = c'.length ∧ (c : Multiset ℕ) = (c' : Multiset ℕ) := by
  have hk := le_antisymm (length_le_of_difference hc hc' hp' he)
    (length_le_of_difference hc' hc hp he.symm)
  rw [reciprocity hc, reciprocity hc', hk] at he
  have hx : (1 : P) - X ≠ 0 := by
    rw [← neg_sub]
    simpa using neg_ne_zero.mpr (X_sub_C_ne_zero (1 : ℚ))
  have hs := mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ X_ne_zero)) hx) he
  exact ⟨hk, recover_counts hp hp' hk hs⟩

theorem R_alg_perm {c c' : List ℕ} (h : c.Perm c') : R_alg c = R_alg c' := by
  unfold R_alg cycle S boundary
  rw [(h.map fun a => Q (a+1)).prod_eq, (h.map fun a => qInt a (X : P)).prod_eq,
    h.length_eq]

theorem rank_eq_iff {c c' : List ℕ}
    (hc : 3 ≤ c.length) (hc' : 3 ≤ c'.length) (hp : Positive c) (hp' : Positive c') :
    R_alg c = R_alg c' ↔ (c : Multiset ℕ) = (c' : Multiset ℕ) := by
  constructor
  · intro he
    have hn : n c-1 = n c'-1 := by rw [← rank_degree hc, ← rank_degree hc', he]
    exact (recovery hc hc' hp hp' (by rw [R_star, R_star, he, hn])).2
  · exact fun h => R_alg_perm (Multiset.coe_eq_coe.mp h)

/-! ## Nonvanishing at one, without a counting hypothesis

At z = 1 the moments are Catalan numbers. The ballot differences below
give the action of multiplication by x on the shifted Chebyshev basis.
Each specialized side polynomial is 1 plus a nonnegative combination
of basis elements. The product rule for this basis preserves this fact.
-/
namespace AtOne

def bin (j h : ℕ) : ℚ := (j+j).choose (j+h)
def ballot (j h : ℕ) : ℚ := bin j h - bin j (h+1)
def F (h : ℕ) : P →ₗ[ℚ] ℚ := moments fun j => ballot j h

theorem N_one {j : ℕ} (hj : 0 < j) : eval 1 (N j) = ballot j 0 := by
  have hv : (∑ i ∈ range j, (j.choose i : ℚ) * j.choose (i+1)) = bin j 1 := by
    have h : (∑ i ∈ range j, j.choose i * j.choose (i+1)) = (j+j).choose (j+1) := by
      rw [Nat.choose_symm_of_eq_add (show j+j = (j+1)+(j-1) by omega), Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, show (j-1).succ = j by omega]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      change j.choose i * j.choose (i+1) = j.choose i * j.choose (j-1-i)
      rw [Nat.choose_symm_of_eq_add (show j = (i+1)+(j-1-i) by omega)]
    unfold bin
    exact_mod_cast h
  have hb : bin j 1 * ((j : ℚ)+1) = bin j 0 * j := by
    have h := Nat.choose_succ_right_eq (j+j) j
    rw [Nat.add_sub_cancel] at h
    unfold bin
    rw [add_zero]
    exact_mod_cast h
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
  simp only [N, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, nar,
    mul_assoc]
  rw [← Finset.mul_sum, hv, ballot]
  field_simp
  linarith

theorem bin_succ (j h : ℕ) :
    bin (j+1) (h+1) = bin j h + 2*bin j (h+1) + bin j (h+2) := by
  unfold bin
  rw [show j+1+(j+1) = j+j+1+1 by omega, show j+1+(h+1) = j+h+1+1 by omega,
    Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
  push_cast
  simp only [← Nat.add_assoc]
  ring

theorem bin_zero (j : ℕ) : bin (j+1) 0 = 2 * (bin j 0 + bin j 1) := by
  unfold bin
  simp only [Nat.add_zero]
  rw [show j+1+(j+1) = j+j+1+1 by omega, Nat.choose_succ_succ,
    Nat.choose_symm_of_eq_add (show j+j+1 = j+(j+1) by omega), Nat.choose_succ_succ]
  push_cast
  ring

theorem ballot_step (j h : ℕ) :
    ballot (j+1) (h+1) = ballot j h + 2*ballot j (h+1) + ballot j (h+2) := by
  unfold ballot
  rw [bin_succ, bin_succ]
  ring

theorem ballot_boundary (j : ℕ) :
    ballot (j+1) 0 = ballot j 0 + ballot j 1 := by
  unfold ballot
  rw [bin_zero, bin_succ]
  ring

theorem F_X (h : ℕ) (p : P) :
    F (h+1) (X*p) = F h p + 2 * F (h+1) p + F (h+2) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq]
    ring
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, show X * (C a * X^j) = C a * X^(j+1) by
      rw [pow_succ]; ring]
    simp only [F, moments_term, ballot_step]
    ring

theorem F_X_zero (p : P) : F 0 (X*p) = F 0 p + F 1 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq]
    ring
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, show X * (C a * X^j) = C a * X^(j+1) by
      rw [pow_succ]; ring]
    simp only [F, moments_term, ballot_boundary]
    ring

theorem F_one (h : ℕ) : F h 1 = if h = 0 then 1 else 0 := by
  have ht := moments_term (fun j => ballot j h) 1 0
  cases h <;> simpa [F, ballot, bin] using ht

def specialize : B →+* P := mapRingHom (evalRingHom (1 : ℚ))

theorem specialize_moments (p : B) :
    F 0 (specialize p) = eval 1 (regular p) + eval 1 (p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    ring
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, regular, moments_term]
    change F 0 ((C a * X^j).map (evalRingHom (1 : ℚ))) = _
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, F, moments_term]
    change eval 1 a * ballot j 0 = _
    cases j with
    | zero => simp [ballot, bin]
    | succ j =>
      rw [eval_mul, N_one (Nat.succ_pos j)]
      simp

def U : ℕ → P
  | 0 => 1
  | 1 => X-1
  | j+2 => (X-2)*U (j+1) - U j

theorem U_zero : U 0 = 1 := rfl
theorem U_one : U 1 = X-1 := rfl
theorem U_rec (j : ℕ) : U (j+2) = (X-2)*U (j+1) - U j := by rw [U]

theorem basis (j : ℕ) (p : P) : F 0 (U j * p) = F j p := by
  induction j using Nat.twoStepInduction generalizing p with
  | zero => simp [U]
  | one => rw [U, sub_mul, one_mul, map_sub, F_X_zero]; ring
  | more j hj hj' =>
    rw [U, sub_mul, mul_assoc, sub_mul, two_mul, map_sub, map_sub, map_add,
      ← mul_assoc X, mul_comm X, mul_assoc, hj' (X*p), hj' p, hj p, F_X]
    ring

theorem fusion (i j : ℕ) :
    U (i+1)*U (j+1) = U i*U j + U (i+j+1) + U (i+j+2) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add j, U_rec j, U_one, U_zero]
    ring
  | succ i ih =>
    have h := ih (j+1)
    rw [show i+(j+1) = i+1+j by omega, U_rec j] at h
    rw [U_rec i]
    linear_combination h

inductive Cone : P → Prop
  | zero : Cone 0
  | gen (j : ℕ) : Cone (U j)
  | add {p q : P} : Cone p → Cone q → Cone (p+q)

theorem cone_U_mul (i j : ℕ) : Cone (U i * U j) := by
  induction i generalizing j with
  | zero => rw [U, one_mul]; exact .gen _
  | succ i ih =>
    cases j with
    | zero => rw [U_zero, mul_one]; exact .gen _
    | succ j =>
      rw [fusion]
      exact ((ih j).add (.gen _)).add (.gen _)

theorem Cone.mul {p q : P} (hp : Cone p) (hq : Cone q) : Cone (p*q) := by
  induction hp with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | gen i =>
    induction hq with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
    | gen j => exact cone_U_mul i j

theorem Cone.nonneg {p : P} (hp : Cone p) : 0 ≤ F 0 p := by
  induction hp with
  | zero => simp
  | add _ _ ih ih' => rw [map_add]; exact add_nonneg ih ih'
  | gen j =>
    have h := basis j 1
    rw [mul_one, F_one] at h
    rw [h]
    split <;> norm_num

/-- Shift the indices in the nonconstant part by i. -/
def T : ℕ → ℕ → P
  | 0, _ => 0
  | m+1, i => 2*T m i + T m (i+1) + U (i+1)

theorem T_rec (m i : ℕ) : T (m+1) i = 2*T m i + T m (i+1) + U (i+1) := by rw [T]

theorem T_cone (m i : ℕ) : Cone (T m i) := by
  induction m generalizing i with
  | zero => exact .zero
  | succ m ih =>
    rw [T, two_mul]
    exact (((ih i).add (ih i)).add (ih (i+1))).add (.gen _)

theorem T_shift (m i : ℕ) : T m (i+2) = (X-2)*T m (i+1) - T m i := by
  induction m generalizing i with
  | zero => simp [T]
  | succ m ih =>
    rw [T_rec m (i+2), T_rec m (i+1), T_rec m i, ih (i+1), ih i, U_rec (i+1)]
    ring

theorem T_step (m : ℕ) :
    1 + T (m+2) 0 =
      (X+1+1)*(1+T (m+1) 0) - (X*(1+1)+1)*(1+T m 0) := by
  rw [T_rec (m+1) 0, T_rec m 0, T_rec m 1, T_shift m 0, U_rec 0, U_one, U_zero]
  ring

theorem specialize_Q (m : ℕ) : specialize (Q m) = 1 + T m 0 := by
  have hx : specialize X = X := map_X _
  have hz : specialize (C X) = 1 := by
    change (C X).map (evalRingHom (1 : ℚ)) = 1
    rw [map_C]
    change C (eval 1 X) = 1
    rw [eval_X, map_one]
  induction m using Nat.twoStepInduction with
  | zero => simp [T]
  | one => rw [Q_one, hx, T, T, T, U_one]; ring
  | more m h₀ h₁ =>
    rw [Q, map_sub, map_mul, map_mul, h₁, h₀, T_step]
    simp only [map_add, map_mul, map_one, hx, hz]

theorem boundary_cone (c : List ℕ) : ∃ p, Cone p ∧ specialize (boundary c) = 1 + p := by
  induction c with
  | nil => exact ⟨0, .zero, by simp [boundary]⟩
  | cons a c ih =>
    obtain ⟨p,hp,he⟩ := ih
    have ht := T_cone (a+1) 0
    refine ⟨_, (ht.add hp).add (ht.mul hp), ?_⟩
    change specialize (Q (a+1) * boundary c) = _
    rw [map_mul, specialize_Q, he]
    ring

end AtOne

theorem rank_at_one {c : List ℕ} (hc : 1 ≤ c.length) : 1 ≤ eval 1 (R_alg c) := by
  have he := AtOne.specialize_moments (boundary c)
  rw [cycle_cancel hc, eval_mul, eval_X, one_mul, ← eval_add] at he
  obtain ⟨p,hp,hb⟩ := AtOne.boundary_cone c
  rw [hb, map_add, AtOne.F_one, ite_eq_left rfl] at he
  rw [R_alg, ← he]
  exact le_add_of_nonneg_right hp.nonneg

theorem mean_rank {c : List ℕ} (hc : 3 ≤ c.length) :
    eval 1 (derivative (R_alg c)) / eval 1 (R_alg c) =
      ((n c : ℚ)-1)/2 + (-1 : ℚ)^(c.length+1) * c.prod / (2 * eval 1 (R_alg c)) := by
  have hpos : 0 < eval 1 (R_alg c) := lt_of_lt_of_le zero_lt_one (rank_at_one (by omega))
  have h := derivative_identity hc
  rw [pow_succ]
  field_simp
  linarith

/-- Assembly interface. The list fixes the order used to write the product.
The last two fields forget that order via the canonical list-to-multiset map. -/
structure RankResults (c : List ℕ) : Prop where
  series : PowerSeries.mk Q = gfNum * PowerSeries.invOfUnit gfDen 1
  moments_on_powers : ∀ j : ℕ, L_z (X^j) = if j = 0 then (ι X)⁻¹ else ι (N j)
  narayana : ∀ j : ℕ, 1 ≤ j → Pal (j-1) (N j)
  long_tile : ∀ d : ℕ, 2 ≤ d → Pal d (tile d)
  side_constant : ∀ a : ℕ, (Q (a+1)).eval 0 = -X * qInt a X
  closed_cycle : (boundary c).eval 0 = X * cycle c
  polynomial : fullValue c = ι (R_alg c)
  degree : (R_alg c).natDegree = n c-1
  reciprocal : R_star c - R_alg c = (-1)^(c.length+1) * X^(c.length-1) * (1-X) * S c
  symmetric : R_star c = R_alg c ↔ 0 ∈ c
  below : ∀ a : ℕ, a < c.length-1 → (R_alg c).coeff (n c-1-a) = (R_alg c).coeff a
  first_pair : Positive c →
    (R_alg c).coeff (n c-c.length) - (R_alg c).coeff (c.length-1) = (-1 : ℚ)^(c.length+1)
  chain_product : ∀ a b : ℕ, qInt (a+1) (X : P) * qInt (b+1) X =
    ∑ h ∈ range (min a b + 1), X^h * qInt (a+b-2*h+1) X
  symmetric_unimodal : Positive c → ∀ i : ℤ,
    atRank (S c) ((D c:ℤ)-i) = atRank (S c) i ∧
    (2*i ≤ D c → atRank (S c) (i-1) ≤ atRank (S c) i) ∧
    (D c ≤ 2*i → atRank (S c) (i+1) ≤ atRank (S c) i) ∧
    (D c < i → atRank (S c) i = 0)
  differences : ∀ a : ℕ, a ≤ n c-1 →
    (R_alg c).coeff (n c-1-a) - (R_alg c).coeff a =
      (-1 : ℚ)^(c.length+1) *
        (atRank (S c) ((a:ℤ)-c.length+1) - atRank (S c) ((a:ℤ)-c.length))
  directions : Positive c → ∀ a : ℕ, 2*a < n c-1 →
    (Odd c.length → (R_alg c).coeff a ≤ (R_alg c).coeff (n c-1-a)) ∧
    (Even c.length → (R_alg c).coeff (n c-1-a) ≤ (R_alg c).coeff a)
  derivative_at_one :
    ((n c : ℚ)-1) * eval 1 (R_alg c) - 2 * eval 1 (derivative (R_alg c)) =
      (-1 : ℚ)^c.length * c.prod
  total : 1 ≤ eval 1 (R_alg c)
  mean : eval 1 (derivative (R_alg c)) / eval 1 (R_alg c) =
    ((n c : ℚ)-1)/2 + (-1 : ℚ)^(c.length+1) * c.prod / (2 * eval 1 (R_alg c))
  patel : (∀ a ∈ c, a = 1) → R_alg c =
    (∑ h ∈ range c.length, (-1 : P)^h * (c.length.choose h : P) * X^h * N (2*c.length-2*h))
      + (-1)^c.length * X^(c.length-1)
  primitive_roots : Positive c → ∀ d : ℕ, 2 ≤ d → ∀ ζ : ℂ, IsPrimitiveRoot ζ d →
    rootMultiplicity ζ ((S c).map (algebraMap ℚ ℂ)) = e c d
  descending : Positive c → ∀ d : ℕ, 2 ≤ d →
    c.count d = e c d - ∑ q ∈ multiples (D c+1) d, c.count (q*d)
  ones : Positive c → c.count 1 = c.length - ∑ q ∈ Icc 2 (D c+1), c.count q
  recover_difference : Positive c → ∀ c' : List ℕ, 3 ≤ c'.length → Positive c' →
    R_star c - R_alg c = R_star c' - R_alg c' →
    c.length = c'.length ∧ (c : Multiset ℕ) = (c' : Multiset ℕ)
  classify : Positive c → ∀ c' : List ℕ, 3 ≤ c'.length → Positive c' →
    (R_alg c = R_alg c' ↔ (c : Multiset ℕ) = (c' : Multiset ℕ))

theorem hr_a2_main {c : List ℕ} (hc : 3 ≤ c.length) : RankResults c where
  series := boundarygf
  moments_on_powers := functional
  narayana := fun _ hj => narsym hj
  long_tile := fun _ hd => tilesym hd
  side_constant := constant
  closed_cycle := cycle_cancel (by omega)
  polynomial := full (by omega)
  degree := rank_degree hc
  reciprocal := reciprocity hc
  symmetric := rank_symmetric_iff hc
  below := fun _ ha => below_first hc ha
  first_pair := first hc
  chain_product := chains
  symmetric_unimodal := unimodality
  differences := fun _ ha => diffcoeff hc ha
  directions := fun hp _ ha => rank_sign hc hp ha
  derivative_at_one := derivative_identity hc
  total := rank_at_one (by omega)
  mean := mean_rank hc
  patel := allone
  primitive_roots := fun hp _ hd _ hζ => divisors hp hd hζ
  descending := fun hp _ hd => recover hp hd
  ones := recover_one
  recover_difference := fun hp _ hc' hp' => recovery hc hc' hp hp'
  classify := fun hp _ hc' hp' => rank_eq_iff hc hc' hp hp'

end Proofs.HullRankReciprocity.HR_A2
