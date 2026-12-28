import Proofs.HullRankReciprocity.HR_A1_GeometryAndTilings
import Proofs.HullRankReciprocity.HR_A2_ReciprocityAndRecovery

/-!
# Hull rank reciprocity for geometric noncrossing partitions

The tiling formula and the algebraic decomposition compute the same element
of ℚ(z). Injectivity gives an equality in ℚ[z], so degrees, coefficients
and derivatives can all be read directly from the geometric enumerator.
-/

noncomputable section

namespace Proofs.HullRankReciprocity.HR_ASM

open Polynomial Finset
open HR_A1 (P K Z Polygon R NC n)

variable {cs cs' : List ℕ}

/-! ## Identifying the two polynomial constructions -/

theorem Q_eq (l : ℕ) : HR_A1.Q l = HR_A2.Q l := by
  induction l using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more l h₀ h₁ => rw [HR_A1.Q, HR_A2.Q, h₀, h₁]

theorem boundary_eq (cs : List ℕ) : HR_A1.boundary cs = HR_A2.boundary cs := by
  unfold HR_A1.boundary HR_A2.boundary
  rw [funext Q_eq]

theorem fullValue_eq (cs : List ℕ) : HR_A1.fullValue cs = HR_A2.fullValue cs := by
  unfold HR_A1.fullValue HR_A2.fullValue
  rw [boundary_eq]
  rfl

theorem R_eq_R_alg (G : Polygon cs) : R G = HR_A2.R_alg cs := by
  apply IsFractionRing.injective P K
  calc
    HR_A1.ι (R G) = HR_A1.fullValue cs := (HR_A1.hr_a1_main G).polynomial
    _ = HR_A2.fullValue cs := fullValue_eq cs
    _ = HR_A2.ι (HR_A2.R_alg cs) := (HR_A2.hr_a2_main G.corners).polynomial

theorem perm_iff_multiset (cs cs' : List ℕ) :
    cs.Perm cs' ↔ (cs : Multiset ℕ) = (cs' : Multiset ℕ) :=
  Multiset.coe_eq_coe.symm

theorem multiset_invariance (G : Polygon cs) (G' : Polygon cs')
    (h : (cs : Multiset ℕ) = (cs' : Multiset ℕ)) : R G = R G' :=
  (HR_A1.hr_a1_main G).invariant G' ((perm_iff_multiset cs cs').mpr h)

/-- Evaluation at the indeterminate in ℚ(z) detects polynomial equality.
The degree bound matters because reflection leaves higher indices fixed. -/
theorem pal_iff_symmetry {d : ℕ} {p : P} (hd : p.natDegree ≤ d) :
    HR_A2.Pal d p ↔ Z^d * aeval Z⁻¹ p = aeval Z p := by
  refine ⟨fun hp => hp.eval_inv Z HR_A1.Z_ne, fun h => ⟨hd, ?_⟩⟩
  let _ := invertibleOfNonzero HR_A1.Z_ne
  have hb : (reflect d p).natDegree ≤ d :=
    natDegree_reflect_le.trans (max_le le_rfl hd)
  have e := eval₂_reflect_mul_pow (algebraMap ℚ K) Z d (reflect d p) hb
  rw [invOf_eq_inv, reflect_reflect, mul_comm] at e
  have he : aeval Z (reflect d p) = aeval Z p := e.symm.trans h
  unfold HR_A1.Z HR_A1.ι at he
  rw [aeval_algebraMap_apply, aeval_algebraMap_apply, aeval_X_left_apply,
    aeval_X_left_apply] at he
  exact IsFractionRing.injective P K he

theorem narayana_bridge (G : Polygon cs) (j : ℕ) (hj : 1 ≤ j) :
    HR_A2.Pal (j-1) (HR_A2.N j) ↔
      Z^(j-1) * aeval Z⁻¹ (HR_A1.N j) = aeval Z (HR_A1.N j) :=
  pal_iff_symmetry ((HR_A2.hr_a2_main G.corners).narayana j hj).1

/-- In particular the ordinary geometric enumeration from the tiling proof
has the reflection symmetry used by the algebraic proof. -/
theorem ordinary_pal (G : Polygon cs) (j : ℕ) (hj : 1 ≤ j) :
    HR_A2.Pal (j-1) (∑ p ∈ HR_A1.ordinary j, (X : P)^p.rank) := by
  have h := HR_A1.hr_a1_main G
  rw [h.narayana j hj]
  exact (narayana_bridge G j hj).mpr (h.symmetry j)

/-! ## Geometric reciprocity and the first unequal ranks -/

/-- The reciprocal in equation (rank), taken in the geometric degree. -/
def R_star (G : Polygon cs) : P := reflect (n cs - 1) (R G)

theorem R_star_eq (G : Polygon cs) : R_star G = HR_A2.R_star cs := by
  unfold R_star
  rw [R_eq_R_alg]
  rfl

theorem reciprocal_eval (G : Polygon cs) {A : Type*} [Field A] [Algebra ℚ A]
    (z : A) (hz : z ≠ 0) :
    aeval z (R_star G) = z^(n cs-1) * aeval z⁻¹ (R G) := by
  rw [R_star_eq, R_eq_R_alg]
  exact HR_A2.reciprocal_eval G.corners z hz

/-- Number of geometric partitions in one rank. -/
def rankCount (G : Polygon cs) (a : ℕ) : ℕ := ((NC G).filter fun p => p.rank = a).card

theorem coeff_R (G : Polygon cs) (a : ℕ) : (R G).coeff a = (rankCount G a : ℚ) := by
  simp [HR_A1.R, finsetSum_coeff, coeff_X_pow, rankCount, eq_comm]

structure ReciprocityResults (G : Polygon cs) : Prop where
  degree : (R G).natDegree = n cs - 1
  regular_pal : HR_A2.Pal (n cs - 1) (R G - HR_A2.cycle cs)
  cycle_difference : R_star G - R G = (X-1) * HR_A2.cycle cs
  reciprocity : R_star G - R G =
    (-1)^(cs.length+1) * X^(cs.length-1) * (1-X) * HR_A2.S cs
  symmetric : R_star G = R G ↔ 0 ∈ cs
  below : ∀ a : ℕ, a < cs.length-1 → (R G).coeff (n cs-1-a) = (R G).coeff a
  first_pair : HR_A2.Positive cs →
    (R G).coeff (n cs-cs.length) - (R G).coeff (cs.length-1) = (-1 : ℚ)^(cs.length+1)
  first_unequal : HR_A2.Positive cs →
    (R G).coeff (n cs-cs.length) ≠ (R G).coeff (cs.length-1)
  differences : ∀ a : ℕ, a ≤ n cs-1 →
    (R G).coeff (n cs-1-a) - (R G).coeff a = (-1 : ℚ)^(cs.length+1) *
      (HR_A2.atRank (HR_A2.S cs) ((a:ℤ)-cs.length+1) -
        HR_A2.atRank (HR_A2.S cs) ((a:ℤ)-cs.length))

/-- Corollary 1.2 (Patel), with the coefficient identity of Corollary 5.1. -/
theorem hr_cor_reciprocity (G : Polygon cs) : ReciprocityResults G := by
  have h := HR_A2.hr_a2_main G.corners
  have hfirst : HR_A2.Positive cs →
      (R G).coeff (n cs-cs.length) - (R G).coeff (cs.length-1) = (-1 : ℚ)^(cs.length+1) := by
    rw [R_eq_R_alg]
    exact h.first_pair
  exact {
    degree := by rw [R_eq_R_alg]; exact h.degree
    regular_pal := by
      rw [R_eq_R_alg, HR_A2.R_alg, add_sub_cancel_right]
      exact (HR_A2.balanced_boundary cs).parts.1
    cycle_difference := by
      rw [R_star_eq, R_eq_R_alg, h.reciprocal, HR_A2.cycle, pow_succ]
      ring
    reciprocity := by rw [R_star_eq, R_eq_R_alg]; exact h.reciprocal
    symmetric := by rw [R_star_eq, R_eq_R_alg]; exact h.symmetric
    below := by rw [R_eq_R_alg]; exact h.below
    first_pair := hfirst
    first_unequal := fun hp => sub_ne_zero.mp (by
      rw [hfirst hp]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    differences := by rw [R_eq_R_alg]; exact h.differences
  }

/-- Rank symmetry stated as equality of cardinalities of opposite levels. -/
theorem rank_symmetric_iff (G : Polygon cs) :
    (∀ a : ℕ, a ≤ n cs-1 → rankCount G (n cs-1-a) = rankCount G a) ↔ 0 ∈ cs := by
  rw [← (hr_cor_reciprocity G).symmetric, R_star]
  constructor
  · intro h
    ext a
    rw [coeff_reflect]
    by_cases ha : a ≤ n cs-1
    · rw [revAt_le ha, coeff_R, coeff_R, h a ha]
    · rw [revAt_eq_self_of_lt (by omega)]
  · intro h a ha
    have e := congrArg (fun p : P => p.coeff a) h
    change (reflect (n cs-1) (R G)).coeff a = (R G).coeff a at e
    rw [coeff_reflect, revAt_le ha, coeff_R, coeff_R] at e
    exact_mod_cast e

/-! ## Uniform rank and comparison of opposite ranks -/

theorem eval_one_R (G : Polygon cs) : eval 1 (R G) = ((NC G).card : ℚ) := by
  simp [HR_A1.R, eval_finsetSum]

theorem eval_one_derivative_R (G : Polygon cs) :
    eval 1 (derivative (R G)) = ∑ p ∈ NC G, (p.rank : ℚ) := by
  simp [HR_A1.R, map_sum, eval_finsetSum, derivative_X_pow]

structure MeanAndInequalities (G : Polygon cs) : Prop where
  directions : HR_A2.Positive cs → ∀ a : ℕ, 2*a < n cs-1 →
    (Odd cs.length → (R G).coeff a ≤ (R G).coeff (n cs-1-a)) ∧
    (Even cs.length → (R G).coeff (n cs-1-a) ≤ (R G).coeff a)
  total : eval 1 (R G) = ((NC G).card : ℚ)
  sum_rank : eval 1 (derivative (R G)) = ∑ p ∈ NC G, (p.rank : ℚ)
  nonempty : (NC G).Nonempty
  derivative_at_one : ((n cs : ℚ)-1) * eval 1 (R G) - 2 * eval 1 (derivative (R G)) =
    (-1 : ℚ)^cs.length * cs.prod
  mean : eval 1 (derivative (R G)) / eval 1 (R G) =
    ((n cs : ℚ)-1)/2 + (-1 : ℚ)^(cs.length+1) * cs.prod / (2 * eval 1 (R G))
  uniform_mean : (∑ p ∈ NC G, (p.rank : ℚ)) / (NC G).card =
    ((n cs : ℚ)-1)/2 + (-1 : ℚ)^(cs.length+1) * cs.prod / (2 * eval 1 (R G))
  patel : (∀ a ∈ cs, a = 1) → R G =
    (∑ h ∈ range cs.length, (-1 : P)^h * (cs.length.choose h : P) * X^h *
      HR_A1.N (2*cs.length-2*h)) + (-1)^cs.length * X^(cs.length-1)

/-- Corollary 5.1. Each summand of the uniform mean comes from one partition
whose closed block hulls are pairwise disjoint. -/
theorem hr_cor_mean_and_inequalities (G : Polygon cs) : MeanAndInequalities G := by
  have h := HR_A2.hr_a2_main G.corners
  have hpos : 0 < ((NC G).card : ℚ) := by
    rw [← eval_one_R, R_eq_R_alg]
    exact zero_lt_one.trans_le h.total
  exact {
    directions := by rw [R_eq_R_alg]; exact h.directions
    total := eval_one_R G
    sum_rank := eval_one_derivative_R G
    nonempty := card_pos.mp (by exact_mod_cast hpos)
    derivative_at_one := by rw [R_eq_R_alg]; exact h.derivative_at_one
    mean := by rw [R_eq_R_alg]; exact h.mean
    uniform_mean := by
      rw [← eval_one_derivative_R, ← eval_one_R, R_eq_R_alg]
      exact h.mean
    patel := by rw [R_eq_R_alg]; exact h.patel
  }

/-! ## Recovery without specifying a cyclic order -/

structure RecoveryResults (G : Polygon cs) : Prop where
  recover_difference : HR_A2.Positive cs → ∀ {cs' : List ℕ} (G' : Polygon cs'),
    HR_A2.Positive cs' → R_star G - R G = R_star G' - R G' →
      cs.length = cs'.length ∧ (cs : Multiset ℕ) = (cs' : Multiset ℕ)
  classify : HR_A2.Positive cs → ∀ {cs' : List ℕ} (G' : Polygon cs'),
    HR_A2.Positive cs' → (R G = R G' ↔ (cs : Multiset ℕ) = (cs' : Multiset ℕ))

/-- Theorem 5.2. Each polygon uses its own degree for reflection. -/
theorem hr_thm_recovery (G : Polygon cs) : RecoveryResults G where
  recover_difference hp _ G' hp' := by
    rw [R_star_eq, R_star_eq, R_eq_R_alg, R_eq_R_alg]
    exact (HR_A2.hr_a2_main G.corners).recover_difference hp _ G'.corners hp'
  classify hp _ G' hp' := by
    rw [R_eq_R_alg, R_eq_R_alg]
    exact (HR_A2.hr_a2_main G.corners).classify hp _ G'.corners hp'

/-! ## A triangle with a midpoint on each side -/

open HR_A1 (Point area sameSide BetweenLabels)

/-- Labels 0, 2 and 4 are the corners. Label 6 is the repeat of label 0. -/
def trianglePoint : ℕ → Point
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (1,1)
  | 4 => (0,2)
  | 5 => (0,1)
  | _ => (0,0)

private theorem triangle_injective : Set.InjOn trianglePoint (Set.Iio 6) := by
  intro i hi j hj
  change i < 6 at hi
  change j < 6 at hj
  interval_cases i <;> interval_cases j <;> norm_num [trianglePoint]

private theorem triangle_enclosure :
    convexHull ℝ (trianglePoint '' Set.Iio 6) ⊆
      {p : Point | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 2} := by
  apply convexHull_min
  · rintro _ ⟨i,hi,rfl⟩
    change i < 6 at hi
    interval_cases i <;> norm_num [trianglePoint]
  · rintro x ⟨hx,hy,hxy⟩ y ⟨hu,hv,huv⟩ s t hs ht hst
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hu),
      add_nonneg (mul_nonneg hs hy) (mul_nonneg ht hv), ?_⟩
    linarith [mul_le_mul_of_nonneg_left hxy hs, mul_le_mul_of_nonneg_left huv ht]

/-- A ball in the hull would allow small displacements along both diagonally
opposite directions, making all three supporting inequalities strict. -/
private theorem triangle_boundary (i : ℕ) (hi : i < 6) :
    trianglePoint i ∈ frontier (convexHull ℝ (trianglePoint '' Set.Iio 6)) := by
  refine ⟨subset_closure (subset_convexHull ℝ _ ⟨i,hi,rfl⟩), ?_⟩
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have near (t : ℝ) (ht : |t| < ε) :
      ((trianglePoint i).1+t, (trianglePoint i).2+t) ∈
        convexHull ℝ (trianglePoint '' Set.Iio 6) := by
    apply hball
    simp [Metric.mem_ball, Prod.dist_eq, ht]
  obtain ⟨hx,hy,_⟩ := triangle_enclosure (near (-ε/2) (abs_lt.mpr (by constructor <;> linarith)))
  have hxy := (triangle_enclosure (near (ε/2) (abs_lt.mpr (by constructor <;> linarith)))).2.2
  have h₁ : 0 < (trianglePoint i).1 := by linarith
  have h₂ : 0 < (trianglePoint i).2 := by linarith
  have h₃ : (trianglePoint i).1 + (trianglePoint i).2 < 2 := by linarith
  have hstrict := And.intro h₁ (And.intro h₂ h₃)
  interval_cases i <;> norm_num [trianglePoint] at hstrict

/-- Among the twenty increasing triples only the three sides have zero
area. The closing side occurs in the sorted order 0, 4, 5. -/
private theorem triangle_order {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < 6) :
    0 ≤ area (trianglePoint i) (trianglePoint j) (trianglePoint k) ∧
    (area (trianglePoint i) (trianglePoint j) (trianglePoint k) = 0 →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 2 ∧ j = 3 ∧ k = 4) ∨ (i = 0 ∧ j = 4 ∧ k = 5)) := by
  have hj : 1 ≤ j := by omega
  have hk' : 2 ≤ k := by omega
  interval_cases k <;> interval_cases j <;> interval_cases i <;>
    norm_num [area, trianglePoint]

private theorem triangle_strict {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (hk : k < 6) (hs : ¬sameSide [1,1,1] i k) :
    0 < area (trianglePoint i) (trianglePoint j) (trianglePoint k) := by
  obtain ⟨hn,hz⟩ := triangle_order hij hjk hk
  refine hn.lt_of_ne fun h => hs ?_
  rcases hz h.symm with h | ⟨rfl,rfl,rfl⟩ | h
  · omega
  · norm_num [sameSide]
  · omega

private theorem triangle_straight {a i b : ℕ} (hai : a < i) (hib : i < b) (hb : b ≤ 6)
    (hs : sameSide [1,1,1] a b) :
    trianglePoint i ∈ segment ℝ (trianglePoint a) (trianglePoint b) := by
  have h : (a = 0 ∧ i = 1 ∧ b = 2) ∨ (a = 2 ∧ i = 3 ∧ b = 4) ∨
      (a = 4 ∧ i = 5 ∧ b = 6) := by
    simp only [sameSide] at hs
    omega
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    ext <;> norm_num [trianglePoint]

/-- Collinearity narrows the possibilities to a side. The convex
combination rules out either corner as the point between the other two. -/
private theorem triangle_incidence_ordered {a i b : ℕ} (hab : a < b) (hi : i < 6)
    (hb : b < 6) (hia : i ≠ a) (hib : i ≠ b)
    (h : trianglePoint i ∈ segment ℝ (trianglePoint a) (trianglePoint b)) :
    BetweenLabels [1,1,1] trianglePoint (trianglePoint a) (trianglePoint i) (trianglePoint b) := by
  obtain ⟨s,t,hs,ht,hst,hp⟩ := h
  have hz : area (trianglePoint a) (trianglePoint b) (trianglePoint i) = 0 := by
    rw [← hp, HR_A1.area_affine _ _ _ _ _ _ hst]
    unfold area
    ring
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  rcases lt_or_gt_of_ne hia with hia | hai
  · rw [← HR_A1.area_cyc] at hz
    rcases (triangle_order hia hab hb).2 hz with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      norm_num [trianglePoint] at hx hy <;> linarith
  rcases lt_or_gt_of_ne hib with hib | hbi
  · rw [HR_A1.area_swap] at hz
    rcases (triangle_order hai hib hb).2 (neg_eq_zero.mp hz) with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨0,1,2,hai,hib,by decide,by norm_num [sameSide],rfl,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨2,3,4,hai,hib,by decide,by norm_num [sameSide],rfl,Or.inl ⟨rfl,rfl⟩⟩
    · norm_num [trianglePoint] at hx hy
      linarith
  · rcases (triangle_order hab hbi hi).2 hz with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · norm_num [trianglePoint] at hx hy
      linarith
    · norm_num [trianglePoint] at hx hy
      linarith
    · exact ⟨4,5,6,hbi,by decide,by decide,by norm_num [sameSide],rfl,Or.inr ⟨rfl,rfl⟩⟩

private theorem triangle_incidence {a i b : ℕ} (ha : a < 6) (hi : i < 6) (hb : b < 6)
    (hia : trianglePoint i ≠ trianglePoint a) (hib : trianglePoint i ≠ trianglePoint b)
    (h : trianglePoint i ∈ segment ℝ (trianglePoint a) (trianglePoint b)) :
    BetweenLabels [1,1,1] trianglePoint (trianglePoint a) (trianglePoint i) (trianglePoint b) := by
  have ia : i ≠ a := fun e => hia (congrArg trianglePoint e)
  have ib : i ≠ b := fun e => hib (congrArg trianglePoint e)
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact triangle_incidence_ordered hab hi hb ia ib h
  · exact (hia (by simpa using h)).elim
  · rw [segment_symm] at h
    obtain ⟨x,y,z,hxy,hyz,hz,hs,he,he'⟩ := triangle_incidence_ordered hba hi ha ib ia h
    exact ⟨x,y,z,hxy,hyz,hz,hs,he,he'.symm⟩

/-- The triangle (0,0), (2,0), (0,2) with its three edge midpoints. -/
def trianglePolygon : Polygon [1,1,1] where
  corners := by decide
  pt := trianglePoint
  close := rfl
  inj := triangle_injective
  boundary := triangle_boundary
  ccw := fun _ _ _ hij hjk hk => (triangle_order hij hjk hk).1
  strict := fun _ _ _ => triangle_strict
  straight := fun _ _ _ => triangle_straight
  incidence := fun _ _ _ => triangle_incidence

/-- Both equalities in (triangle) for a concrete geometric partition space. -/
theorem triangle_witness :
    HR_A1.GeometryResults trianglePolygon ∧
    R trianglePolygon = HR_A1.N 6 - 3*X*HR_A1.N 4 + 3*X^2*HR_A1.N 2 - X^2 ∧
    R trianglePolygon = 1 + 12*X + 34*X^2 + 35*X^3 + 12*X^4 + X^5 :=
  ⟨HR_A1.hr_a1_main trianglePolygon, HR_A1.triangle_expansion trianglePolygon,
    HR_A1.triangle trianglePolygon⟩

theorem triangle_card : (NC trianglePolygon).card = 95 := by
  have h := eval_one_R trianglePolygon
  rw [triangle_witness.2.2] at h
  norm_num at h
  exact_mod_cast h.symm

/-! ## The complete result -/

/-- The algebraic statements apply to every list of at least three sides.
The geometric conclusions use only the boundary data in `Polygon`. -/
structure Assembly : Prop where
  geometry : ∀ {cs : List ℕ} (G : Polygon cs), HR_A1.GeometryResults G
  algebra : ∀ {cs : List ℕ}, 3 ≤ cs.length → HR_A2.RankResults cs
  side_polynomials : ∀ l, HR_A1.Q l = HR_A2.Q l
  boundary : ∀ cs, HR_A1.boundary cs = HR_A2.boundary cs
  full_value : ∀ cs, HR_A1.fullValue cs = HR_A2.fullValue cs
  bridge : ∀ {cs : List ℕ} (G : Polygon cs), R G = HR_A2.R_alg cs
  perm : ∀ cs cs' : List ℕ, cs.Perm cs' ↔ (cs : Multiset ℕ) = (cs' : Multiset ℕ)
  invariant : ∀ {cs cs' : List ℕ} (G : Polygon cs) (G' : Polygon cs'),
    (cs : Multiset ℕ) = (cs' : Multiset ℕ) → R G = R G'
  narayana : ∀ j : ℕ, 1 ≤ j → (HR_A2.Pal (j-1) (HR_A2.N j) ↔
    Z^(j-1) * aeval Z⁻¹ (HR_A1.N j) = aeval Z (HR_A1.N j))
  ordinary : ∀ j : ℕ, 1 ≤ j → HR_A2.Pal (j-1) (∑ p ∈ HR_A1.ordinary j, (X : P)^p.rank)
  reciprocal_eval : ∀ {cs : List ℕ} (G : Polygon cs) (z : K), z ≠ 0 →
    aeval z (R_star G) = z^(n cs-1) * aeval z⁻¹ (R G)
  coefficients : ∀ {cs : List ℕ} (G : Polygon cs) (a : ℕ), (R G).coeff a = (rankCount G a : ℚ)
  reciprocity : ∀ {cs : List ℕ} (G : Polygon cs), ReciprocityResults G
  rank_symmetry : ∀ {cs : List ℕ} (G : Polygon cs),
    (∀ a : ℕ, a ≤ n cs-1 → rankCount G (n cs-1-a) = rankCount G a) ↔ 0 ∈ cs
  mean_and_inequalities : ∀ {cs : List ℕ} (G : Polygon cs), MeanAndInequalities G
  recovery : ∀ {cs : List ℕ} (G : Polygon cs), RecoveryResults G
  triangle_card : (NC trianglePolygon).card = 95
  triangle : HR_A1.GeometryResults trianglePolygon ∧
    R trianglePolygon = HR_A1.N 6 - 3*X*HR_A1.N 4 + 3*X^2*HR_A1.N 2 - X^2 ∧
    R trianglePolygon = 1 + 12*X + 34*X^2 + 35*X^3 + 12*X^4 + X^5

/-- Full rank formula, reciprocity, rank inequalities, uniform mean and
recovery, including an explicit configuration with three nonblank sides. -/
theorem hr_main : Assembly where
  geometry := HR_A1.hr_a1_main
  algebra := HR_A2.hr_a2_main
  side_polynomials := Q_eq
  boundary := boundary_eq
  full_value := fullValue_eq
  bridge := R_eq_R_alg
  perm := perm_iff_multiset
  invariant := multiset_invariance
  narayana := narayana_bridge trianglePolygon
  ordinary := ordinary_pal trianglePolygon
  reciprocal_eval := fun G z hz => reciprocal_eval G z hz
  coefficients := coeff_R
  reciprocity := hr_cor_reciprocity
  rank_symmetry := rank_symmetric_iff
  mean_and_inequalities := hr_cor_mean_and_inequalities
  recovery := hr_thm_recovery
  triangle_card := triangle_card
  triangle := triangle_witness

end Proofs.HullRankReciprocity.HR_ASM
