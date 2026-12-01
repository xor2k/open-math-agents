import OMAStatements.S_mo_259513

open Finset OMA.S_mo_259513

private lemma accepts_cons {n : ℕ} (r : Row (n + 1)) (t : ℚ) (x : Fin n → ℚ) :
    accepts r (Fin.cons t x) ↔ r.coeff 0 * t + leftSide r x ≤ r.rhs := by
  simp [accepts, Fin.sum_univ_succ, leftSide]

private lemma accepts_cons_zero {n : ℕ} {r : Row (n + 1)} (h : r.coeff 0 = 0)
    (t : ℚ) (x : Fin n → ℚ) :
    accepts r (Fin.cons t x) ↔ accepts (tailRow r) x := by
  rw [accepts_cons]
  simp [h, accepts, tailRow, leftSide]

private lemma accepts_cons_lower {n : ℕ} {r : Row (n + 1)} (h : r.coeff 0 < 0)
    (t : ℚ) (x : Fin n → ℚ) :
    accepts r (Fin.cons t x) ↔ bound r x ≤ t := by
  rw [accepts_cons, bound, div_le_iff_of_neg' h, le_sub_iff_add_le]

private lemma accepts_cons_upper {n : ℕ} {r : Row (n + 1)} (h : 0 < r.coeff 0)
    (t : ℚ) (x : Fin n → ℚ) :
    accepts r (Fin.cons t x) ↔ t ≤ bound r x := by
  rw [accepts_cons, bound, le_div_iff₀' h, le_sub_iff_add_le]

private lemma accepts_paired {n : ℕ} (l u : Row (n + 1)) (x : Fin n → ℚ) :
    accepts (paired l u) x ↔ bound l x ≤ bound u x := by
  unfold accepts paired bound leftSide
  simp only [sub_mul, ← mul_div_right_comm, sum_sub_distrib, ← sum_div, sub_div]
  constructor <;> intro h <;> linarith only [h]

private lemma exists_between_finsets {L U : Finset ℚ} (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t : ℚ, (∀ l ∈ L, l ≤ t) ∧ (∀ u ∈ U, t ≤ u) := by
  by_cases hL : L.Nonempty
  · exact ⟨L.max' hL, L.le_max', h _ (L.max'_mem hL)⟩
  have noLower (l : ℚ) (hl : l ∈ L) : False := hL ⟨l, hl⟩
  by_cases hU : U.Nonempty
  · exact ⟨U.min' hU, fun l hl => (noLower l hl).elim, U.min'_le⟩
  exact ⟨0, fun l hl => (noLower l hl).elim, fun u hu => (hU ⟨u, hu⟩).elim⟩

-- The projected inequalities compare every lower bound with every upper bound.
private lemma feasible_projection {n : ℕ} (S : Finset (Row (n + 1))) (x : Fin n → ℚ) :
    feasible (projection S) x ↔ ∃ t : ℚ, feasible S (Fin.cons t x) := by
  have zero_mem {r : Row (n + 1)} (hr : r ∈ S) (hz : r.coeff 0 = 0) :
      tailRow r ∈ projection S :=
    mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hr, hz⟩))
  have pair_mem {l u : Row (n + 1)} (hl : l ∈ lowers S) (hu : u ∈ uppers S) :
      paired l u ∈ projection S :=
    mem_union_right _
      (mem_image_of_mem (fun q : Row (n + 1) × Row (n + 1) => paired q.1 q.2)
        (mem_product.mpr ⟨hl, hu⟩ : (l, u) ∈ lowers S ×ˢ uppers S))
  constructor
  · intro hx
    obtain ⟨t, hLower, hUpper⟩ := exists_between_finsets
      (L := (lowers S).image (fun r => bound r x))
      (U := (uppers S).image (fun r => bound r x)) (by
        intro a ha b hb
        obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
        exact (accepts_paired l u x).mp (hx _ (pair_mem hl hu)))
    refine ⟨t, fun r hr => ?_⟩
    rcases lt_trichotomy (r.coeff 0) 0 with hn | hz | hp
    · exact (accepts_cons_lower hn t x).mpr
        (hLower _ (mem_image_of_mem _ (mem_filter.mpr ⟨hr, hn⟩)))
    · exact (accepts_cons_zero hz t x).mpr (hx _ (zero_mem hr hz))
    · exact (accepts_cons_upper hp t x).mpr
        (hUpper _ (mem_image_of_mem _ (mem_filter.mpr ⟨hr, hp⟩)))
  · rintro ⟨t, ht⟩ r hr
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
      obtain ⟨hs, hz⟩ := mem_filter.mp hs
      exact (accepts_cons_zero hz t x).mp (ht s hs)
    · obtain ⟨⟨l, u⟩, hlu, rfl⟩ := mem_image.mp hr
      obtain ⟨hl, hu⟩ := mem_product.mp hlu
      obtain ⟨hl, hn⟩ := mem_filter.mp hl
      obtain ⟨hu, hp⟩ := mem_filter.mp hu
      exact (accepts_paired l u x).mpr
        (((accepts_cons_lower hn t x).mp (ht l hl)).trans
          ((accepts_cons_upper hp t x).mp (ht u hu)))

private lemma hasRational_iff (n : ℕ) (S : Finset (Row n)) :
    hasRational n S = true ↔ ∃ p, feasible S p := by
  induction n with
  | zero =>
    rw [hasRational, decide_eq_true_eq]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨p, hp⟩ => (Subsingleton.elim p (fun _ => 0)) ▸ hp⟩
  | succ n ih =>
    rw [hasRational, ih]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨t, ht⟩ := (feasible_projection S x).mp hx
      exact ⟨Fin.cons t x, ht⟩
    · rintro ⟨p, hp⟩
      exact ⟨Fin.tail p, (feasible_projection S (Fin.tail p)).mpr
        ⟨p 0, by simpa only [Fin.cons_self_tail] using hp⟩⟩

private lemma accepts_outside {n : ℕ} (i : Fin n) (R : ℕ) (s : ℚ) (p : Fin n → ℚ) :
    accepts (outside i R s) p ↔ s * p i ≤ -((R : ℚ) + 1) := by
  change (∑ j, (Pi.single i s : Fin n → ℚ) j * p j) ≤ _ ↔ _
  rw [Finset.sum_eq_single i]
  · simp [outside]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private lemma hasRational_insert_eq_false {n : ℕ} (S : Finset (Row n)) (r : Row n) :
    hasRational n (insert r S) = false ↔ ∀ p, feasible S p → ¬ accepts r p := by
  rw [Bool.eq_false_iff, ne_eq, hasRational_iff]
  simp only [feasible, forall_mem_insert, not_exists]
  exact forall_congr' fun _ => ⟨fun h hS hr => h ⟨hr, hS⟩, fun h ⟨hr, hS⟩ => h hS hr⟩

private lemma fits_iff {n : ℕ} (S : Finset (Row n)) (R : ℕ) :
    fits S R = true ↔
      ∀ p, feasible S p → ∀ i, -((R : ℚ) + 1) < p i ∧ p i < (R : ℚ) + 1 := by
  simp only [fits, decide_eq_true_eq, hasRational_insert_eq_false, accepts_outside, one_mul,
    neg_one_mul, neg_le_neg_iff, not_le]
  exact ⟨fun h p hp i => ⟨(h i).1 p hp, (h i).2 p hp⟩,
    fun h i => ⟨fun p hp => (h p hp i).1, fun p hp => (h p hp i).2⟩⟩

private lemma mem_intRange_iff (R : ℕ) (z : ℤ) :
    z ∈ intRange R ↔ -(R : ℤ) ≤ z ∧ z ≤ (R : ℤ) := by
  simp only [intRange, mem_image, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨hl, hu⟩
    exact ⟨(z + (R : ℤ)).toNat, by omega, by omega⟩

-- The strict rational cutoff bounds put every integer site inside the box.
private lemma site_mem_box {n : ℕ} {S : Finset (Row n)} {R : ℕ}
    (h : fits S R = true) {p : Fin n → ℤ} (hp : isSite S p) : p ∈ box R := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨hl, hu⟩ := (fits_iff S R).mp h (fun j => (p j : ℚ)) hp i
  have lower : -((R : ℤ) + 1) < p i := by exact_mod_cast hl
  have upper : p i < (R : ℤ) + 1 := by exact_mod_cast hu
  exact (mem_intRange_iff R (p i)).mpr ⟨by omega, by omega⟩

private def smallGraphIso {n : ℕ} {S : Finset (Row n)} {R : ℕ}
    (h : fits S R = true) : smallGraph S R ≃g graph S :=
  SimpleGraph.Iso.comap
    { toFun := includeSmall S R
      invFun := fun p => ⟨p.val, site_mem_box h p.property, p.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
    (graph S)

theorem OMA.solution : type_of% @OMA.S_mo_259513.main := by
  intro n S hBounded
  obtain ⟨R, hR⟩ := hBounded
  have hFit : fits S R = true := (fits_iff S R).mpr fun p hp i => by
    obtain ⟨hl, hu⟩ := hR p hp i
    constructor <;> linarith
  constructor
  · exact ⟨R, decide (smallGraph S R).Preconnected, by simp only [trial, hFit, if_true]⟩
  · intro r b hb
    have hr : fits S r = true := by
      cases h : fits S r
      · simp [trial, h] at hb
      · rfl
    simp only [trial, hr, if_true, Option.some.injEq] at hb
    rw [← hb, decide_eq_true_eq]
    exact (smallGraphIso hr).preconnected_iff
