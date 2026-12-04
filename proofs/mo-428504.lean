import OMAStatements.S_mo_428504
import Mathlib

open OMA.S_mo_428504
open Finset MvPolynomial
open scoped BigOperators

namespace OMAMatchingProof

noncomputable def rows {σ : Type*} {R : Type*} [CommSemiring R]
    (l : List (σ →₀ ℕ)) : MvPolynomial σ R :=
  (l.map fun a => monomial a 1).sum

lemma rows_cons {σ R : Type*} [CommSemiring R] (a : σ →₀ ℕ) (l : List (σ →₀ ℕ)) :
    rows (R := R) (a :: l) = monomial a 1 + rows l := rfl

lemma rows_append {σ R : Type*} [CommSemiring R] (l r : List (σ →₀ ℕ)) :
    rows (R := R) (l ++ r) = rows l + rows r := by
  simp [rows, List.sum_append]

lemma rows_shift {σ R : Type*} [CommSemiring R] (a : σ →₀ ℕ) (l : List (σ →₀ ℕ)) :
    rows (R := R) (l.map (a + ·)) = monomial a 1 * rows l := by
  induction l with
  | nil => simp [rows]
  | cons b l ih =>
    rw [List.map_cons, rows_cons, rows_cons, mul_add, ih, MvPolynomial.monomial_mul, one_mul]

lemma rows_combine {σ R : Type*} [CommSemiring R] (l r : List (σ →₀ ℕ)) :
    rows (R := R) (combine l r) = rows l * rows r := by
  induction l with
  | nil => simp [combine, rows]
  | cons a l ih =>
    change rows ((r.map (a + ·)) ++ combine l r) = _
    rw [rows_append, rows_shift, ih, rows_cons, add_mul]

lemma rows_product {σ R : Type*} [CommSemiring R] (ls : List (List (σ →₀ ℕ))) :
    rows (R := R) (productRows ls) = (ls.map fun l => rows l).prod := by
  induction ls with
  | nil => simp [productRows, rows]
  | cons l ls ih => simp [productRows, rows_combine, ih]

lemma rows_replicate {σ R : Type*} [CommSemiring R] (l : List (σ →₀ ℕ)) (k : ℕ) :
    rows (R := R) (productRows (List.replicate k l)) = rows l ^ k := by
  rw [rows_product, List.map_replicate, List.prod_replicate]

lemma coeff_rows {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (l : List (σ →₀ ℕ)) (z : σ →₀ ℕ) :
    coeff z (rows (R := R) l) = (l.count z : R) := by
  induction l with
  | nil => simp [rows]
  | cons a l ih =>
    rw [rows_cons, coeff_add, ih]
    by_cases h : a = z
    · subst a
      simp [coeff_monomial, Nat.cast_add, add_comm]
    · simp [coeff_monomial, h]

noncomputable def targetPoly {n : ℕ} (R : Type*) [CommSemiring R]
    (S : Finset (VertexSet n)) : MvPolynomial (Edge n) R :=
  rows (productRows ((insert Finset.univ S).toList.map matchingRows))

lemma rows_positive {n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (VertexSet n)) (k : ℕ) :
    rows (R := R) (positiveRows S k) = targetPoly R S ^ k :=
  rows_replicate _ _

lemma matching_monomial {n : ℕ} {R : Type*} [CommSemiring R] (M : Finset (Edge n)) :
    monomial (matchingExponent M) (1 : R) = ∏ e ∈ M, X e := by
  classical
  induction M using Finset.induction_on with
  | empty => simp [matchingExponent]
  | @insert e M he ih =>
    unfold matchingExponent at ih ⊢
    rw [Finset.sum_insert he, Finset.prod_insert he, ← ih, X,
      MvPolynomial.monomial_mul, one_mul]

lemma eval_matching {n : ℕ} (w : Edge n → ℂ) (U : VertexSet n) :
    eval w (rows (R := ℂ) (matchingRows U)) = weight w U := by
  classical
  simp [rows, matchingRows, List.map_map, Function.comp_def, matching_monomial,
    weight]

lemma eval_target {n : ℕ} (w : Edge n → ℂ) (S : Finset (VertexSet n)) :
    eval w (targetPoly ℂ S) = ∏ U ∈ insert Finset.univ S, weight w U := by
  classical
  simp [targetPoly, rows_product, List.map_map, Function.comp_def, eval_matching]

lemma map_rows {σ : Type*} (l : List (σ →₀ ℕ)) :
    MvPolynomial.map (algebraMap ℚ ℂ) (rows (R := ℚ) l) = rows l := by
  induction l with
  | nil => simp [rows]
  | cons a l ih => simp [rows_cons, ih]

lemma coeff_mul_rows {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℚ) (l : List (σ →₀ ℕ)) (z : σ →₀ ℕ) :
    coeff z (p * rows l) =
      (AddMonoidAlgebra.coeff p).sum fun a q => q * ((l.map (a + ·)).count z : ℚ) := by
  classical
  have hm (a : σ →₀ ℕ) (q : ℚ) :
      coeff z (monomial a q * rows l) = q * ((l.map (a + ·)).count z : ℚ) := by
    have h : monomial a q = C q * monomial a 1 := by rw [C_mul_monomial, mul_one]
    rw [h, mul_assoc, ← rows_shift, coeff_C_mul, coeff_rows]
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.sum_mul, coeff_sum]
  simp only [hm]
  rfl

noncomputable def forbiddenIdeal {n : ℕ} (S : Finset (VertexSet n)) :
    Ideal (MvPolynomial (Edge n) ℚ) :=
  Ideal.span (Set.range fun U : Bad S => rows (matchingRows U.val))

lemma aeval_rows {σ : Type*} (w : σ → ℂ) (l : List (σ →₀ ℕ)) :
    aeval w (rows (R := ℚ) l) = eval w (rows (R := ℂ) l) := by
  rw [← map_rows l, MvPolynomial.eval_map]
  rfl

lemma aeval_target {n : ℕ} (w : Edge n → ℂ) (S : Finset (VertexSet n)) :
    aeval w (targetPoly ℚ S) = ∏ U ∈ insert Finset.univ S, weight w U := by
  unfold targetPoly
  rw [aeval_rows]
  exact eval_target w S

lemma point_iff {n : ℕ} {S : Finset (VertexSet n)} (hS : S ⊆ admissible n)
    (w : Edge n → ℂ) :
    (w ∈ zeroLocus ℂ (forbiddenIdeal S) ∧ aeval w (targetPoly ℚ S) ≠ 0) ↔
      (weight w Finset.univ ≠ 0 ∧ S = (admissible n).filter (fun U => weight w U ≠ 0)) := by
  classical
  have hz : w ∈ zeroLocus ℂ (forbiddenIdeal S) ↔ ∀ U : Bad S, weight w U.val = 0 := by
    constructor
    · intro hw U
      have hm : rows (R := ℚ) (matchingRows U.val) ∈ forbiddenIdeal S :=
        Ideal.subset_span ⟨U, rfl⟩
      have he := hw _ hm
      rwa [aeval_rows, eval_matching] at he
    · intro hw p hp
      obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro U _
      rw [map_mul, aeval_rows, eval_matching, hw U, mul_zero]
  rw [hz, aeval_target, Finset.prod_ne_zero_iff]
  constructor
  · intro ⟨hbad, hgood⟩
    refine ⟨hgood _ (Finset.mem_insert_self _ _), ?_⟩
    ext U
    rw [Finset.mem_filter]
    constructor
    · intro hU
      exact ⟨hS hU, hgood U (Finset.mem_insert_of_mem hU)⟩
    · intro ⟨hU, hne⟩
      by_contra hn
      exact hne (hbad ⟨U, Finset.mem_sdiff.mpr ⟨hU, hn⟩⟩)
  · intro ⟨huniv, hfilter⟩
    refine ⟨?_, ?_⟩
    · intro U
      by_contra hn
      have hm := Finset.mem_sdiff.mp U.property
      exact hm.2 ((congrArg (fun T : Finset (VertexSet n) => U.val ∈ T) hfilter).mpr
        (Finset.mem_filter.mpr ⟨hm.1, hn⟩))
    · intro U hU
      rcases Finset.mem_insert.mp hU with h | h
      · simpa [h] using huniv
      · rw [hfilter] at h
        exact (Finset.mem_filter.mp h).2

lemma realizes_radical {n : ℕ} (S : Finset (VertexSet n)) :
    realizes S ↔ S ⊆ admissible n ∧ targetPoly ℚ S ∉ (forbiddenIdeal S).radical := by
  classical
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  constructor
  · rintro ⟨w, hw, hfilter⟩
    have hs : S ⊆ admissible n := hfilter.symm ▸ Finset.filter_subset _ _
    obtain ⟨hz, hp⟩ := (point_iff hs w).mpr ⟨hw, hfilter⟩
    exact ⟨hs, fun hv => hp (hv w hz)⟩
  · rintro ⟨hs, hv⟩
    change ¬ (∀ w ∈ zeroLocus ℂ (forbiddenIdeal S), aeval w (targetPoly ℚ S) = 0) at hv
    push Not at hv
    obtain ⟨w, hw, hp⟩ := hv
    exact ⟨w, (point_iff hs w).mp ⟨hw, hp⟩⟩

lemma trade_iff_mem {n : ℕ} (S : Finset (VertexSet n)) (k : ℕ) :
    trade S k ↔ targetPoly ℚ S ^ k ∈ forbiddenIdeal S := by
  classical
  unfold forbiddenIdeal
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun U => AddMonoidAlgebra.ofCoeff (c U), ?_⟩
    apply MvPolynomial.ext
    intro z
    rw [← rows_positive, coeff_rows, coeff_sum]
    simp only [coeff_mul_rows]
    exact (hc z).symm
  · rintro ⟨c, hc⟩
    refine ⟨fun U => AddMonoidAlgebra.coeff (c U), ?_⟩
    intro z
    have hz := congrArg (coeff z) hc.symm
    rw [← rows_positive, coeff_rows, coeff_sum] at hz
    simpa only [coeff_mul_rows] using hz

lemma support_iff {n : ℕ} (S : Finset (VertexSet n)) :
    realizes S ↔ S ⊆ admissible n ∧ ∀ k : ℕ, ¬trade S k := by
  classical
  rw [realizes_radical, Ideal.mem_radical_iff]
  simp only [not_exists, trade_iff_mem]

lemma trade_mono {n : ℕ} {S : Finset (VertexSet n)} {k l : ℕ} (h : k ≤ l) :
    trade S k → trade S l := by
  rw [trade_iff_mem, trade_iff_mem]
  intro hk
  rw [← Nat.sub_add_cancel h, pow_add]
  exact Ideal.mul_mem_left _ _ hk

end OMAMatchingProof

open OMAMatchingProof

theorem OMA.solution : type_of% @OMA.S_mo_428504.main := by
  classical
  refine ⟨fun n S => support_iff S, ?_⟩
  intro n
  let order : Finset (VertexSet n) → ℕ :=
    fun S => if h : ∃ k, trade S k then h.choose else 0
  let B := Finset.univ.sup order
  refine ⟨B, fun S => ?_⟩
  rw [support_iff]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨hs, ht B⟩
  · rintro ⟨hs, ht⟩
    refine ⟨hs, fun k hk => ht ?_⟩
    have he : ∃ m, trade S m := ⟨k, hk⟩
    have ho : trade S (order S) := by
      simpa only [order, dif_pos he] using he.choose_spec
    exact trade_mono (Finset.le_sup (Finset.mem_univ S)) ho
