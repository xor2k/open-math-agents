import OMAStatements.S_mse_3676029
import Mathlib

open OMA.S_mse_3676029 in
theorem OMA_Helpers.isInt {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (𝒜 : ℕ → Submodule A R) [GradedAlgebra 𝒜] (d : ℕ) (hd : 0 < d) :
    Algebra.IsIntegral (veroneseSubalgebra 𝒜 d) R := by
  classical
  refine ⟨fun r => ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 r]
  refine IsIntegral.sum _ fun i _ => ?_
  refine IsIntegral.of_pow hd ?_
  have h : ((DirectSum.decompose 𝒜 r i : R)) ^ d ∈ veroneseSubalgebra 𝒜 d := by
    refine Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, ?_⟩)
    have := SetLike.pow_mem_graded d (DirectSum.decompose 𝒜 r i).2
    simpa [smul_eq_mul] using this
  exact isIntegral_algebraMap (x := (⟨_, h⟩ : veroneseSubalgebra 𝒜 d))

open OMA.S_mse_3676029 in
theorem OMA_Helpers.fg {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (𝒜 : ℕ → Submodule A R) [GradedAlgebra 𝒜] (d : ℕ) (hd : 0 < d)
    (hR : Algebra.FiniteType A R) : (veroneseSubalgebra 𝒜 d).FG := by
  classical
  obtain ⟨s, hs⟩ := hR.out
  let X : Finset R := s.biUnion fun r =>
    (DirectSum.decompose 𝒜 r).support.image fun i => (DirectSum.decompose 𝒜 r i : R)
  have hX : ∀ x : X, ∃ e, (x : R) ∈ 𝒜 e := by
    rintro ⟨x, hx⟩
    simp only [X, Finset.mem_biUnion, Finset.mem_image] at hx
    obtain ⟨r, _, i, _, rfl⟩ := hx
    exact ⟨i, (DirectSum.decompose 𝒜 r i).2⟩
  choose e he using hX
  have hgen : Algebra.adjoin A (X : Set R) = ⊤ := by
    rw [eq_top_iff, ← hs]
    refine Algebra.adjoin_le fun r hr => ?_
    rw [← DirectSum.sum_support_decompose 𝒜 r]
    refine Subalgebra.sum_mem _ fun i hi => Algebra.subset_adjoin ?_
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
  have hmon : ∀ a : X → ℕ, (∏ x : X, (x : R) ^ a x) ∈ 𝒜 (∑ x : X, a x * e x) := by
    intro a
    refine SetLike.prod_mem_graded _ _ _ fun x _ => ?_
    simpa [smul_eq_mul] using SetLike.pow_mem_graded (a x) (he x)
  let T : Finset R := (Finset.univ.image fun x : X => (x : R) ^ d) ∪
    ((Fintype.piFinset fun _ : X => Finset.range d).filter
      fun a => d ∣ ∑ x : X, a x * e x).image fun a => ∏ x : X, (x : R) ^ a x
  have key : ∀ a : X → ℕ, d ∣ ∑ x : X, a x * e x →
      (∏ x : X, (x : R) ^ a x) ∈ Algebra.adjoin A (T : Set R) := by
    intro a ha
    have h1 : (∏ x : X, (x : R) ^ a x) =
        (∏ x : X, ((x : R) ^ d) ^ (a x / d)) * ∏ x : X, (x : R) ^ (a x % d) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have h2 : ∑ x : X, a x * e x =
        d * (∑ x : X, a x / d * e x) + ∑ x : X, a x % d * e x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, ← add_mul, Nat.div_add_mod]
    rw [h1]
    refine Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun x _ =>
      Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _) (Algebra.subset_adjoin ?_)
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨fun x => a x % d, ?_, rfl⟩)
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x =>
        Finset.mem_range.2 (Nat.mod_lt _ hd), ?_⟩
      rw [h2] at ha
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 ha
  refine ⟨T, le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · intro t ht
    have hdeg : ∀ n, d ∣ n → ∀ y ∈ 𝒜 n, y ∈ veroneseSubalgebra 𝒜 d := by
      rintro _ ⟨k, rfl⟩ y hy
      exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨k, hy⟩)
    rcases Finset.mem_union.1 (Finset.mem_coe.1 ht) with h | h
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h
      exact hdeg (d • e x) (by simp) _ (SetLike.pow_mem_graded d (he x))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact hdeg _ (Finset.mem_filter.1 ha).2 _ (hmon a)
  · have hall : ∀ (p : MvPolynomial X A) (k : ℕ),
        (DirectSum.decompose 𝒜 (MvPolynomial.aeval (fun x : X => (x : R)) p) (d * k) : R)
          ∈ Algebra.adjoin A (T : Set R) := by
      intro p k
      induction p using MvPolynomial.induction_on' with
      | monomial a c =>
        rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, DirectSum.decompose_smul,
          Finsupp.prod_fintype _ _ (by simp)]
        change c • (DirectSum.decompose 𝒜 (∏ x : X, (x : R) ^ a x) (d * k) : R) ∈ _
        refine Subalgebra.smul_mem _ ?_ c
        by_cases h : ∑ x : X, a x * e x = d * k
        · rw [DirectSum.decompose_of_mem_same 𝒜 (h ▸ hmon a)]
          exact key a ⟨k, h⟩
        · rw [DirectSum.decompose_of_mem_ne 𝒜 (hmon a) h]
          exact Subalgebra.zero_mem _
      | add p q hp hq =>
        rw [map_add, DirectSum.decompose_add]
        exact Subalgebra.add_mem _ hp hq
    refine Set.iUnion_subset fun k y hy => ?_
    have hy' : y ∈ Algebra.adjoin A (X : Set R) := hgen ▸ Algebra.mem_top
    rw [Algebra.adjoin_eq_range] at hy'
    obtain ⟨p, hp⟩ := hy'
    have h3 := hall p k
    have hp' : MvPolynomial.aeval (fun x : X => (x : R)) p = y := hp
    rw [hp', DirectSum.decompose_of_mem_same 𝒜 hy] at h3
    exact h3

theorem OMA.solution : type_of% @OMA.S_mse_3676029.main := by
  intro A R _ _ _ 𝒜 _ d hd
  have hi := OMA_Helpers.isInt 𝒜 d hd
  refine ⟨hi, fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (Subalgebra.fg_iff_finiteType _).1 (OMA_Helpers.fg 𝒜 d hd h)
  · have : Algebra.FiniteType (OMA.S_mse_3676029.veroneseSubalgebra 𝒜 d) R :=
      Algebra.FiniteType.of_restrictScalars_finiteType A _ R
    exact Algebra.IsIntegral.finite
  · exact Algebra.FiniteType.trans h1 inferInstance
