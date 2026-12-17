import OMAStatements.S_mo_351529

open OMA.S_mo_351529 MvPolynomial

namespace OMAHelper351529
variable {σ K : Type} [Field K] (I : Ideal (MvPolynomial σ K)) (m : TermOrder σ)

lemma exists_rem (p : MvPolynomial σ K) : ∃ r, remainder I m p r := by
  let B : Set (MvPolynomial σ K) := {g | g ∈ I ∧ g ≠ 0}
  have hB : ∀ b ∈ B, IsUnit (m.leadingCoeff b) := by
    rintro b ⟨_, hb⟩
    exact (m.leadingCoeff_ne_zero_iff.mpr hb).isUnit
  obtain ⟨q, r, h1, _, h3⟩ := m.div_set hB p
  refine ⟨r, ?_, ?_⟩
  · have : p - r = Finsupp.linearCombination _ (fun (b : B) ↦ (b : MvPolynomial σ K)) q := by
      rw [h1]; ring
    rw [this, Finsupp.linearCombination_apply]
    exact Ideal.sum_mem _ (fun b _ => Ideal.mul_mem_left _ _ b.2.1)
  · intro t ht g hg hg0
    exact h3 t ht g ⟨hg, hg0⟩

lemma rem_unique {p r1 r2 : MvPolynomial σ K} (h1 : remainder I m p r1)
    (h2 : remainder I m p r2) : r1 = r2 := by
  classical
  by_contra hne
  have hd : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne
  have hI : r1 - r2 ∈ I := by
    have := I.sub_mem h2.1 h1.1
    simpa using this
  have hmem := m.degree_mem_support hd
  have hs := MvPolynomial.support_sub σ r1 r2 hmem
  rcases Finset.mem_union.mp hs with h | h
  · exact h1.2 _ h _ hI hd le_rfl
  · exact h2.2 _ h _ hI hd le_rfl

lemma rem_add {p q r s : MvPolynomial σ K} (h1 : remainder I m p r)
    (h2 : remainder I m q s) : remainder I m (p + q) (r + s) := by
  classical
  refine ⟨?_, ?_⟩
  · have := I.add_mem h1.1 h2.1
    convert this using 1; ring
  · intro t ht
    rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with h | h
    · exact h1.2 t h
    · exact h2.2 t h

lemma rem_smul (c : K) {p r : MvPolynomial σ K} (h1 : remainder I m p r) :
    remainder I m (c • p) (c • r) := by
  refine ⟨?_, ?_⟩
  · have := I.mul_mem_left (C c) h1.1
    rw [smul_eq_C_mul, smul_eq_C_mul, ← mul_sub]; exact this
  · intro t ht
    exact h1.2 t (MvPolynomial.support_smul ht)

noncomputable def nf : Module.End K (MvPolynomial σ K) where
  toFun p := Classical.choose (exists_rem I m p)
  map_add' p q := (rem_unique I m (Classical.choose_spec (exists_rem I m (p + q)))
    (rem_add I m (Classical.choose_spec (exists_rem I m p))
      (Classical.choose_spec (exists_rem I m q))))
  map_smul' c p := (rem_unique I m (Classical.choose_spec (exists_rem I m (c • p)))
    (rem_smul I m c (Classical.choose_spec (exists_rem I m p))))

lemma nf_normal : normal I m (nf I m) := fun p => Classical.choose_spec (exists_rem I m p)

lemma zero_iff {F : NFMap σ K} (hF : normal I m F) (p : MvPolynomial σ K) :
    F p = 0 ↔ p ∈ I := by
  constructor
  · intro h
    have := (hF p).1
    rw [h, sub_zero] at this; exact this
  · intro h
    exact rem_unique I m (hF p) ⟨by simpa using h, by simp⟩

lemma decomp (F : NFMap σ K) (T : Finset (ExpVec σ)) (p : MvPolynomial σ K)
    (hp : p.support ⊆ T) : F p = ∑ t ∈ T, coeff t p • row F t := by
  have hp' : p = ∑ t ∈ T, monomial t (coeff t p) := by
    conv_lhs => rw [p.as_sum]
    apply Finset.sum_subset hp
    intro t _ ht
    rw [MvPolynomial.notMem_support_iff.mp ht, monomial_zero]
  conv_lhs => rw [hp']
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [row, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

lemma supp_sub [DecidableEq σ] (F : NFMap σ K) (T : Finset (ExpVec σ)) (p : MvPolynomial σ K)
    (hp : p.support ⊆ T) : (F p).support ⊆ positions F T := by
  rw [decomp F T p hp]
  intro s hs
  have := MvPolynomial.support_sum hs
  simp only [positions, Finset.mem_biUnion] at this ⊢
  obtain ⟨t, ht, hs'⟩ := this
  exact ⟨t, ht, MvPolynomial.support_smul hs'⟩

lemma generic [Infinite K] {ι : Type*} (T : Finset (ExpVec σ)) (W : Finset ι)
    (R : ι → ExpVec σ → MvPolynomial σ K) : ∃ c : ExpVec σ → K, (∀ t ∈ T, c t ≠ 0) ∧
    ∀ i ∈ W, ∀ s, (∃ t ∈ T, coeff s (R i t) ≠ 0) → ∑ t ∈ T, c t * coeff s (R i t) ≠ 0 := by
  classical
  let P : ι → Finset (ExpVec σ) := fun i => T.biUnion (fun t => (R i t).support)
  let L : ι → ExpVec σ → MvPolynomial (ExpVec σ) K := fun i s =>
    ∑ t ∈ T, C (coeff s (R i t)) * X t
  let Q : MvPolynomial (ExpVec σ) K := (∏ t ∈ T, X t) * ∏ i ∈ W, ∏ s ∈ P i, L i s
  have hL : ∀ i s, s ∈ P i → L i s ≠ 0 := by
    intro i s hs
    obtain ⟨t0, ht0, hs0⟩ := Finset.mem_biUnion.mp hs
    intro h0
    have := congrArg (coeff (Finsupp.single t0 1)) h0
    simp only [L, coeff_sum, coeff_C_mul, coeff_X', coeff_zero] at this
    rw [Finset.sum_eq_single t0] at this
    · simp at this; exact (MvPolynomial.mem_support_iff.mp hs0) this
    · intro b _ hb
      rw [if_neg]; · simp
      intro h; exact hb (Finsupp.single_left_injective one_ne_zero h)
    · intro h; exact absurd ht0 h
  have hQ : Q ≠ 0 := by
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr fun t _ => X_ne_zero t
    · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun s hs => hL i s hs
  have : ∃ c, eval c Q ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x)
  obtain ⟨c, hc⟩ := this
  simp only [Q, map_mul, map_prod, eval_X] at hc
  have hc1 := left_ne_zero_of_mul hc
  have hc2 := right_ne_zero_of_mul hc
  refine ⟨c, fun t ht => (Finset.prod_ne_zero_iff.mp hc1) t ht, ?_⟩
  intro i hi s ⟨t, ht, hst⟩
  have hsP : s ∈ P i := Finset.mem_biUnion.mpr ⟨t, ht, MvPolynomial.mem_support_iff.mpr hst⟩
  have := (Finset.prod_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hc2) i hi)) s hsP
  simpa [L, mul_comm] using this

end OMAHelper351529

open OMAHelper351529 in
theorem OMA.solution : type_of% @OMA.S_mo_351529.main := by
  intro σ K _ _ I
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    refine ⟨nf I m, nf_normal I m, ?_⟩
    intro F hF
    exact LinearMap.ext fun p => rem_unique I m (hF p) (nf_normal I m p)
  · intro m G hG F hF p r
    constructor
    · rintro rfl
      refine ⟨(hF p).1, ?_⟩
      intro t ht g hg
      exact (hF p).2 t ht g (hG.1 g hg).1 (hG.1 g hg).2
    · rintro ⟨h1, h2⟩
      refine rem_unique I m (hF p) ⟨h1, ?_⟩
      intro t ht g hg hg0 hle
      obtain ⟨g', hg', hle'⟩ := hG.2 g hg hg0
      exact h2 t ht g' hg' (le_trans hle' hle)
  · intro T m F hF
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact ⟨decomp F T p hp, supp_sub F T p hp⟩
    · exact Finset.card_biUnion_le
    · intro h1
      refine ⟨?_, ?_⟩
      · calc work F T ≤ ∑ t ∈ T, 1 := Finset.sum_le_sum h1
          _ = T.card := by simp
      · intro m' F' hF'
        apply Finset.sum_le_sum
        intro t ht
        by_cases h0 : (row F t).support.card = 0
        · rw [h0]; exact Nat.zero_le _
        · have hne : row F t ≠ 0 := by
            intro h; apply h0; rw [h]; simp
          have hne' : row F' t ≠ 0 := by
            intro h
            exact hne ((zero_iff I m hF _).mpr ((zero_iff I m' hF' _).mp h))
          have : 0 < (row F' t).support.card := by
            rw [Finset.card_pos, Finset.nonempty_iff_ne_empty, Ne,
              MvPolynomial.support_eq_empty]
            exact hne'
          have := h1 t ht
          omega
  · intro T W hW F hF
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.exists_min_image W (fun j => work (F j) T) hW
    · exact Finset.exists_min_image W (fun j => (positions (F j) T).card) hW
    · intro hK
      classical
      obtain ⟨c, hc0, hc⟩ := generic T W (fun i t => row (F i) t)
      let p : MvPolynomial σ K := ∑ t ∈ T, monomial t (c t)
      have hcoeff : ∀ t, coeff t p = if t ∈ T then c t else 0 := by
        intro t
        simp only [p, coeff_sum, coeff_monomial]
        rw [Finset.sum_ite_eq']
      have hsupp : p.support = T := by
        ext t
        rw [MvPolynomial.mem_support_iff, hcoeff]
        by_cases ht : t ∈ T
        · simp [ht, hc0 t ht]
        · simp [ht]
      refine ⟨p, hsupp, ?_⟩
      intro i hi
      apply Finset.Subset.antisymm (supp_sub (F i) T p hsupp.le)
      intro s hs
      simp only [positions, Finset.mem_biUnion] at hs
      obtain ⟨t, ht, hst⟩ := hs
      rw [decomp (F i) T p hsupp.le, MvPolynomial.mem_support_iff, coeff_sum]
      have := hc i hi s ⟨t, ht, MvPolynomial.mem_support_iff.mp hst⟩
      convert this using 1
      refine Finset.sum_congr rfl fun t' ht' => ?_
      rw [coeff_smul, hcoeff, if_pos ht', smul_eq_mul]
