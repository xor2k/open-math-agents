import OMAStatements.S_mo_136858

open MvPolynomial OMA.S_mo_136858
open scoped MonomialOrder

section

variable {σ k A : Type} [Field k] [CommRing A] [Algebra k A]

/- Division by the nonzero kernel polynomials bounds the remainder's degree by the dividend's.
The division step is adapted from `q_297` in proofs/Erdos978.erdos_978.variants.sub_two.lean.
Evaluation of the division identity is adapted from `q_346` in
proofs/Erdos978.erdos_978.variants.sub_two.lean. -/
private theorem exists_reduced (v : σ → A) (m : MonomialOrder σ) (f : MvPolynomial σ k) :
    ∃ r : MvPolynomial σ k, aeval v r = aeval v f ∧ Reduced v m r ∧
      m.degree r ≼[m] m.degree f := by
  classical
  let B : Set (MvPolynomial σ k) := {p | p ≠ 0 ∧ aeval v p = 0}
  let b : B → MvPolynomial σ k := Subtype.val
  have hb : ∀ i, IsUnit (m.leadingCoeff (b i)) :=
    fun i => m.isUnit_leadingCoeff.mpr i.property.1
  obtain ⟨g, r, he, hdeg, hred⟩ := m.div hb f
  have hb_eval (i : B) : aeval v (b i) = 0 := i.property.2
  have hsum : f = (∑ i ∈ g.support, g i * b i) + r := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using he
  refine ⟨r, ?_, fun d hd p hp hzero => hred d hd ⟨p, hp, hzero⟩, ?_⟩
  · have h := congrArg (aeval v) hsum
    simpa only [map_add, map_sum, map_mul, hb_eval, mul_zero, Finset.sum_const_zero, zero_add]
      using h.symm
  · have hsum_deg : m.degree (∑ i ∈ g.support, g i * b i) ≼[m] m.degree f :=
      m.degree_sum_le.trans (Finset.sup_le fun i _ => by simpa only [mul_comm] using hdeg i)
    have hr_eq : r = f - ∑ i ∈ g.support, g i * b i := by
      rw [eq_sub_iff_add_eq, add_comm, ← hsum]
    rw [hr_eq]
    exact m.degree_sub_le.trans (sup_le le_rfl hsum_deg)

private theorem reduced_unique {v : σ → A} {m : MonomialOrder σ}
    {r q : MvPolynomial σ k} (hr : Reduced v m r) (hq : Reduced v m q)
    (he : aeval v r = aeval v q) : r = q := by
  classical
  by_contra hne
  have hn : r - q ≠ 0 := sub_ne_zero.mpr hne
  have hz : aeval v (r - q) = 0 := by rw [map_sub, he, sub_self]
  have hd := m.degree_mem_support hn
  rcases Finset.mem_union.mp (MvPolynomial.support_sub σ r q hd) with h | h
  · exact hr _ h (r - q) hn hz le_rfl
  · exact hq _ h (r - q) hn hz le_rfl

private theorem vars_subset_of_degree_le {m : MonomialOrder σ} {s : Set σ}
    (hs : Eliminates m s) {r q : MvPolynomial σ k}
    (hle : m.degree r ≼[m] m.degree q) (hq : (↑q.vars : Set σ) ⊆ s) :
    (↑r.vars : Set σ) ⊆ s := by
  have hlead : (↑(m.degree q).support : Set σ) ⊆ s := by
    by_cases h : q = 0
    · simp [h]
    · exact (Finset.coe_subset.mpr
        (support_subset_vars_of_mem_support (m.degree_mem_support h))).trans hq
  intro i hi
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
  exact hs d (m.degree q) ((m.le_degree hd).trans hle) hlead hid

end

theorem OMA.solution : type_of% @OMA.S_mo_136858.main := by
  intro σ k A _ _ _ v m s f hs
  obtain ⟨r, hr, hred, _⟩ := exists_reduced v m f
  have hmap : (supported k s).map (aeval v) = Algebra.adjoin k (v '' s) := by
    rw [supported_eq_adjoin_X, AlgHom.map_adjoin, Set.image_image]
    simp only [aeval_X]
  refine ⟨r, ⟨hr, hred, ?_⟩, ?_⟩
  · rw [← hmap, Subalgebra.mem_map]
    constructor
    · rintro ⟨q, hq, hqf⟩
      obtain ⟨t, ht, htred, htdeg⟩ := exists_reduced v m q
      have htr : t = r := reduced_unique htred hred (ht.trans (hqf.trans hr.symm))
      rw [← htr]
      exact vars_subset_of_degree_le hs htdeg (mem_supported.mp hq)
    · intro h
      exact ⟨r, mem_supported.mpr h, hr⟩
  · intro q hq
    exact reduced_unique hq.2.1 hred (hq.1.trans hr.symm)
