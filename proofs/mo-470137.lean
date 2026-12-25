import OMAStatements.S_mo_470137

open OMA.S_mo_470137

open MvPolynomial

theorem separate {n : ℕ} (D : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) :
    ∃ l : ℕ, ∀ p ∈ D, p.1 ≠ p.2 →
      ∑ i, p.1 i * l ^ (i : ℕ) ≠ ∑ i, p.2 i * l ^ (i : ℕ) := by
  classical
  let P : (Fin n →₀ ℕ) → Polynomial ℤ := fun u => ∑ i, Polynomial.C (u i : ℤ) * Polynomial.X ^ (i : ℕ)
  have hcoeff : ∀ (u : Fin n →₀ ℕ) (i : Fin n), (P u).coeff i = u i := by
    intro u i
    simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, Fin.val_inj, -map_natCast]
  let Q : Polynomial ℤ := ∏ p ∈ D.filter (fun p => p.1 ≠ p.2), (P p.1 - P p.2)
  have hQ : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 (fun p hp h => ?_)
    refine (Finset.mem_filter.1 hp).2 (Finsupp.ext fun i => ?_)
    have := congrArg (fun q => Polynomial.coeff q i) h
    simp only [Polynomial.coeff_sub, hcoeff, Polynomial.coeff_zero] at this
    omega
  have : ∃ l : ℕ, Q.eval (l : ℤ) ≠ 0 := by
    by_contra h
    push Not at h
    apply hQ
    refine Polynomial.eq_zero_of_infinite_isRoot Q ?_
    exact Set.Infinite.mono (s := Set.range (fun l : ℕ => (l : ℤ)))
      (by rintro _ ⟨l, rfl⟩; exact h l)
      (Set.infinite_range_of_injective Nat.cast_injective)
  obtain ⟨l, hl⟩ := this
  refine ⟨l, fun p hp hne heq => hl ?_⟩
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hp, hne⟩) ?_
  have ev : ∀ u : Fin n →₀ ℕ, (P u).eval (l : ℤ) = ((∑ i, u i * l ^ (i : ℕ) : ℕ) : ℤ) := by
    intro u
    simp [P, Polynomial.eval_finset_sum]
  rw [Polynomial.eval_sub, ev, ev, heq, sub_self]

theorem unseparated {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊥) :
    ∃ f ∈ I, ¬ Set.InjOn (fun u : Fin n →₀ ℕ => ∑ i, u i * w i) f.support := by
  classical
  let W : (Fin n →₀ ℕ) → ℕ := fun u => ∑ i, u i * w i
  have Wadd : ∀ u v, W (u + v) = W u + W v := by
    intro u v
    simp [W, add_mul, Finset.sum_add_distrib]
  have Wsingle : ∀ (i : Fin n) (c : ℕ), W (Finsupp.single i c) = c * w i := by
    intro i c
    simp [W, Finsupp.single_apply, ite_mul]
  have hab : ∃ a b : Fin n →₀ ℕ, a ≠ b ∧ W a = W b := by
    set i0 : Fin n := ⟨0, by omega⟩
    set i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    by_cases h : w i0 = 0
    · by_cases h' : w i1 = 0
      · refine ⟨Finsupp.single i0 1, Finsupp.single i1 1, ?_, ?_⟩
        · intro e
          rcases Finsupp.single_eq_single_iff _ _ _ _ |>.1 e with ⟨e1, _⟩ | ⟨e1, _⟩
          · exact h01 e1
          · exact one_ne_zero e1
        · rw [Wsingle, Wsingle, h, h']
      · refine ⟨Finsupp.single i0 1, 0, by simp, ?_⟩
        rw [Wsingle, h]
        simp [W]
    · refine ⟨Finsupp.single i0 (w i1), Finsupp.single i1 (w i0), ?_, ?_⟩
      · intro e
        rcases Finsupp.single_eq_single_iff _ _ _ _ |>.1 e with ⟨e1, _⟩ | ⟨_, e2⟩
        · exact h01 e1
        · exact h e2
      · rw [Wsingle, Wsingle, mul_comm]
  obtain ⟨a, b, hne, hW⟩ := hab
  obtain ⟨g, hgI, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  set h : MvPolynomial (Fin n) K := monomial a 1 - monomial b 1 with hh
  refine ⟨g * h, I.mul_mem_right _ hgI, fun inj => ?_⟩
  obtain ⟨u0, hu0⟩ := ne_zero_iff.1 hg
  set d := W u0 with hd
  set e := W a with he
  let comp : ℕ → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K :=
    fun m p => ∑ u ∈ p.support.filter (fun u => W u = m), monomial u (p.coeff u)
  have ccomp : ∀ m p u, (comp m p).coeff u = if W u = m then p.coeff u else 0 := by
    intro m p u
    simp only [comp, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases h1 : W u = m
    · by_cases h2 : p.coeff u = 0
      · simp [h1, h2]
      · rw [if_pos (Finset.mem_filter.2 ⟨mem_support_iff.2 h2, h1⟩), if_pos h1]
    · simp [h1]
  have mon : ∀ (p : MvPolynomial (Fin n) K) (c : Fin n →₀ ℕ), W c = e →
      comp (d + e) (p * monomial c 1) = comp d p * monomial c 1 := by
    intro p c hc
    ext u
    rw [ccomp, coeff_mul_monomial', coeff_mul_monomial', ccomp]
    by_cases hcu : c ≤ u
    · have hsum : W u = W (u - c) + e := by
        rw [← hc, ← Wadd, tsub_add_cancel_of_le hcu]
      simp only [if_pos hcu]
      by_cases h1 : W u = d + e
      · have h2 : W (u - c) = d := by omega
        rw [if_pos h1, if_pos h2]
      · have h2 : W (u - c) ≠ d := by omega
        rw [if_neg h1, if_neg h2, zero_mul]
    · simp only [if_neg hcu, ite_self]
  have split : comp (d + e) (g * h) = comp d g * h := by
    have csub : ∀ m p q, comp m (p - q) = comp m p - comp m q := by
      intro m p q
      ext u
      rw [coeff_sub, ccomp, ccomp, ccomp, coeff_sub]
      split_ifs <;> simp
    rw [hh, mul_sub, mul_sub, csub, mon g a he.symm, mon g b hW.symm]
  have nz : comp d g * h ≠ 0 := by
    refine mul_ne_zero (fun z => ?_) (fun z => ?_)
    · have := congrArg (coeff u0) z
      rw [ccomp, if_pos hd.symm, coeff_zero] at this
      exact hu0 this
    · rw [hh, sub_eq_zero] at z
      exact hne (monomial_left_injective one_ne_zero z)
  obtain ⟨u, hu⟩ := ne_zero_iff.1 (split ▸ nz)
  have hu' := hu
  rw [ccomp] at hu'
  split_ifs at hu' with hWu
  swap
  · exact hu' rfl
  have mono : comp (d + e) (g * h) = monomial u ((g * h).coeff u) := by
    ext v
    rw [ccomp, coeff_monomial]
    by_cases huv : u = v
    · subst huv
      rw [if_pos hWu, if_pos rfl]
    · rw [if_neg huv]
      split_ifs with hWv
      swap
      · rfl
      by_contra hv
      exact huv (inj (mem_support_iff.2 hu') (mem_support_iff.2 hv) (show W u = W v by omega))
  have ev := congrArg (eval (fun _ => (1 : K))) (split.symm.trans mono)
  have h0 : eval (fun _ : Fin n => (1 : K)) h = 0 := by
    rw [hh, map_sub, eval_monomial, eval_monomial]
    simp [Finsupp.prod]
  rw [map_mul, h0, mul_zero, eval_monomial] at ev
  simp [Finsupp.prod] at ev
  exact hu' ev.symm

theorem OMA.solution : type_of% @OMA.S_mo_470137.main := by
  intro K _ n
  refine ⟨?_, fun hn w I hI => unseparated hn w I hI, ?_⟩
  · intro F
    classical
    obtain ⟨l, hl⟩ := separate (F.biUnion fun f => f.support ×ˢ f.support)
    refine ⟨l, fun f hf u hu v hv huv => ?_⟩
    by_contra hne
    exact hl (u, v) (Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_product.2 ⟨hu, hv⟩⟩) hne huv
  · intro I y
    set σ := Polynomial.mapRingHom (MvPolynomial.eval y : MvPolynomial (Fin n) K →+* K) with hσ
    have surj : Function.Surjective σ := by
      refine Polynomial.map_surjective _ (fun c => ⟨C c, ?_⟩)
      simp
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (I.map σ)).principal
    have hg' : I.map σ = Ideal.span {g} := hg
    have hgm : g ∈ I.map σ := by
      rw [hg']
      exact Ideal.mem_span_singleton_self g
    obtain ⟨f, hfI, hfg⟩ := (Ideal.mem_map_iff_of_surjective σ surj).1 hgm
    have hfg' : f.map (MvPolynomial.eval y) = g := hfg
    refine ⟨f, hfI, by rw [hfg']; exact hg', ?_⟩
    intro L _ _ z
    rw [hfg']
    constructor
    · intro hz h hh
      have : σ h ∈ I.map σ := Ideal.mem_map_of_mem σ hh
      rw [hg', Ideal.mem_span_singleton] at this
      obtain ⟨q, hq⟩ := this
      have hq' : h.map (MvPolynomial.eval y) = g * q := hq
      rw [hq', map_mul, hz, zero_mul]
    · intro H
      rw [← hfg']
      exact H f hfI
