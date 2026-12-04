import OMAStatements.S_mo_261948
open OMA.S_mo_261948

theorem OMA.solution : type_of% @OMA.S_mo_261948.main := by
  intro A _ h
  classical
  apply (isNoetherianRing_iff_ideal_fg (Polynomial A)).2
  intro I
  let g (p : Polynomial A) : PowerSeries A :=
    PowerSeries.C p.leadingCoeff * PowerSeries.X ^ p.natDegree
  let S : Set (PowerSeries A) := g '' (I : Set (Polynomial A))
  have hfg : (Ideal.span S).FG :=
    (isNoetherianRing_iff_ideal_fg (PowerSeries A)).1 h (Ideal.span S)
  obtain ⟨T, hTS, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 hfg
  have hex (i : ↥T) : ∃ p : Polynomial A, p ∈ I ∧ g p = (i : PowerSeries A) :=
    hTS i.property
  choose q hq hqg using hex
  let J : Ideal (Polynomial A) := Ideal.span (Set.range q)
  have hqJ (i : ↥T) : q i ∈ J := Ideal.subset_span ⟨i, rfl⟩
  have hJI : J ≤ I := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hq i)
  have hmatch (p : Polynomial A) (hp : p ∈ I) :
      ∃ r ∈ J, r.natDegree ≤ p.natDegree ∧
        r.coeff p.natDegree = p.leadingCoeff := by
    let n := p.natDegree
    have hg : g p ∈ Submodule.span (PowerSeries A)
        (Set.range (fun i : ↥T => (i : PowerSeries A))) := by
      have hm : g p ∈ Ideal.span S := Ideal.subset_span ⟨p, hp, rfl⟩
      rw [show (Set.range (fun i : ↥T => (i : PowerSeries A))) =
        (T : Set (PowerSeries A)) by ext x; simp]
      exact hT ▸ hm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (PowerSeries A)).1 hg
    let r (i : ↥T) : Polynomial A :=
      if (q i).natDegree ≤ n then
        Polynomial.C (PowerSeries.coeff (n - (q i).natDegree) (c i)) *
          (q i * Polynomial.X ^ (n - (q i).natDegree))
      else 0
    refine ⟨∑ i, r i, J.sum_mem ?_, ?_, ?_⟩
    · intro i _
      unfold r
      split
      · rw [mul_comm (q i)]
        exact J.mul_mem_left _ (J.mul_mem_left _ (hqJ i))
      · exact J.zero_mem
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hri : (r i).natDegree ≤ n := by
        unfold r
        split
        next hi =>
          calc
            _ ≤ (q i * Polynomial.X ^ (n - (q i).natDegree)).natDegree :=
              Polynomial.natDegree_C_mul_le _ _
            _ ≤ (q i).natDegree + (n - (q i).natDegree) := by
              exact Polynomial.natDegree_mul_le.trans
                (Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) _)
            _ = n := by omega
        · simp
      exact hri.trans_lt hm
    · change (∑ i, r i).coeff n = p.leadingCoeff
      have hcoeff := congrArg (PowerSeries.coeff n) hc
      rw [map_sum] at hcoeff
      rw [Polynomial.finsetSum_coeff, ← show PowerSeries.coeff n (g p) = p.leadingCoeff by
        simp [g, n, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow], ← hcoeff]
      apply Finset.sum_congr rfl
      intro i _
      change (r i).coeff n = PowerSeries.coeff n (c i * (i : PowerSeries A))
      rw [← hqg i]
      unfold g r
      rw [← mul_assoc (c i), PowerSeries.coeff_mul_X_pow']
      by_cases hi : (q i).natDegree ≤ n
      · simp only [if_pos hi, Polynomial.coeff_C_mul, PowerSeries.coeff_mul_C]
        have hshift := Polynomial.coeff_mul_X_pow (q i) (n - (q i).natDegree) (q i).natDegree
        rw [show (q i).natDegree + (n - (q i).natDegree) = n by omega,
          Polynomial.coeff_natDegree] at hshift
        rw [hshift]
      · simp [hi]
  have hIJ : I ≤ J := by
    have aux (n : ℕ) (p : Polynomial A) (hn : p.natDegree = n) (hp : p ∈ I) :
        p ∈ J := by
      induction n using Nat.strong_induction_on generalizing p with
      | h n ih =>
        obtain ⟨r, hr, hrd, hrc⟩ := hmatch p hp
        by_cases hd : p - r = 0
        · rwa [sub_eq_zero.mp hd]
        have hle : (p - r).natDegree ≤ n := by
          exact (Polynomial.natDegree_sub_le p r).trans (max_le hn.le (hrd.trans hn.le))
        have hlt : (p - r).natDegree < n := by
          by_contra! hge
          have heq : (p - r).natDegree = p.natDegree := (hle.antisymm hge).trans hn.symm
          have hz : (p - r).leadingCoeff = 0 := by
            rw [← Polynomial.coeff_natDegree, heq, Polynomial.coeff_sub,
              Polynomial.coeff_natDegree, hrc, sub_self]
          exact (Polynomial.leadingCoeff_ne_zero.mpr hd) hz
        have hsub := ih (p - r).natDegree hlt (p - r) rfl (I.sub_mem hp (hJI hr))
        simpa using J.add_mem hsub hr
    intro p hp
    exact aux p.natDegree p rfl hp
  rw [← le_antisymm hJI hIJ]
  exact ⟨Finset.univ.image q, by simp [J, Finset.coe_image]⟩
