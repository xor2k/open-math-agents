import OMAStatements.S_mo_16856

open OMA.S_mo_16856

lemma mo16856_evidence {n : ℕ} (d e : Data n) (L : Interval) :
    evidence (PMF.pure (d, L)) e = if e = d then 1 else 0 := by
  classical
  unfold evidence
  rw [tsum_eq_single L]
  · by_cases h : e = d
    · subst e
      simp [PMF.pure_apply]
    · simp [PMF.pure_apply, h, Ne.symm h]
  · intro K hK
    simp [PMF.pure_apply, hK, Ne.symm hK]

lemma mo16856_support {n : ℕ} (d : Data n) (L : Interval) (hL : Fits d L) :
    ∀ (e : Data n) (K : Interval), PMF.pure (d, L) (e, K) ≠ 0 → Fits e K := by
  classical
  intro e K h
  by_cases he : (e, K) = (d, L)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hL
  · exact (h (by simp [PMF.pure_apply, he, Ne.symm he])).elim

lemma mo16856_max {n : ℕ} (d : Data n) (L K : Interval) (hK : K ≠ L) :
    posterior (PMF.pure (d, L)) d K < posterior (PMF.pure (d, L)) d L := by
  classical
  simp [posterior, mo16856_evidence, PMF.pure_apply, hK, Ne.symm hK]

theorem OMA.solution : type_of% @OMA.S_mo_16856.main := by
  classical
  let d : Data 4 := (fun t => (t.val : ℝ), fun _ => 0)
  let I : Interval := (0, 3)
  let J : Interval := (1, 4)
  have hI : Fits d I := by
    refine ⟨by decide, by decide, 0, 0, ?_⟩
    intro t _ _
    simp [d]
  have hJ : Fits d J := by
    refine ⟨by decide, by decide, 0, 0, ?_⟩
    intro t _ _
    simp [d]
  refine ⟨4, d, I, J, PMF.pure (d, I), PMF.pure (d, J), ?_, by decide, hI, hJ,
    mo16856_support d I hI, mo16856_support d J hJ, ?_, ?_,
    mo16856_max d I, mo16856_max d J⟩
  · intro s t h
    apply Fin.ext
    change (s.val : ℝ) = (t.val : ℝ) at h
    exact_mod_cast h
  · intro e
    rw [mo16856_evidence, mo16856_evidence]
  · simp [mo16856_evidence]
