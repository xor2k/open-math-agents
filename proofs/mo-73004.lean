import OMAStatements.S_mo_73004

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  classical
  constructor
  · intro n hn perms
    let weight (s : Fin n → Bool) : ℝ := ∑ i, if s i then 1 else 0
    refine ⟨fun _ => 0, weight, ?_, ?_, fun _ => false, fun _ => true, rfl, ?_⟩
    · intro p hp s
      rfl
    · intro p hp s
      exact Equiv.sum_comp p (fun i => if s i then (1 : ℝ) else 0)
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      simpa [weight] using (ne_of_lt hn' : (0 : ℝ) ≠ n)
  · intro n
    let e := Fintype.equivFin (Fin n → Bool)
    let f (s : Fin n → Bool) : ℝ := (e s).val
    have hf : Function.Injective f := by
      intro s t h
      apply e.injective
      apply Fin.ext
      change ((e s).val : ℝ) = ((e t).val : ℝ) at h
      exact_mod_cast h
    refine ⟨f, ?_, ?_⟩
    · intro p hp s
      have h : p = 1 := Set.mem_singleton_iff.mp hp
      subst p
      rfl
    · intro reps hcover
      have huniv : reps = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro s
        obtain ⟨t, ht, hts⟩ := hcover s
        simpa only [hf hts] using ht
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
