import OMAStatements.S_mo_381633

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  intro Ω ι mΩ μ hμ m hm
  classical
  have graphDependent_of_iIndep (k : ℕ) (G : SimpleGraph ι)
      (hDegree : ∀ i, (G.neighborSet i).encard ≤ k) (h : iIndep m μ) :
      OMA.S_mo_381633.GraphDependent m μ k G := by
    refine ⟨hDegree, fun i => ?_⟩
    -- Independence of the singleton join, adapted from `head_tail_indep` in proofs/mo-376819.lean.
    have hDisjoint : Disjoint ({i} : Set ι) {j | j ≠ i ∧ ¬ G.Adj i j} := by
      simp
    exact indep_of_indep_of_le_left (indep_iSup_of_disjoint hm h hDisjoint)
      (le_iSup₂_of_le i (Set.mem_singleton i) le_rfl)
  refine ⟨graphDependent_of_iIndep, ?_, ?_⟩
  · rintro ⟨G, hDegree, hIndep⟩
    have hNoAdj (i j : ι) : ¬ G.Adj i j := by
      have hEmpty : G.neighborSet i = ∅ := by
        apply Set.encard_eq_zero.mp
        exact nonpos_iff_eq_zero.mp (by simpa using hDegree i)
      intro hAdj
      have hMem : j ∈ G.neighborSet i := hAdj
      simp [hEmpty] at hMem
    -- An event at the new index is independent of the intersection over the preceding indices.
    apply (iIndep_iff m μ).2
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro hf
      have hf' : ∀ j ∈ s, MeasurableSet[m j] (f j) :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hRest : MeasurableSet[⨆ j ∈ {j | j ≠ i ∧ ¬ G.Adj i j}, m j] (⋂ j ∈ s, f j) := by
        apply s.measurableSet_biInter
        intro j hj
        have hMem : j ∈ {j | j ≠ i ∧ ¬ G.Adj i j} :=
          ⟨fun hEq => hi (hEq ▸ hj), hNoAdj i j⟩
        have hLe : m j ≤ ⨆ l ∈ {l | l ≠ i ∧ ¬ G.Adj i l}, m l :=
          le_iSup₂_of_le j hMem le_rfl
        exact hLe _ (hf' j hj)
      rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih hf']
      exact (Indep_iff _ _ _).1 (hIndep i) _ _ (hf i (Finset.mem_insert_self _ _)) hRest
  · intro h
    exact ⟨⊥, graphDependent_of_iIndep 0 ⊥ (by simp) h⟩
