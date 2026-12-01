import OMAStatements.S_arxiv_2609_34307

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  classical
  intro G V _ _ _ _ _ H χ hfinite ⟨f, hf, hequiv⟩
  obtain ⟨s, hhead, hlast⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfinite
  let vanishes (P : Submodule (MonoidAlgebra ℂ G) V) : Prop := ∀ v ∈ P, f v = 0
  obtain ⟨i, hlower, hupper⟩ :
      ∃ i : Fin s.length, vanishes (s i.castSucc) ∧ ¬ vanishes (s i.succ) := by
    by_contra h
    have hall (j : Fin (s.length + 1)) : vanishes (s j) := by
      induction j using Fin.induction with
      | zero =>
        change vanishes s.head
        rw [hhead]
        intro v hv
        rw [(Submodule.mem_bot _).mp hv, map_zero]
      | succ i ih =>
        by_contra hn
        exact h ⟨i, ih, hn⟩
    apply hf
    ext v
    have ht : vanishes s.last := hall (Fin.last s.length)
    rw [hlast] at ht
    exact ht v Submodule.mem_top
  let q := (s i.castSucc).comap (s i.succ).subtype
  let fUpper := f.comp ((s i.succ).subtype.restrictScalars ℂ)
  have hker : q.restrictScalars ℂ ≤ LinearMap.ker fUpper :=
    fun v hv => hlower (v : V) hv
  let fQuot : ((s i.succ) ⧸ q) →ₗ[ℂ] ℂ := (q.restrictScalars ℂ).liftQ fUpper hker
  refine ⟨s, hhead, hlast, i, fQuot, ?_, ?_⟩
  · intro hz
    apply hupper
    intro v hv
    exact LinearMap.congr_fun hz (q.mkQ ⟨v, hv⟩)
  · intro g x
    obtain ⟨v, rfl⟩ := q.mkQ_surjective x
    rw [← map_smul]
    exact hequiv g (v : V)
