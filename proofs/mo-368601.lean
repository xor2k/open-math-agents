import OMAStatements.S_mo_368601
open OMA.S_mo_368601

lemma oma_cantor_box (a : Cantor) (V : Set Cantor) (hV : IsOpen V) (ha : a ∈ V) :
    ∃ (I : Set ℕ) (t : ℕ → Set Bool), I.Finite ∧ a ∈ I.pi t ∧ I.pi t ⊆ V := by
  have hn := hV.mem_nhds ha
  rw [nhds_pi] at hn
  obtain ⟨I, hI, t, ht, hsub⟩ := Filter.mem_pi.mp hn
  exact ⟨I, t, hI, fun i _ => mem_of_mem_nhds (ht i), hsub⟩

lemma oma_cantor_compact_open (a : Cantor) (V : Set Cantor) (hV : IsOpen V) (ha : a ∈ V) :
    ∃ K : Set Cantor, a ∈ K ∧ K ⊆ V ∧ IsOpen K ∧ IsCompact K := by
  obtain ⟨I, t, hI, haK, hsub⟩ := oma_cantor_box a V hV ha
  exact ⟨I.pi t, haK, hsub, isOpen_set_pi hI (fun _ _ => isOpen_discrete _),
    (isClosed_set_pi fun _ _ => isClosed_discrete _).isCompact⟩

lemma oma_cantor_singleton (a : Cantor) : ¬ IsOpen ({a} : Set Cantor) := by
  classical
  intro h
  obtain ⟨I, t, hI, ha, hsub⟩ := oma_cantor_box a {a} h (Set.mem_singleton a)
  obtain ⟨n, hn⟩ := hI.exists_notMem
  let b : Cantor := Function.update a n (!(a n))
  have hb : b ∈ I.pi t := by
    intro i hi
    have hne : i ≠ n := fun he => hn (he ▸ hi)
    simpa [b, Function.update_of_ne hne] using ha i hi
  have he : b = a := Set.mem_singleton_iff.mp (hsub hb)
  have hc := congrFun he n
  have hd : !(a n) = a n := by simpa [b] using hc
  cases hval : a n <;> simp [hval] at hd

theorem OMA.solution : type_of% @OMA.S_mo_368601.main := by
  refine ⟨?_, ?_⟩
  · intro x
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, ⟨Homeomorph.Set.univ Cantor⟩⟩
  · intro X _ _ hX
    constructor
    · intro x V hV hx
      obtain ⟨U, hU, hUx, ⟨e⟩⟩ := hX x
      let p : U := ⟨x, hUx⟩
      let f : Cantor → X := fun y => (e.symm y).val
      have hf : Continuous f := continuous_subtype_val.comp e.symm.continuous
      have hfo : IsOpenMap f := hU.isOpenMap_subtype_val.comp e.symm.isOpenMap
      have hp : f (e p) = x := by simp [f, p]
      obtain ⟨K, hKmem, hKV, hKO, hKC⟩ := oma_cantor_compact_open (e p) (f ⁻¹' V)
        (hV.preimage hf) (by change f (e p) ∈ V; rwa [hp])
      refine ⟨f '' K, ⟨e p, hKmem, hp⟩, ?_, hfo _ hKO, hKC.image hf⟩
      rintro y ⟨z, hz, rfl⟩
      exact hKV hz
    · intro x hx
      obtain ⟨U, _, hUx, ⟨e⟩⟩ := hX x
      let p : U := ⟨x, hUx⟩
      let f : Cantor → X := fun y => (e.symm y).val
      have hf : Continuous f := continuous_subtype_val.comp e.symm.continuous
      have hEq : f ⁻¹' ({x} : Set X) = {e p} := by
        ext y
        change (e.symm y).val = x ↔ y = e p
        constructor
        · intro hy
          have h : e.symm y = p := Subtype.ext hy
          simpa using congrArg e h
        · rintro rfl
          simp [p]
      exact oma_cantor_singleton (e p) (hEq ▸ hx.preimage hf)
