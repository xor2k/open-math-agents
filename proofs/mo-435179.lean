import OMAStatements.S_mo_435179

/-- The maximality condition is equivalent to being fixed by implication from each
`aᶜ ⊔ aᶜᶜ`, since implication from a finite meet is iterated implication. -/
theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  constructor
  · intro hw a
    rw [← sup_himp_distrib]
    have hfix : ((aᶜ ⊔ aᶜᶜ) ⇨ w) = w := by
      refine hw _ le_himp ⟨[aᶜ], ?_, ?_⟩
      · intro u hu
        rw [List.mem_singleton.mp hu]
        exact compl_compl_compl a
      · simp only [List.foldr_cons, List.foldr_nil, inf_top_eq, himp_inf_self]
    exact hfix.le
  · intro hw v hwv h
    obtain ⟨us, hreg, heq⟩ := h
    have hfix (ds : List L) (hregular : ∀ u ∈ ds, uᶜᶜ = u) :
        (ds.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ⇨ w) ≤ w := by
      induction ds with
      | nil => simp
      | cons u ds ih =>
        have hu := hregular u List.mem_cons_self
        have hhead : ((u ⊔ uᶜ) ⇨ w) ≤ w := by
          simpa only [hu, sup_himp_distrib, inf_comm] using hw u
        have htail := ih (fun t ht => hregular t (List.mem_cons_of_mem _ ht))
        rw [List.foldr_cons, ← himp_himp]
        exact (himp_le_himp_left htail).trans hhead
    exact le_antisymm ((le_himp_iff.mpr (heq.le.trans inf_le_left)).trans (hfix us hreg)) hwv
