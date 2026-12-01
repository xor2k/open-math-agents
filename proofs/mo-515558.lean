import OMAStatements.S_mo_515558

open OMA.S_mo_515558

theorem OMA.solution : type_of% @OMA.S_mo_515558.main := by
  intro S V a A p
  induction p with
  | refl t =>
      exact ⟨rfl, rfl, rfl, id⟩
  | step l r σ c b =>
      cases b <;> exact ⟨rfl, rfl, rfl, id⟩
  | chain p q hp hq =>
      obtain ⟨first_p, last_p, reverse_p, valid_p⟩ := hp
      obtain ⟨first_q, last_q, reverse_q, valid_q⟩ := hq
      refine ⟨first_q, last_p, ?_, ?_⟩
      · change Cert.chain (reverse (reverse p)) (reverse (reverse q)) = Cert.chain p q
        rw [reverse_p, reverse_q]
      · intro h
        obtain ⟨hp, hq, join⟩ := h
        refine ⟨valid_q hq, valid_p hp, ?_⟩
        exact last_q.trans (join.symm.trans first_p.symm)
