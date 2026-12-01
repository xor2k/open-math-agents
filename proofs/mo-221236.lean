import OMAStatements.S_mo_221236

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  apply lt_of_not_ge
  intro h
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (κ → ℕ)
  rw [← hcard] at h
  obtain ⟨e⟩ := (Cardinal.le_def s κ).mp h
  -- Assign each member of the family its own coordinate and exceed its value there.
  let g : κ → ℕ := Function.extend e (fun f => (f.val (e f)).succ) (fun _ => 0)
  obtain ⟨f, hf, hgf⟩ := hs g
  let a : s := ⟨f, hf⟩
  have hle : g (e a) ≤ f (e a) := hgf (e a)
  have hg : g (e a) = (f (e a)).succ := e.injective.extend_apply _ _ a
  exact Nat.not_succ_le_self _ (hg ▸ hle)
