import OMAStatements.S_mo_263006

open OMA.S_mo_263006

lemma identity_block_coordinates (b : Module.Basis (Fin 8) ℝ Oct)
    {i j : Fin 8} (hij : i ≠ j) {a : ℝ}
    (h : block (LinearEquiv.refl ℝ Oct) a (b i) (b j)) :
    Real.cos a = 1 ∧ Real.sin a = 0 := by
  have hi := congrArg (fun z : Oct => b.repr z i) h.1
  have hj := congrArg (fun z : Oct => b.repr z j) h.1
  constructor
  · simpa [hij, Ne.symm hij, Finsupp.single_apply] using hi.symm
  · simpa [hij, Ne.symm hij, Finsupp.single_apply] using hj.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263006.main) := by
  intro h
  have ha : IsAut (LinearEquiv.refl ℝ Oct) := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨b, p, q, r, _, _, _, _, _, _, _, hs, _, hp, hq, hr⟩ :=
    h (LinearEquiv.refl ℝ Oct) ha
  obtain ⟨hpc, hps⟩ := identity_block_coordinates b (i := 2) (j := 3) (by decide) hp
  obtain ⟨hqc, hqs⟩ := identity_block_coordinates b (i := 4) (j := 5) (by decide) hq
  obtain ⟨hrc, hrs⟩ := identity_block_coordinates b (i := 6) (j := 7) (by decide) hr
  have hc : Real.cos (p + q + r) = 1 := by
    simp [Real.cos_add, Real.sin_add, hpc, hps, hqc, hqs, hrc, hrs]
  rw [hs, Real.cos_pi] at hc
  norm_num at hc
