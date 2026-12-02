import OMAStatements.S_mo_454078

theorem OMA.solution : type_of% @OMA.S_mo_454078.main := by
  classical
  intro G H _ _ ι _ S0 hgen v _ hproper hlocal C
  -- Each realized tuple supplies a nonidentity element killed by every map realizing it.
  have witnesses : ∀ T : ι → H, ∃ g : G, ∀ (n : ℕ) (α : H ≃* H),
      (fun i => α (v n (S0 i))) = T → g ≠ 1 ∧ v n g = 1 := by
    intro T
    by_cases hT : ∃ (m : ℕ) (β : H ≃* H), (fun i => β (v m (S0 i))) = T
    · obtain ⟨m, β, hm⟩ := hT
      obtain ⟨g, hg, hne⟩ : ∃ g ∈ (v m).ker, g ≠ 1 := by
        by_contra! h
        exact hproper m ((v m).ker_eq_bot_iff.mp ((Subgroup.eq_bot_iff_forall (v m).ker).mpr h))
      refine ⟨g, fun n α hn => ⟨hne, α.injective ?_⟩⟩
      have heq : α.toMonoidHom.comp (v n) = β.toMonoidHom.comp (v m) := by
        apply MonoidHom.eq_of_eqOn_dense hgen
        rintro _ ⟨i, rfl⟩
        exact congrFun (hn.trans hm.symm) i
      calc
        α (v n g) = β (v m g) := DFunLike.congr_fun heq g
        _ = α 1 := by simp [MonoidHom.mem_ker.mp hg]
    · exact ⟨1, fun n α hn => (hT ⟨n, α, hn⟩).elim⟩
  choose g hg using witnesses
  obtain ⟨N, hN⟩ := hlocal (insert 1 (C.image g))
  refine ⟨N, fun α T hT heq => ?_⟩
  obtain ⟨hne, hmap⟩ := hg T N α heq
  apply hne
  exact hN N le_rfl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hT))
    (Finset.mem_insert_self 1 _) (hmap.trans (map_one (v N)).symm)
