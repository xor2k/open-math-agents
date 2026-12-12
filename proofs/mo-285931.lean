import OMAStatements.S_mo_285931

theorem OMA.solution : type_of% @OMA.S_mo_285931.main := by
  classical
  intro α
  constructor
  · intro hfin s hs
    refine ⟨fun e => ?_⟩
    have hinj : Function.Injective (fun x : α => (e x : α)) :=
      Subtype.val_injective.comp e.injective
    have hsurj : Function.Surjective (fun x : α => (e x : α)) :=
      Finite.injective_iff_surjective.mp hinj
    obtain ⟨a, _, ha⟩ := Set.exists_of_ssubset hs
    obtain ⟨x, hx⟩ := hsurj a
    exact ha (hx ▸ (e x).2)
  · intro h
    by_contra hfin
    have hinf : Infinite α := not_finite_iff_infinite.mp hfin
    let f := Infinite.natEmbedding α
    let s : Set α := ({f 0} : Set α)ᶜ
    have hs : s ⊂ Set.univ := Set.compl_ssubset_univ.mpr ⟨f 0, Set.mem_singleton (f 0)⟩
    have hempty := h s hs
    let toFun : α → s := fun a =>
      if ha : a ∈ Set.range f then
        ⟨f (Classical.choose ha + 1), by
          simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact f.injective.ne (Nat.succ_ne_zero _)⟩
      else
        ⟨a, by
          simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact fun heq => ha ⟨0, heq.symm⟩⟩
    let invFun : s → α := fun b =>
      if hb : (b : α) ∈ Set.range f then
        f (Classical.choose hb - 1)
      else
        (b : α)
    have hleft : Function.LeftInverse invFun toFun := by
      intro a
      dsimp [toFun, invFun]
      by_cases ha : a ∈ Set.range f
      · rw [dif_pos ha]
        have h1 : f (Classical.choose ha + 1) ∈ Set.range f := ⟨_, rfl⟩
        rw [dif_pos h1]
        have h2 := Classical.choose_spec h1
        have h3 := f.injective h2
        rw [h3, Nat.add_sub_cancel]
        exact Classical.choose_spec ha
      · rw [dif_neg ha, dif_neg ha]
    have hright : Function.RightInverse invFun toFun := by
      intro ⟨b, hb⟩
      dsimp [toFun, invFun]
      by_cases hbr : b ∈ Set.range f
      · rw [dif_pos hbr]
        have h1 : f (Classical.choose hbr - 1) ∈ Set.range f := ⟨_, rfl⟩
        rw [dif_pos h1]
        ext
        dsimp
        have h2 := f.injective (Classical.choose_spec h1)
        rw [h2]
        have hne : Classical.choose hbr ≠ 0 := by
          intro hz
          apply hb
          simpa [hz] using (Classical.choose_spec hbr).symm
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
        exact Classical.choose_spec hbr
      · rw [dif_neg hbr, dif_neg hbr]
    exact hempty.false ⟨toFun, invFun, hleft, hright⟩
