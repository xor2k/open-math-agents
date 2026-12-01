import OMAStatements.S_mo_480756

open CategoryTheory Limits OMA.S_mo_480756

theorem OMA.solution : type_of% @OMA.S_mo_480756.main := by
  constructor
  · intro C _ A B D E p q f g w
    constructor
    · intro h T b
      constructor
      · intro a a' ha
        exact Subtype.ext (h.hom_ext (congrArg Subtype.val ha)
          (a.property.trans a'.property.symm))
      · intro a
        obtain ⟨l, hlp, hlq⟩ := h.exists_lift a.val b a.property
        exact ⟨⟨l, hlq⟩, Subtype.ext hlp⟩
    · intro h
      apply IsPullback.of_isLimit' w
      apply PullbackCone.isLimitAux' w.cone
      intro s
      let a := ((h s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose
      have ha : fiberMap w s.snd a = ⟨s.fst, s.condition⟩ :=
        ((h s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose_spec
      refine ⟨a.val, congrArg Subtype.val ha, a.property, ?_⟩
      intro m hmp hmq
      have hm : fiberMap w s.snd ⟨m, hmq⟩ = ⟨s.fst, s.condition⟩ := Subtype.ext hmp
      exact congrArg Subtype.val ((h s.pt s.snd).1 (hm.trans ha.symm))
  · refine ⟨⟨rfl⟩, ?_, ?_⟩
    · intro b
      constructor
      · intro a a' _
        apply Subtype.ext
        apply TopCat.ext
        intro x
        exact ConcreteCategory.congr_hom (a.property.trans a'.property.symm) x
      · intro a
        let l : TopCat.of PUnit ⟶ discreteBool :=
          @TopCat.ofHom PUnit Bool inferInstance ⊥ ⟨fun _ => b PUnit.unit, continuous_const⟩
        have hl : l ≫ refineTopology = b := by
          apply TopCat.ext
          intro x
          cases x
          rfl
        exact ⟨⟨l, hl⟩, Subtype.ext (hl.trans (by simpa only [Category.comp_id] using
          a.property.symm))⟩
    · intro h
      obtain ⟨l, hl, _⟩ := h.exists_lift (𝟙 indiscreteBool) (𝟙 indiscreteBool) rfl
      have hl_id : (l : Bool → Bool) = id :=
        funext (ConcreteCategory.congr_hom hl)
      have hc := l.hom.continuous
      change @Continuous Bool Bool ⊤ ⊥ (l : Bool → Bool) at hc
      rw [hl_id] at hc
      have hopen : @IsOpen Bool ⊤ {true} :=
        IsOpen.mono (t₂ := ⊥) trivial (continuous_id_iff_le.mp hc)
      rcases (TopologicalSpace.isOpen_top_iff {true}).mp hopen with hempty | huniv
      · have hmem : true ∈ ({true} : Set Bool) := Set.mem_singleton _
        simp [hempty] at hmem
      · have hmem : false ∈ ({true} : Set Bool) := huniv.symm ▸ Set.mem_univ false
        simp at hmem
