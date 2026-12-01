import OMAStatements.S_mo_423870

open CategoryTheory CategoryTheory.Limits OMA.S_mo_423870

theorem OMA.solution : type_of% @OMA.S_mo_423870.main := by
  intro C _ _ F B out
  constructor
  · intro final D step hincl
    obtain ⟨r, hr, unique⟩ := final D.total step
    obtain ⟨_, _, uniqueEnd⟩ := final B out
    have hcomp : out ≫ F.map (D.incl ≫ r) = (D.incl ≫ r) ≫ out := by
      rw [F.map_comp, ← Category.assoc, hincl, Category.assoc, hr, Category.assoc]
    have hretract : D.incl ≫ r = 𝟙 B :=
      (uniqueEnd _ hcomp).trans (uniqueEnd _ (by simp)).symm
    exact ⟨⟨r, hretract⟩, hr, fun t ht => Subtype.ext (unique t.val ht)⟩
  · intro coterm A s
    let D : CoFamily B := ⟨B ⨿ A, coprod.inl⟩
    let step : B ⨿ A ⟶ F.obj (B ⨿ A) :=
      coprod.desc (out ≫ F.map coprod.inl) (s ≫ F.map coprod.inr)
    have hinl : coprod.inl ≫ step = out ≫ F.map coprod.inl :=
      coprod.inl_desc _ _
    have hinr : coprod.inr ≫ step = s ≫ F.map coprod.inr :=
      coprod.inr_desc _ _
    obtain ⟨t, ht, unique⟩ := coterm D step hinl.symm
    refine ⟨coprod.inr ≫ t.val, ?_, ?_⟩
    · change s ≫ F.map (coprod.inr ≫ t.val) = _
      rw [F.map_comp, ← Category.assoc, ← hinr, Category.assoc, ht, Category.assoc]
    · intro h hh
      let candidate : CoTerm D := ⟨coprod.desc (𝟙 B) h, coprod.inl_desc _ _⟩
      have hcandidate : step ≫ F.map candidate.val = candidate.val ≫ out := by
        change step ≫ F.map (coprod.desc (𝟙 B) h) = coprod.desc (𝟙 B) h ≫ out
        apply coprod.hom_ext
        · rw [← Category.assoc, hinl, Category.assoc, ← F.map_comp, coprod.inl_desc,
            ← Category.assoc, coprod.inl_desc]
          simp
        · rw [← Category.assoc, hinr, Category.assoc, ← F.map_comp, coprod.inr_desc,
            ← Category.assoc, coprod.inr_desc, hh]
      have heq := congrArg Subtype.val (unique candidate hcandidate)
      change coprod.desc (𝟙 B) h = t.val at heq
      rw [← heq, coprod.inr_desc]
