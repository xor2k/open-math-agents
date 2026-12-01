import OMAStatements.S_mo_509886

/-!
Proof that every sifted diagram into a finite direct category admits a colimit.
-/

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  intro C _ _ _ rank hrank hendo J _ _ F
  have hJ : Nonempty J := IsSifted.nonempty
  let S : Set ℕ := Set.range (fun j : J => rank (F.obj j))
  have hS_ne : S.Nonempty := ⟨rank (F.obj hJ.some), hJ.some, rfl⟩
  have hS_fin : S.Finite := (Set.finite_range rank).subset (by rintro _ ⟨j, rfl⟩; exact ⟨F.obj j, rfl⟩)
  let T : Finset ℕ := hS_fin.toFinset
  have hT_ne : T.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, rank (F.obj j₀) = T.max' hT_ne := by
    have hmem := hS_fin.mem_toFinset.mp (Finset.max'_mem T hT_ne)
    exact hmem
  have hmax : ∀ j : J, rank (F.obj j) ≤ rank (F.obj j₀) := by
    intro j
    rw [hj₀]
    exact Finset.le_max' T _ (hS_fin.mem_toFinset.mpr ⟨j, rfl⟩)
  let X₀ : C := F.obj j₀
  have hobj : ∀ {k : J}, (j₀ ⟶ k) → F.obj k = X₀ := by
    intro k u
    by_contra hne
    have hlt := hrank (F.map u) (Ne.symm hne)
    have hle := hmax k
    omega
  have hhom : ∀ {A B : C} (hA : A = X₀) (hB : B = X₀) (g : A ⟶ B),
      g ≫ eqToHom hB = eqToHom hA := by
    rintro A B rfl rfl g
    simpa using hendo X₀ g
  have hmap_from_j0 : ∀ {k : J} (u : j₀ ⟶ k), F.map u = eqToHom (hobj u).symm := by
    intro k u
    have hk := hobj u
    have h1 : F.map u ≫ eqToHom hk = 𝟙 X₀ := by
      simpa using hhom rfl hk (F.map u)
    calc F.map u
      _ = F.map u ≫ 𝟙 (F.obj k) := (Category.comp_id _).symm
      _ = F.map u ≫ (eqToHom hk ≫ eqToHom hk.symm) := by simp
      _ = (F.map u ≫ eqToHom hk) ≫ eqToHom hk.symm := (Category.assoc _ _ _).symm
      _ = 𝟙 X₀ ≫ eqToHom hk.symm := by rw [h1]
      _ = eqToHom hk.symm := Category.id_comp _
  have hconn : ∀ j : J, IsConnected (StructuredArrow (j₀, j) (Functor.diag J)) :=
    fun j => Functor.Final.out (j₀, j)
  let φ (j : J) (s : StructuredArrow (j₀, j) (Functor.diag J)) : F.obj j ⟶ X₀ :=
    F.map s.hom.2 ≫ eqToHom (hobj s.hom.1)
  have hφ_const : ∀ (j : J) (s₁ s₂ : StructuredArrow (j₀, j) (Functor.diag J)),
      φ j s₁ = φ j s₂ := by
    intro j s₁ s₂
    have := hconn j
    refine constant_of_preserves_morphisms (φ j) ?_ s₁ s₂
    intro s₁ s₂ m
    have hm2 : s₁.hom.2 ≫ m.right = s₂.hom.2 := congr_arg Prod.snd m.w
    dsimp only [φ]
    rw [← hm2, F.map_comp, Category.assoc, hhom (hobj s₁.hom.1) (hobj s₂.hom.1) (F.map m.right)]
  let ι_app (j : J) : F.obj j ⟶ X₀ := φ j (Classical.arbitrary _)
  have hι_eq : ∀ (j : J) (s : StructuredArrow (j₀, j) (Functor.diag J)), ι_app j = φ j s :=
    fun j s => hφ_const j _ s
  let c : Cocone F :=
    { pt := X₀
      ι :=
        { app := ι_app
          naturality := by
            intro j j' f
            dsimp
            rw [Category.comp_id]
            let s' : StructuredArrow (j₀, j') (Functor.diag J) := Classical.arbitrary _
            let s : StructuredArrow (j₀, j) (Functor.diag J) :=
              StructuredArrow.mk (Y := s'.right) (show (j₀, j) ⟶ (Functor.diag J).obj s'.right from
                (s'.hom.1, f ≫ s'.hom.2))
            rw [hι_eq j s, hι_eq j' s']
            dsimp only [φ, s]
            simp only [StructuredArrow.mk_hom_eq_self]
            rw [F.map_comp, Category.assoc] } }
  refine HasColimit.mk ⟨c, ?_⟩
  refine
    { desc := fun t => t.ι.app j₀
      fac := fun t j => ?_
      uniq := fun t m hm => ?_ }
  · let s : StructuredArrow (j₀, j) (Functor.diag J) := Classical.arbitrary _
    have hι : c.ι.app j = φ j s := hι_eq j s
    dsimp only [φ] at hι
    have hk := hobj s.hom.1
    have htu : F.map s.hom.1 ≫ t.ι.app s.right = t.ι.app j₀ := t.w s.hom.1
    rw [hmap_from_j0 s.hom.1] at htu
    have htk : eqToHom hk ≫ t.ι.app j₀ = t.ι.app s.right := by
      rw [← htu, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hι, Category.assoc, htk]
    exact t.w s.hom.2
  · have h0 := hm j₀
    have hid : c.ι.app j₀ = 𝟙 X₀ := hendo X₀ (c.ι.app j₀)
    rw [hid, Category.id_comp] at h0
    exact h0
