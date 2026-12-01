import OMAStatements.S_mo_190603

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_190603.main := by
  classical
  intro C _ J G P act commute act_one act_mul act_map torsor localSections glue separated
  have restrict_comp {X Y Z : C} (f : Y ⟶ X) (r : Z ⟶ Y)
      (g : G.obj (Opposite.op X)) :
      G.map (r ≫ f).op g = G.map r.op (G.map f.op g) := by
    rw [op_comp, G.map_comp, GrpCat.comp_apply]
  have free (Y : C) (p : P.obj (Opposite.op Y)) :
      Function.Injective (act Y p) := by
    intro g h eq
    obtain ⟨k, _, unique⟩ := torsor Y p (act Y p h)
    exact (unique g eq).trans (unique h rfl).symm
  let translation (X : C) (g : G.obj (Opposite.op X)) :
      S_mo_190603.EquivariantPerm P G X act := by
    refine ⟨fun Y f => ⟨fun p => act Y p (G.map f.op g),
      fun p => act Y p (G.map f.op g)⁻¹, ?_, ?_⟩, ?_, ?_⟩
    · intro p
      simp only [act_mul, mul_inv_cancel, act_one]
    · intro p
      simp only [act_mul, inv_mul_cancel, act_one]
    · intro Y Z f r p
      change P.map r.op (act Y p (G.map f.op g)) =
        act Z (P.map r.op p) (G.map (r ≫ f).op g)
      rw [act_map, restrict_comp]
    · intro Y f p h
      change act Y (act Y p h) (G.map f.op g) =
        act Y (act Y p (G.map f.op g)) h
      rw [act_mul, act_mul, commute Y h]
  have translation_apply (X : C) (g : G.obj (Opposite.op X))
      (Y : C) (f : Y ⟶ X) (p : P.obj (Opposite.op Y)) :
      (translation X g).val Y f p = act Y p (G.map f.op g) := rfl
  have bijective (X : C) : Function.Bijective (translation X) := by
    obtain ⟨S, hS, points⟩ := localSections X
    constructor
    · intro g h eq
      let a (Z : C) (r : Z ⟶ X) (_ : S r) := G.map r.op g
      have compatible (Z W : C) (r : Z ⟶ X) (t : W ⟶ Z) (hr : S r)
          (ht : S (t ≫ r)) : G.map t.op (a Z r hr) = a W (t ≫ r) ht :=
        (restrict_comp r t g).symm
      obtain ⟨k, _, unique⟩ := glue X S hS a compatible
      refine (unique g (fun _ _ _ => rfl)).trans (unique h ?_).symm
      intro Z r hr
      obtain ⟨p⟩ := points Z r hr
      exact (free Z p (congrArg (fun F : S_mo_190603.EquivariantPerm P G X act =>
        F.val Z r p) eq)).symm
    · intro F
      -- At a local section, equivariance and commutativity determine the translation everywhere.
      have localTranslation (Z : C) (r : Z ⟶ X) (hr : S r) :
          ∃ a : G.obj (Opposite.op Z), ∀ p, act Z p a = F.val Z r p := by
        obtain ⟨p₀⟩ := points Z r hr
        obtain ⟨a, ha, _⟩ := torsor Z p₀ (F.val Z r p₀)
        refine ⟨a, fun p => ?_⟩
        obtain ⟨b, hb, _⟩ := torsor Z p₀ p
        rw [← hb, act_mul, commute Z b a, ← act_mul, ha, F.property.2 Z r p₀ b]
      choose a ha using localTranslation
      have compatible (Z W : C) (r : Z ⟶ X) (t : W ⟶ Z) (hr : S r)
          (ht : S (t ≫ r)) : G.map t.op (a Z r hr) = a W (t ≫ r) ht := by
        obtain ⟨p⟩ := points Z r hr
        apply free W (P.map t.op p)
        rw [← act_map, ha, F.property.1, ha]
      obtain ⟨g, hg, _⟩ := glue X S hS a compatible
      refine ⟨g, Subtype.ext (funext fun Y => funext fun f => Equiv.ext fun p => ?_)⟩
      change act Y p (G.map f.op g) = F.val Y f p
      -- Compare on the pullback of the covering sieve along each arrow to X.
      apply separated Y (S.pullback f) (J.pullback_stable f hS)
      intro Z r hr
      change S (r ≫ f) at hr
      rw [act_map, ← restrict_comp, hg Z (r ≫ f) hr, ha, F.property.1]
  refine ⟨fun X => Equiv.ofBijective (translation X) (bijective X), ?_⟩
  intro X Y r Z f g h p
  refine ⟨rfl, ?_, ?_⟩
  · simp only [Equiv.ofBijective_apply, translation_apply, restrict_comp]
  · simp only [Equiv.ofBijective_apply, translation_apply, map_mul, act_mul]
    rw [commute Z (G.map (f ≫ r).op h)]
