import OMAStatements.S_mo_364072
open OMA.S_mo_364072
open CategoryTheory CategoryTheory.Limits

universe u

noncomputable abbrev mo364072Diagram {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} (A : Sheaf J AddCommGrpCat.{u}) :
    SimplexCategory ⥤ Sheaf J AddCommGrpCat.{u} where
  obj n := ∏ᶜ fun _ : n ⟶ SimplexCategory.mk 1 => A
  map f := Pi.lift fun g => Pi.π _ (f ≫ g)
  map_id n := by
    apply Pi.hom_ext
    intro g
    simp
  map_comp f g := by
    apply Pi.hom_ext
    intro h
    simp [Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_364072.main := by
  classical
  intro C _ J A T x y hxy h
  let F := mo364072Diagram A
  let s : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 0 :=
    SimplexCategory.σ 0
  let d₀ : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 :=
    SimplexCategory.δ 0
  let d₁ : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 :=
    SimplexCategory.δ 1
  have hd : d₀ ≠ d₁ := by
    intro he
    have hh := congrArg (fun f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 =>
      f.toOrderHom 0) he
    revert hh
    decide
  have h₀ : d₀ ≫ s = 𝟙 _ := by
    apply Subsingleton.elim
  have h₁ : d₁ ≫ s = 𝟙 _ := by
    apply Subsingleton.elim
  have hs (g : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1) :
      s ≫ g ≠ 𝟙 _ := by
    intro hg
    apply hd
    calc
      d₀ = d₀ ≫ (s ≫ g) := by rw [hg, Category.comp_id]
      _ = g := by rw [← Category.assoc, h₀, Category.id_comp]
      _ = d₁ ≫ (s ≫ g) := by rw [← Category.assoc, h₁, Category.id_comp]
      _ = d₁ := by rw [hg, Category.comp_id]
  have hz : (𝟙 A : A ⟶ A) ≠ 0 := by
    intro he
    have hh (z : A.obj.obj (Opposite.op T)) :=
      congrArg (fun f : A ⟶ A => f.hom.app (Opposite.op T) z) he
    exact hxy ((by simpa using hh x : x = 0).trans (by simpa using (hh y).symm))
  let p : A ⟶ F.obj (SimplexCategory.mk 1) :=
    Pi.lift fun g => if g = 𝟙 _ then 𝟙 A else 0
  let q : A ⟶ F.obj (SimplexCategory.mk 1) :=
    Pi.lift fun _ => 0
  have hpq : p ≠ q := by
    intro he
    apply hz
    have hh := congrArg (fun f : A ⟶ F.obj (SimplexCategory.mk 1) =>
      f ≫ Pi.π (fun _ : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 1 => A)
        (𝟙 (SimplexCategory.mk 1))) he
    dsimp only [p, q] at hh
    rw [Pi.lift_π, Pi.lift_π, if_pos rfl] at hh
    exact hh
  have heq : p ≫ F.map s = q ≫ F.map s := by
    apply Pi.hom_ext
    intro g
    change (p ≫ Pi.lift (fun j => Pi.π _ (s ≫ j))) ≫ Pi.π _ g =
      (q ≫ Pi.lift (fun j => Pi.π _ (s ≫ j))) ≫ Pi.π _ g
    rw [Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π]
    dsimp only [p, q]
    simp only [Pi.lift_π, if_neg (hs g)]
  obtain ⟨B, ⟨e⟩⟩ := h.mem_essImage F
  apply hpq
  have hn := e.inv.naturality s
  change F.map s ≫ e.inv.app _ = e.inv.app _ ≫ 𝟙 B at hn
  have hn' : F.map s ≫ e.inv.app (SimplexCategory.mk 0) =
      e.inv.app (SimplexCategory.mk 1) :=
    hn.trans (Category.comp_id (e.inv.app (SimplexCategory.mk 1)))
  apply (cancel_mono (e.inv.app (SimplexCategory.mk 1))).mp
  calc
    p ≫ e.inv.app (SimplexCategory.mk 1) =
        (p ≫ F.map s) ≫ e.inv.app (SimplexCategory.mk 0) :=
      (congrArg (fun f => p ≫ f) hn').symm.trans (Category.assoc _ _ _).symm
    _ = (q ≫ F.map s) ≫ e.inv.app (SimplexCategory.mk 0) :=
      congrArg (fun f => f ≫ e.inv.app (SimplexCategory.mk 0)) heq
    _ = q ≫ e.inv.app (SimplexCategory.mk 1) :=
      (Category.assoc _ _ _).trans (congrArg (fun f => q ≫ f) hn')
