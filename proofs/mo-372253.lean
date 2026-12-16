import OMAStatements.S_mo_372253

namespace OMA.S_mo_372253_Proof

open CategoryTheory SimplicialCategory Opposite MonoidalCategory CartesianMonoidalCategory
  Limits Simplicial OMA.S_mo_372253

private lemma homotopic_comp {I : Type*} [SmallCategory I]
    {P F₁ F₂ : I ⥤ SSet} {f g : P ⟶ F₁}
    (h : Homotopic f g) (φ : F₁ ⟶ F₂) :
    Homotopic (f ≫ φ) (g ≫ φ) := by
  rcases h with ⟨H, hH⟩
  refine ⟨H ≫ φ, fun i => ?_⟩
  rcases hH i with ⟨h0, h1⟩
  constructor
  · simp [← Category.assoc, h0]
  · simp [← Category.assoc, h1]

private lemma comparison_comp {I : Type*} [SmallCategory I]
    {F₁ F₂ : I ⥤ SSet} (c₁ : Cone F₁) (c₂ : Cone F₂)
    (α : F₁ ⟶ F₂) (p : c₁.pt ⟶ c₂.pt)
    (hp : ∀ i, c₁.π.app i ≫ α.app i = p ≫ c₂.π.app i)
    {K : SSet} (u : K ⟶ c₁.pt) :
    comparison c₁ u ≫ α = comparison c₂ (u ≫ p) := by
  ext i
  simp [comparison, Category.assoc, hp i]

private lemma spaceLimit_of_iso {I : Type*} [SmallCategory I]
    {F₁ F₂ : I ⥤ SSet} (c₁ : Cone F₁) (c₂ : Cone F₂)
    (α : F₁ ≅ F₂) (p : c₁.pt ≅ c₂.pt)
    (hp : ∀ i, c₁.π.app i ≫ α.hom.app i = p.hom ≫ c₂.π.app i)
    (hc₁ : SpaceLimit c₁) : SpaceLimit c₂ := by
  have hp_inv : ∀ i, c₂.π.app i ≫ α.inv.app i = p.inv ≫ c₁.π.app i := by
    intro i
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hp i, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  intro K
  obtain ⟨hExist, hUniq⟩ := hc₁ K
  refine ⟨fun t => ?_, fun u v huv => ?_⟩
  · obtain ⟨u, hu⟩ := hExist (t ≫ α.inv)
    refine ⟨u ≫ p.hom, ?_⟩
    have hcomp := homotopic_comp hu α.hom
    rw [comparison_comp c₁ c₂ α.hom p.hom hp u, Category.assoc, α.inv_hom_id, Category.comp_id] at hcomp
    exact hcomp
  · have hcomp := homotopic_comp huv α.inv
    rw [comparison_comp c₂ c₁ α.inv p.inv hp_inv u,
      comparison_comp c₂ c₁ α.inv p.inv hp_inv v] at hcomp
    obtain ⟨h, h0, h1⟩ := hUniq (u ≫ p.inv) (v ≫ p.inv) hcomp
    refine ⟨h ≫ p.hom, ?_, ?_⟩
    · rw [← Category.assoc, h0, Category.assoc, p.inv_hom_id, Category.comp_id]
    · rw [← Category.assoc, h1, Category.assoc, p.inv_hom_id, Category.comp_id]

end OMA.S_mo_372253_Proof

open CategoryTheory SimplicialCategory Opposite MonoidalCategory CartesianMonoidalCategory
  Limits Simplicial OMA.S_mo_372253

theorem OMA.solution : type_of% @OMA.S_mo_372253.main := by
  intro I _ C _ _ _ _ _ A curry J _ F U c hc T
  obtain ⟨e⟩ := curry T
  have h1 := hc ((dual A).obj (op T))
  let α : (U ⋙ F).op ⋙ (sHomFunctor C).flip.obj ((dual A).obj (op T)) ≅
      (U.op ⋙ F.op ⋙ dual A) ⋙ (sHomFunctor C).obj (op T) :=
    NatIso.ofComponents (fun i => e.app (op (F.obj (U.obj (unop i))))) (fun f => by
      exact e.hom.naturality (F.map (U.map f.unop)).op)
  let p : (((sHomFunctor C).flip.obj ((dual A).obj (op T))).mapCone (F.mapCocone c).op).pt ≅
      (((sHomFunctor C).obj (op T)).mapCone ((F.op ⋙ dual A).mapCone c.op)).pt :=
    e.app (op (F.obj c.pt))
  exact OMA.S_mo_372253_Proof.spaceLimit_of_iso _ _ α p (fun i => by
    exact e.hom.naturality (F.map (c.ι.app (unop i))).op) h1
