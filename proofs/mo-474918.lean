import OMAStatements.S_mo_474918

open OMA.S_mo_474918
open CategoryTheory HomotopicalAlgebra Limits

section
variable {C : Type 1} [Category.{0} C]

lemma hext {S : C ⥤ C} {X Y : PreSp S} {a b : PreSpHom X Y} (h : a.f = b.f) : a = b := by
  cases a; cases b; cases h; rfl

/-- Evaluation at level n. -/
def ev (S : C ⥤ C) (n : ℕ) : PreSp S ⥤ C where
  obj X := X.X n
  map a := PreSpHom.f a n
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The structure map as a natural transformation. -/
def strN (S : C ⥤ C) (n : ℕ) : ev S n ⋙ S ⟶ ev S (n + 1) where
  app X := X.str n
  naturality _ _ a := PreSpHom.comm a n

/-- A functor to arrows from a natural transformation. -/
def toArr {D : Type 1} [Category.{0} D] {F G : D ⥤ C} (t : F ⟶ G) : D ⥤ Arrow C where
  obj X := Arrow.mk (t.app X)
  map a := Arrow.homMk (F.map a) (G.map a) (t.naturality a)
  map_id X := by ext <;> simp
  map_comp a b := by ext <;> simp

variable {W1 W2 : MorphismProperty C} (F : W1.FunctorialFactorizationData W2)

/-- Factor a natural transformation: the middle functor with its two maps. -/
def mid {D : Type 1} [Category.{0} D] {A B : D ⥤ C} (t : A ⟶ B) : D ⥤ C := toArr t ⋙ F.Z

def midI {D : Type 1} [Category.{0} D] {A B : D ⥤ C} (t : A ⟶ B) : A ⟶ mid F t where
  app X := F.i.app (Arrow.mk (t.app X))
  naturality X Y a := F.i.naturality ((toArr t).map a)

def midP {D : Type 1} [Category.{0} D] {A B : D ⥤ C} (t : A ⟶ B) : mid F t ⟶ B where
  app X := F.p.app (Arrow.mk (t.app X))
  naturality X Y a := F.p.naturality ((toArr t).map a)

lemma mid_fac {D : Type 1} [Category.{0} D] {A B : D ⥤ C} (t : A ⟶ B) (X : D) :
    (midI F t).app X ≫ (midP F t).app X = t.app X := F.fac_app

/-- The levels of the replacement, together with the projections. -/
noncomputable def lev [HasInitial C] (S : C ⥤ C) :
    (n : ℕ) → Σ A : PreSp S ⥤ C, (A ⟶ ev S n)
  | 0 => ⟨mid F (⟨fun X => initial.to _, fun _ _ _ => initial.hom_ext _ _⟩ :
      (Functor.const _).obj (⊥_ C) ⟶ ev S 0), midP F _⟩
  | n + 1 => ⟨mid F (Functor.whiskerRight (lev S n).2 S ≫ strN S n), midP F _⟩

noncomputable def levStr [HasInitial C] (S : C ⥤ C) (n : ℕ) :
    (lev F S n).1 ⋙ S ⟶ (lev F S (n + 1)).1 :=
  midI F (Functor.whiskerRight (lev F S n).2 S ≫ strN S n)

lemma levStr_fac [HasInitial C] (S : C ⥤ C) (n : ℕ) (X : PreSp S) :
    (levStr F S n).app X ≫ (lev F S (n + 1)).2.app X = S.map ((lev F S n).2.app X) ≫ X.str n :=
  mid_fac F (Functor.whiskerRight (lev F S n).2 S ≫ strN S n) X

lemma lev_p [HasInitial C] (S : C ⥤ C) (n : ℕ) (X : PreSp S) : W2 ((lev F S n).2.app X) := by
  cases n <;> exact F.hp _

lemma levStr_i [HasInitial C] (S : C ⥤ C) (n : ℕ) (X : PreSp S) : W1 ((levStr F S n).app X) :=
  F.hi _

/-- The replacement functor on prespectra. -/
noncomputable def QQ [HasInitial C] (S : C ⥤ C) : PreSp S ⥤ PreSp S where
  obj X := { X := fun n => (lev F S n).1.obj X, str := fun n => (levStr F S n).app X }
  map a := { f := fun n => (lev F S n).1.map a, comm := fun n => (levStr F S n).naturality a }
  map_id X := by apply hext; funext n; exact (lev F S n).1.map_id X
  map_comp a b := by apply hext; funext n; exact (lev F S n).1.map_comp a b

noncomputable def qq [HasInitial C] (S : C ⥤ C) : QQ F S ⟶ 𝟭 _ where
  app X := { f := fun n => (lev F S n).2.app X, comm := fun n => (levStr_fac F S n X).symm }
  naturality X Y a := by
    apply hext; funext n; exact (lev F S n).2.naturality a

end

section
variable {C : Type 1} [Category.{0} C] [ModelCategory C] {S O : C ⥤ C} (adj : S ⊣ O)
  (F : (cofibrations C).FunctorialFactorizationData (trivialFibrations C))
  (hO : ∀ (X Y : C) (p : X ⟶ Y), trivialFibrations C p → weakEquivalences C (O.map p))
include hO

lemma QQ_cof (X : PreSp S) (hX : IsOmega adj X) : IsCofOmega adj ((QQ F S).obj X) := by
  have hp : ∀ n, trivialFibrations C ((lev F S n).2.app X) := fun n => lev_p F S n X
  refine ⟨⟨fun n => ?_, fun n => ?_⟩, ?_, fun n => levStr_i F S n X⟩
  · have : Fibration ((lev F S n).2.app X) := ⟨(hp n).1⟩
    have : IsFibrant ((ev S n).obj X) := hX.1 n
    change IsFibrant ((lev F S n).1.obj X)
    exact isFibrant_of_fibration ((lev F S n).2.app X)
  · have e : adj.homEquiv _ _ (((QQ F S).obj X).str n) ≫ O.map ((lev F S (n + 1)).2.app X) =
        (lev F S n).2.app X ≫ adj.homEquiv _ _ (X.str n) :=
      (adj.homEquiv_naturality_right ((levStr F S n).app X) ((lev F S (n + 1)).2.app X)).symm.trans
        ((congrArg _ (levStr_fac F S n X)).trans
          (adj.homEquiv_naturality_left ((lev F S n).2.app X) (X.str n)))
    have h3 : weakEquivalences C (adj.homEquiv _ _ (((QQ F S).obj X).str n) ≫
        O.map ((lev F S (n + 1)).2.app X)) := by
      rw [e]
      exact (weakEquivalences C).comp_mem _ _ (hp n).2 (hX.2 n)
    exact (weakEquivalences C).of_postcomp _ _ (hO _ _ _ (hp (n + 1))) h3
  · refine (isCofibrant_iff _).2 ⟨?_⟩
    have h : cofibrations C (F.i.app (Arrow.mk (initial.to (X.X 0)))) := F.hi _
    have e : initial.to (((QQ F S).obj X).X 0) = F.i.app (Arrow.mk (initial.to (X.X 0))) :=
      initial.hom_ext _ _
    exact (congrArg (fun m : (⊥_ C) ⟶ ((QQ F S).obj X).X 0 => cofibrations C m) e).mpr h

/-- The replacement functor from Omega spectra to cofibrant Omega spectra. -/
noncomputable def Qf : OmegaSp adj ⥤ CofOmegaSp adj :=
  (IsCofOmega adj).lift ((IsOmega adj).ι ⋙ QQ F S) (fun X => QQ_cof adj F hO _ X.2)

noncomputable def qf : Qf adj F hO ⋙ incl adj ⟶ 𝟭 _ where
  app X := ObjectProperty.homMk ((qq F S).app X.1)
  naturality X Y a := by
    apply ObjectProperty.hom_ext
    exact (qq F S).naturality a.hom

noncomputable def qf' : incl adj ⋙ Qf adj F hO ⟶ 𝟭 _ where
  app X := ObjectProperty.homMk ((qq F S).app X.1)
  naturality X Y a := by
    apply ObjectProperty.hom_ext
    exact (qq F S).naturality a.hom

end

lemma loc_aux {A B : Type 1} [Category.{0} A] [Category.{0} B] {WA : MorphismProperty A}
    {WB : MorphismProperty B} (Φ : LocalizerMorphism WA WB) (Ψ : LocalizerMorphism WB WA)
    (ε : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 _) (ε' : Φ.functor ⋙ Ψ.functor ⟶ 𝟭 _)
    (h : ∀ X, WB (ε.app X)) (h' : ∀ X, WA (ε'.app X)) :
    ∃ e : WA.Localization ≌ WB.Localization, Nonempty (WA.Q ⋙ e.functor ≅ Φ.functor ⋙ WB.Q) := by
  have i1 : IsIso (Functor.whiskerRight ε WB.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun G => Localization.inverts WB.Q WB (ε.app G) (h G)
  have i2 : IsIso (Functor.whiskerRight ε' WA.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun G => Localization.inverts WA.Q WA (ε'.app G) (h' G)
  refine ⟨Localization.equivalence WA.Q WA WB.Q WB
      (Φ.functor ⋙ WB.Q) (Φ.localizedFunctor WA.Q WB.Q) (Ψ.functor ⋙ WA.Q)
      (Ψ.localizedFunctor WB.Q WA.Q)
      ?_ ?_, ⟨(CatCommSq.iso Φ.functor WA.Q WB.Q (Φ.localizedFunctor WA.Q WB.Q)).symm⟩⟩
  · exact Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (CatCommSq.iso Ψ.functor WB.Q WA.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        (asIso (Functor.whiskerRight ε' WA.Q)) ≪≫ Functor.leftUnitor _
  · exact Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (CatCommSq.iso Φ.functor WA.Q WB.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        (asIso (Functor.whiskerRight ε WB.Q)) ≪≫ Functor.leftUnitor _

lemma loc_eq {A B : Type 1} [Category.{0} A] [Category.{0} B] (WA : MorphismProperty A)
    (WB : MorphismProperty B) (i : A ⥤ B) (Q : B ⥤ A) (hi : WA ≤ WB.inverseImage i)
    (hQ : WB ≤ WA.inverseImage Q) (q : Q ⋙ i ⟶ 𝟭 _) (q' : i ⋙ Q ⟶ 𝟭 _)
    (h : ∀ X, WB (q.app X)) (h' : ∀ X, WA (q'.app X)) (J : Type) [Category.{0} J] :
    ∃ e : (WA.functorCategory J).Localization ≌ (WB.functorCategory J).Localization,
        Nonempty ((WA.functorCategory J).Q ⋙ e.functor ≅
          (Functor.whiskeringRight J _ _).obj i ⋙ (WB.functorCategory J).Q) :=
  loc_aux (WA := WA.functorCategory J) (WB := WB.functorCategory J)
    { functor := (Functor.whiskeringRight J _ _).obj i, map := fun _ _ f hf j => hi _ (hf j) }
    { functor := (Functor.whiskeringRight J _ _).obj Q, map := fun _ _ f hf j => hQ _ (hf j) }
    { app := fun G => { app := fun j => q.app (G.obj j), naturality := fun a b f => q.naturality _ }
      naturality := fun G H t => by ext j; exact q.naturality _ }
    { app := fun G => { app := fun j => q'.app (G.obj j), naturality := fun a b f => q'.naturality _ }
      naturality := fun G H t => by ext j; exact q'.naturality _ }
    (fun G j => h (G.obj j)) (fun G j => h' (G.obj j))

theorem OMA.solution : type_of% @OMA.S_mo_474918.main := by
  intro C _ _ _ S O adj hO
  let F := MorphismProperty.functorialFactorizationData (cofibrations C) (trivialFibrations C)
  have hq : ∀ X, levelwise (trivialFibrations C) ((IsOmega adj).ι.map ((qf adj F hO).app X)) :=
    fun X n => lev_p F S n X.1
  have hq' : ∀ X, levelwise (trivialFibrations C) ((IsCofOmega adj).ι.map ((qf' adj F hO).app X)) :=
    fun X n => lev_p F S n X.1
  refine ⟨⟨Qf adj F hO, qf adj F hO, qf' adj F hO, hq, hq'⟩, fun J _ => ?_⟩
  refine loc_eq (WC adj) (WO adj) (incl adj) (Qf adj F hO) (fun _ _ f hf => hf) ?_
    (qf adj F hO) (qf' adj F hO) (fun X n => (hq X n).2) (fun X n => (hq' X n).2) J
  intro X Y f hf n
  have hn : (lev F S n).1.map f.hom ≫ (lev F S n).2.app Y.1 =
      (lev F S n).2.app X.1 ≫ PreSpHom.f f.hom n := (lev F S n).2.naturality f.hom
  have h3 : weakEquivalences C ((lev F S n).1.map f.hom ≫ (lev F S n).2.app Y.1) := by
    rw [hn]
    exact (weakEquivalences C).comp_mem _ _ (lev_p F S n X.1).2 (hf n)
  exact (weakEquivalences C).of_postcomp _ _ (lev_p F S n Y.1).2 h3
