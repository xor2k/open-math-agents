import OMAStatements.S_mo_466754

open CategoryTheory CategoryTheory.Limits OMA.S_mo_466754 Opposite

noncomputable section
namespace ArrowExample

universe u

abbrev I := (ULift.{u} Bool)ᵒᵖ
abbrev D := I.{u} ⥤ Type u
def s : I.{u} := op ⊤
def t : I.{u} := op ⊥

def toT (i : I.{u}) : i ⟶ t := (homOfLE (show (⊥ : ULift.{u} Bool) ≤ i.unop from bot_le)).op

lemma emptyTS (h : t.{u} ⟶ s) : False := by
  have e : (⊤ : ULift.{u} Bool) ≤ ⊥ := leOfHom h.unop
  exact top_ne_bot (le_bot_iff.mp e)

lemma topos : IsElementaryTopos D.{u} := by
  exact ⟨inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩

def T : D.{u} ⥤ D.{u} :=
  (evaluation I (Type u)).obj t ⋙ Functor.const I

lemma leftAdj : T.{u}.IsLeftAdjoint := by
  let : (Functor.const I.{u} : Type u ⥤ D).IsLeftAdjoint :=
    hasLimitsOfShape_iff_isLeftAdjoint_const.mp inferInstance
  unfold T
  infer_instance

abbrev K (i : I.{u}) := (i ⟶ s) → Bool

def J : D.{u} ⥤ D.{u} where
  obj X :=
    { obj := fun i => K i × X.obj t
      map := fun f => TypeCat.ofHom fun p => (fun h => p.1 (f ≫ h), p.2)
      map_id := by
        intro i
        ext p
        all_goals simp
      map_comp := by
        intro i j k f g
        ext p
        all_goals simp [Category.assoc] }
  map f :=
    { app := fun i => TypeCat.ofHom fun p => (p.1, f.app t p.2)
      naturality := by intros; rfl }
  map_id := by intros; rfl
  map_comp := by intros; rfl

def proj (X : D.{u}) : J.obj X ⟶ T.obj X where
  app _ := TypeCat.ofHom Prod.snd
  naturality := by intros; rfl

def sec (X : D.{u}) (b : Bool) : T.obj X ⟶ J.obj X where
  app _ := TypeCat.ofHom fun x => (fun _ => b, x)
  naturality := by intros; rfl

lemma nat {X Y : D.{u}} (f : X ⟶ Y) {i j : I} (a : i ⟶ j) (x : X.obj i) :
    f.app j (X.map a x) = Y.map a (f.app i x) :=
  ConcreteCategory.congr_hom (f.naturality a) x

lemma factor {X Y : D.{u}} (f : J.obj X ⟶ T.obj Y) :
    proj X ≫ sec X false ≫ f = f := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro p
  let q : (J.obj X).obj i := (fun _ => false, p.2)
  change f.app i q = f.app i p
  have eq : (J.obj X).map (toT i) q = (J.obj X).map (toT i) p := by
    apply Prod.ext
    · funext h
      exact (emptyTS h).elim
    · rfl
  exact (nat f (toT i) q).symm.trans
    ((congrArg (fun z => f.app t z) eq).trans (nat f (toT i) p))

def M : RelativeMonad J.{u} T where
  unit := proj
  extend := fun {X _} f => sec X false ≫ f
  extend_unit := by intro X; rfl
  unit_extend := factor
  extend_comp := by intros; simp only [Category.assoc]
  map_eq := by intros; rfl

lemma uniqueMap {X Y : D.{u}} (h : ∀ i, Subsingleton (Y.obj i)) (f g : X ⟶ Y) :
    f = g := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  exact (h i).elim _ _

def subAlg (X : D.{u}) (h : ∀ i, Subsingleton (X.obj i)) : M.Algebra where
  carrier := X
  action := fun {Y} f => sec Y false ≫ f
  unit_action := by intros; apply uniqueMap h
  action_comp := by intros; apply uniqueMap h

def U : D.{u} where
  obj i := (i ⟶ s) → PEmpty.{u+1}
  map f := TypeCat.ofHom fun p h => p (f ≫ h)
  map_id := by
    intro i
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim _ _
  map_comp := by
    intros
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim _ _

def A : M.{u}.Algebra := subAlg U (by intro i; change Subsingleton ((_ ⟶ s) → PEmpty); infer_instance)
def B : M.{u}.Algebra :=
  subAlg ((Functor.const I).obj PUnit.{u+1}) (by intro i; exact inferInstanceAs (Subsingleton PUnit))

lemma subA (i : I.{u}) : Subsingleton (A.carrier.obj i) := by
  change Subsingleton ((i ⟶ s) → PEmpty.{u+1})
  infer_instance

lemma subB (i : I.{u}) : Subsingleton (B.carrier.obj i) :=
  inferInstanceAs (Subsingleton PUnit.{u+1})

def inclusion : A.{u} ⟶ B :=
  ⟨{ app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
     naturality := by intros; rfl }, by intros; apply uniqueMap subB⟩

instance monoInc : Mono inclusion.{u} where
  right_cancellation := by
    intro Z f g _
    exact Subtype.ext (uniqueMap subA f.val g.val)

lemma agree {Z : M.{u}.Algebra} (f g : B ⟶ Z)
    (e : inclusion ≫ f = inclusion ≫ g) (i : I) (h : ¬ Nonempty (i ⟶ s)) :
    f.val.app i PUnit.unit = g.val.app i PUnit.unit := by
  let x : A.carrier.obj i := fun a => (h ⟨a⟩).elim
  exact congrArg (fun k : A ⟶ Z => k.val.app i x) e

open Classical in
def glue {Z : M.{u}.Algebra} (f g : B ⟶ Z) (e : inclusion ≫ f = inclusion ≫ g) :
    J.obj B.carrier ⟶ Z.carrier where
  app i := TypeCat.ofHom fun p =>
    if ∃ h : i ⟶ s, p.1 h = true then f.val.app i PUnit.unit else g.val.app i PUnit.unit
  naturality := by
    intro i j a
    apply ConcreteCategory.hom_ext
    intro p
    have nf : f.val.app j PUnit.unit = Z.carrier.map a (f.val.app i PUnit.unit) :=
      nat f.val a PUnit.unit
    have ng : g.val.app j PUnit.unit = Z.carrier.map a (g.val.app i PUnit.unit) :=
      nat g.val a PUnit.unit
    change (if ∃ h : j ⟶ s, p.1 (a ≫ h) = true then f.val.app j PUnit.unit
            else g.val.app j PUnit.unit) =
      Z.carrier.map a (if ∃ h : i ⟶ s, p.1 h = true then f.val.app i PUnit.unit
                       else g.val.app i PUnit.unit)
    by_cases hj : Nonempty (j ⟶ s)
    · have iff : (∃ h : j ⟶ s, p.1 (a ≫ h) = true) ↔ ∃ h : i ⟶ s, p.1 h = true := by
        constructor
        · rintro ⟨h, hh⟩
          exact ⟨a ≫ h, hh⟩
        · rintro ⟨h, hh⟩
          obtain ⟨b⟩ := hj
          exact ⟨b, by rwa [Subsingleton.elim (a ≫ b) h]⟩
      simp only [iff]
      split
      · exact nf
      · exact ng
    · split <;> split <;> simp only [← nf, ← ng, agree f g e j hj]

instance epiInc : Epi inclusion.{u} where
  left_cancellation := by
    intro Z f g e
    apply Subtype.ext
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    change f.val.app i PUnit.unit = g.val.app i PUnit.unit
    by_cases hi : Nonempty (i ⟶ s)
    · let k := glue f g e
      have eq (b : Bool) :
          (Z.action k).app i PUnit.unit = k.app i (fun _ => b, PUnit.unit) := by
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (Z.unit_action k) i)
          (show (J.obj B.carrier).obj i from (fun _ => b, PUnit.unit))
      have h := (eq true).symm.trans (eq false)
      simpa [k, glue, hi] using h
    · exact agree f g e i hi

lemma bad (h : IsElementaryTopos M.{u}.Algebra) : False := by
  let : HasFiniteLimits M.{u}.Algebra := h.1
  let : HasSubobjectClassifier M.{u}.Algebra := h.2.1
  have : IsIso inclusion.{u} := isIso_of_mono_of_epi _
  exact PEmpty.elim ((inv inclusion.{u}).val.app s PUnit.unit (𝟙 s))

end ArrowExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466754.main) := by
  intro h
  open ArrowExample in
    exact bad (h J T M topos topos leftAdj)
