import OMAStatements.S_mo_143277

open CategoryTheory CategoryTheory.Limits OMA.S_mo_143277
namespace Counterexample

open MorphismProperty Localization
abbrev Graph := WalkingParallelPair ⥤ Type

universe u v
open WalkingParallelPair WalkingParallelPairHom

structure Code where
  n : ℕ
  m : ℕ
  l : Fin n ⟶ Fin m
  r : Fin n ⟶ Fin m

def decode (c : ULift.{u} Code) : Graph := parallelPair c.down.l c.down.r

abbrev G := ULiftHom.{v} (InducedCategory Graph decode.{u})

def incl : G.{u,v} ⥤ Graph := ULiftHom.down ⋙ inducedFunctor decode

instance : incl.{u,v}.Full where
  map_surjective f := ⟨⟨⟨f⟩⟩, rfl⟩

instance : incl.{u,v}.Faithful where
  map_injective := by
    rintro _ _ ⟨⟨f⟩⟩ ⟨⟨g⟩⟩ (h : f = g)
    rw [h]

instance (A : G.{u,v}) (i : WalkingParallelPair) : Finite ((incl.{u,v}.obj A).obj i) := by
  change Finite ((decode A).obj i)
  cases i
  · exact inferInstanceAs (Finite (Fin _))
  · exact inferInstanceAs (Finite (Fin _))

lemma code_exists (A : Graph) [∀ i, Finite (A.obj i)] :
    ∃ B, Nonempty (incl.{u,v}.obj B ≅ A) := by
  let e := (Finite.equivFin (A.obj zero)).symm.toIso
  let d := (Finite.equivFin (A.obj one)).symm.toIso
  let c : Code := ⟨_, _, e.hom ≫ A.map left ≫ d.inv, e.hom ≫ A.map right ≫ d.inv⟩
  let B : G.{u,v} := (ULift.up c : ULift.{u} Code)
  refine ⟨B, ⟨parallelPairIsoMk e d ?_ ?_⟩⟩
  · change (e.hom ≫ A.map left ≫ d.inv) ≫ d.hom = _
    simp
    rfl
  · change (e.hom ≫ A.map right ≫ d.inv) ≫ d.hom = _
    simp
    rfl

noncomputable instance {J : Type} [SmallCategory J] [FinCategory J] (K : J ⥤ G.{u,v}) :
    CreatesLimit K incl.{u,v} := by
  let F := K ⋙ incl.{u,v}
  have hf (i : WalkingParallelPair) : Finite ((limit F).obj i) := by
    let H := F ⋙ (evaluation WalkingParallelPair (Type)).obj i
    have hi (j : J) : Finite (H.obj j) := by
      exact inferInstanceAs (Finite ((incl.{u,v}.obj (K.obj j)).obj i))
    let e := (limitObjIsoLimitCompEvaluation F i).toEquiv.trans (Types.limitEquivSections H)
    exact Finite.of_injective _ e.injective
  let B := (code_exists.{u,v} (limit F)).choose
  exact createsLimitOfFullyFaithfulOfIso B (code_exists.{u,v} (limit F)).choose_spec.some

instance : HasFiniteLimits G.{u,v} :=
  ⟨fun _ _ _ => ⟨fun K => hasLimit_of_created K incl.{u,v}⟩⟩

instance : PreservesFiniteLimits incl.{u,v} :=
  ⟨fun _ _ _ => ⟨fun {K} => preservesLimit_of_createsLimit_and_hasLimit K _⟩⟩

variable {A B : G.{u,v}}

lemma reflect_epi (p : A ⟶ B) (h : Epi (incl.map p)) : IsRegularEpi p := by
  have := incl.epi_of_epi_map h
  have := IsRegularEpiCategory.regularEpiOfEpi (incl.map p)
  apply IsRegularEpi.of_epi_of_exists
  intro T f hf
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair (incl.map p)
    ((IsPullback.of_hasPullback p p).map incl) (incl.map f)
    (by rw [← incl.map_comp, ← incl.map_comp, hf])
  exact ⟨incl.preimage g, incl.map_injective (by rw [incl.map_comp, incl.map_preimage, hg])⟩

lemma factor (f : A ⟶ B) :
    ∃ (I : G.{u,v}) (e : A ⟶ I) (m : I ⟶ B), e ≫ m = f ∧ Epi (incl.map e) ∧ Mono m := by
  obtain ⟨F⟩ := HasStrongEpiMonoFactorisations.has_fac (incl.map f)
  have hf (i : WalkingParallelPair) : Finite (F.I.obj i) := by
    exact Finite.of_injective _ ((mono_iff_injective _).mp
      ((NatTrans.mono_iff_mono_app F.m).mp inferInstance i))
  obtain ⟨I, ⟨i⟩⟩ := code_exists.{u,v} F.I
  refine ⟨I, incl.preimage (F.e ≫ i.inv), incl.preimage (i.hom ≫ F.m), ?_, ?_, ?_⟩
  · apply incl.map_injective
    rw [incl.map_comp, incl.map_preimage, incl.map_preimage, Category.assoc,
      i.inv_hom_id_assoc, F.fac]
  · rw [incl.map_preimage]
    infer_instance
  · apply incl.mono_of_mono_map
    rw [incl.map_preimage]
    infer_instance

lemma epi_map (f : A ⟶ B) (h : IsRegularEpi f) : Epi (incl.map f) := by
  obtain ⟨I, e, m, he, hepi, hm⟩ := factor f
  have := ExtremalEpi.isIso f e m he
  rw [← he, incl.map_comp]
  infer_instance

lemma regular : IsRegularCategory G.{u,v} := by
  refine ⟨inferInstance, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f
    obtain ⟨I, e, m, h, he, hm⟩ := factor f
    exact ⟨I, e, m, h, reflect_epi e he, hm⟩
  · intro X Y P S f g a b h hg
    have := epi_map g hg
    apply reflect_epi
    refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ ?_
    intro i
    exact IsStableUnderBaseChange.of_isPullback (P := epimorphisms (Type))
      ((h.map incl).map ((evaluation WalkingParallelPair (Type)).obj i))
      (inferInstanceAs (Epi ((incl.map g).app i)))

section
variable {C : Type*} [Category* C] (X Z : C)

def small (T : C) : Prop := Nonempty (T ⟶ X) ∧ Nonempty (T ⟶ Z)

lemma down {A B : C} (f : A ⟶ B) (h : small X Z B) : small X Z A :=
  ⟨⟨f ≫ h.1.some⟩, ⟨f ≫ h.2.some⟩⟩

def den : MorphismProperty C := fun _ B f => IsIso f ∨ small X Z B

instance : (den X Z).IsMultiplicative where
  id_mem _ := Or.inl (by infer_instance)
  comp_mem f g hf hg := by
    rcases hg with h | h
    · rcases hf with k | k
      · exact Or.inl (by infer_instance)
      · exact Or.inr (down X Z (inv g) k)
    · exact Or.inr h

variable [hc : HasFiniteLimits C]

instance : (den X Z).HasRightCalculusOfFractions where
  exists_rightFraction _ _ φ := by
    rcases φ.hs with h | h
    · exact ⟨.mk (𝟙 _) (id_mem _ _) (φ.f ≫ inv φ.s), by simp⟩
    · exact ⟨.mk (pullback.fst φ.f φ.s) (Or.inr (down X Z φ.f h))
        (pullback.snd φ.f φ.s), pullback.condition⟩
  ext _ _ _ f g s hs he := by
    rcases hs with h | h
    · exact ⟨_, 𝟙 _, id_mem _ _, by rw [(cancel_mono s).mp he]⟩
    · exact ⟨_, equalizer.ι f g, Or.inr (down X Z (f ≫ s) h), equalizer.condition _ _⟩

variable {D : Type*} [Category* D] (L : C ⥤ D) [L.IsLocalization (den X Z)]
include X Z hc

lemma inj {A B : C} (h : ¬ small X Z A) {f g : A ⟶ B} (e : L.map f = L.map g) :
    f = g := by
  obtain ⟨_, s, hs, he⟩ := (map_eq_iff_precomp L (den X Z) f g).mp e
  have : IsIso s := Or.resolve_right hs h
  exact (cancel_epi s).mp he

lemma surj {A B : C} (h : ¬ small X Z A) (f : L.obj A ⟶ L.obj B) :
    ∃ g : A ⟶ B, L.map g = f := by
  obtain ⟨φ, rfl⟩ := exists_rightFraction L (den X Z) f
  have : IsIso φ.s := Or.resolve_right φ.hs h
  refine ⟨inv φ.s ≫ φ.f, ?_⟩
  rw [← cancel_epi (L.map φ.s), ← L.map_comp, IsIso.hom_inv_id_assoc,
    φ.map_s_comp_map]

lemma map_regular {Y : C} (p : X ⟶ Y) [IsRegularEpi p] (hx : ¬ small X Z X) :
    IsRegularEpi (L.map p) := by
  have hy : ¬ small X Z Y := fun h => hx (down X Z p h)
  have hk : ¬ small X Z (pullback p p) :=
    fun h => hx (down X Z (pullback.lift (𝟙 X) (𝟙 X) rfl) h)
  have := essSurj L (den X Z)
  have := RegularEpi.epi p (IsRegularEpi.getStruct p)
  have ep : Epi (L.map p) := by
    constructor
    intro T f g he
    let i := L.objObjPreimageIso T
    obtain ⟨a, ha⟩ := surj X Z L hy (f ≫ i.inv)
    obtain ⟨b, hb⟩ := surj X Z L hy (g ≫ i.inv)
    have hab : p ≫ a = p ≫ b := by
      apply inj X Z L hx
      rw [L.map_comp, L.map_comp, ha, hb, ← Category.assoc, he, Category.assoc]
    exact (cancel_mono i.inv).mp (ha.symm.trans (by rw [(cancel_epi p).mp hab, hb]))
  refine ⟨⟨⟨_, L.map (pullback.fst p p), L.map (pullback.snd p p),
    by rw [← L.map_comp, ← L.map_comp, pullback.condition], ?_⟩⟩⟩
  apply Cofork.IsColimit.mk'
  intro s
  apply Classical.choice
  suffices ∃ u, L.map p ≫ u = s.π by
    obtain ⟨u, hu⟩ := this
    exact ⟨⟨u, hu, fun hm => (cancel_epi (L.map p)).mp (hm.trans hu.symm)⟩⟩
  let i := L.objObjPreimageIso s.pt
  obtain ⟨a, ha⟩ := surj X Z L hx (s.π ≫ i.inv)
  have h : pullback.fst p p ≫ a = pullback.snd p p ≫ a := by
    apply inj X Z L hk
    rw [L.map_comp, L.map_comp, ha, ← Category.assoc, s.condition, Category.assoc]
  obtain ⟨b, hb⟩ := IsRegularEpi.exists_of_isKernelPair p (IsKernelPair.of_hasPullback p) a h
  exact ⟨L.map b ≫ i.hom, by rw [← Category.assoc, ← L.map_comp, hb, ha, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]⟩

lemma collapse {T : D} (f : T ⟶ L.obj X) (g : T ⟶ L.obj Z) (u v : Z ⟶ Z) :
    g ≫ L.map u = g ≫ L.map v := by
  have := essSurj L (den X Z)
  let i := L.objObjPreimageIso T
  have ht : small X Z (L.objPreimage T) := by
    by_contra hn
    obtain ⟨a, _⟩ := surj X Z L hn (i.hom ≫ f)
    obtain ⟨b, _⟩ := surj X Z L hn (i.hom ≫ g)
    exact hn ⟨⟨a⟩, ⟨b⟩⟩
  rw [← cancel_epi i.hom, ← Category.assoc, ← Category.assoc]
  obtain ⟨φ, hφ⟩ := exists_rightFraction L (den X Z) (i.hom ≫ g)
  have := inverts L (den X Z) φ.s φ.hs
  rw [hφ, ← cancel_epi (L.map φ.s), ← Category.assoc, ← Category.assoc,
    φ.map_s_comp_map, ← L.map_comp, ← L.map_comp]
  exact (map_eq_iff_precomp L (den X Z) _ _).mpr
    ⟨_, equalizer.ι _ _, Or.inr (down X Z φ.s ht), equalizer.condition _ _⟩

include L in
lemma failure {Y : C} (p : X ⟶ Y) [IsRegularEpi p] (q : Z ⟶ Y)
    (hx : ¬ small X Z X) (hz : ¬ small X Z Z) (u v : Z ⟶ Z) (hne : u ≠ v)
    (hr : IsRegularCategory D) : False := by
  obtain ⟨hl, _, hs⟩ := hr
  have hp := map_regular X Z L p hx
  have he : IsRegularEpi (pullback.snd (L.map p) (L.map q)) :=
    hs.of_isPullback (IsPullback.of_hasPullback (L.map p) (L.map q)) hp
  have := RegularEpi.epi _ (IsRegularEpi.getStruct _ (h := he))
  exact hne (inj X Z L hz ((cancel_epi (pullback.snd (L.map p) (L.map q))).mp
    (collapse X Z L (pullback.fst _ _) (pullback.snd _ _) u v)))

end

def cycleGraph (n : ℕ) [NeZero n] : Graph :=
  parallelPair (𝟙 (Fin n)) (TypeCat.ofHom fun i : Fin n => i + 1)

def proj (n : ℕ) [NeZero n] : cycleGraph n ⟶ cycleGraph 1 :=
  parallelPairHom _ _ _ _ (TypeCat.ofHom fun _ => 0) (TypeCat.ofHom fun _ => 0)
    rfl rfl

instance (n : ℕ) [NeZero n] : Epi (proj n) := by
  refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ ?_
  intro i
  rw [epi_iff_surjective]
  cases i <;> intro y <;> exact ⟨(0 : Fin n), Subsingleton.elim (α := Fin 1) _ _⟩

def edge {m n : ℕ} [NeZero m] [NeZero n] (f : cycleGraph m ⟶ cycleGraph n)
    (i : Fin m) : Fin n := f.app zero i

lemma step {m n : ℕ} [NeZero m] [NeZero n] (f : cycleGraph m ⟶ cycleGraph n)
    (i : Fin m) : edge f (i+1 : Fin m) = (edge f i : Fin n) + 1 := by
  have h := ConcreteCategory.congr_hom (f.naturality left) (i+1 : Fin m)
  have k := ConcreteCategory.congr_hom (f.naturality right) i
  exact h.symm.trans k

lemma no23 (f : cycleGraph 2 ⟶ cycleGraph 3) : False := by
  have h : ∀ a b : Fin 3, b = a + 1 → a = b + 1 → False := by decide
  exact h (edge f 0) (edge f 1) (step f 0) (step f 1)

lemma no32 (f : cycleGraph 3 ⟶ cycleGraph 2) : False := by
  have h : ∀ a b c : Fin 2, b = a + 1 → c = b + 1 → a = c + 1 → False := by decide
  exact h (edge f 0) (edge f 1) (edge f 2) (step f 0) (step f 1) (step f 2)

def rot : cycleGraph 3 ⟶ cycleGraph 3 :=
  parallelPairHom _ _ _ _ (TypeCat.ofHom fun i : Fin 3 => i + 1)
    (TypeCat.ofHom fun i : Fin 3 => i + 1) rfl rfl

lemma distinct : rot ≠ 𝟙 _ := by
  intro h
  have e : (1 : Fin 3) = 0 := ConcreteCategory.congr_hom (NatTrans.congr_app h zero) (0 : Fin 3)
  exact one_ne_zero e

def cyc (n : ℕ) [NeZero n] : G.{u,v} :=
  (ULift.up (⟨n, n, 𝟙 _, TypeCat.ofHom fun i : Fin n => i + 1⟩ : Code) : ULift.{u} Code)

lemma counter :
    ¬ IsRegularCategory (den (cyc.{u,v} 2) (cyc.{u,v} 3)).Localization := by
  intro hr
  let X := cyc.{u,v} 2
  let Y := cyc.{u,v} 1
  let Z := cyc.{u,v} 3
  let p : X ⟶ Y := ⟨⟨proj 2⟩⟩
  let q : Z ⟶ Y := ⟨⟨proj 3⟩⟩
  let r : Z ⟶ Z := ⟨⟨rot⟩⟩
  have hp := reflect_epi p (inferInstanceAs (Epi (proj 2)))
  have hx : ¬ small X Z X := fun s => no23 (incl.map s.2.some)
  have hz : ¬ small X Z Z := fun s => no32 (incl.map s.1.some)
  have hn : r ≠ 𝟙 Z := fun h => distinct (congrArg incl.map h)
  exact failure X Z (den X Z).Q p q hx hz r (𝟙 Z) hn hr

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143277.main) := by
  intro h
  exact counter (h G regular _ inferInstance)
