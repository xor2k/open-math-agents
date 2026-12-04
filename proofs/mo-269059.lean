import OMAStatements.S_mo_269059
open OMA.S_mo_269059
open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

lemma oma_pow_comp {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    tensorPowMap (f ≫ g) n = tensorPowMap f n ≫ tensorPowMap g n := by
  induction n with
  | zero => exact (Category.id_comp _).symm
  | succ n ih =>
    change tensorPowMap (f ≫ g) n ⊗ₘ (f ≫ g) = _
    rw [ih]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

noncomputable def oma_tensor_coeq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [∀ X : V, (tensorLeft X).IsLeftAdjoint]
    [∀ X : V, (tensorRight X).IsLeftAdjoint]
    {X Y Z X' Y' Z' : V} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    {s : Y ⟶ X} {s' : Y' ⟶ X'}
    (sf : s ≫ f = 𝟙 Y) (sg : s ≫ g = 𝟙 Y)
    (sf' : s' ≫ f' = 𝟙 Y') (sg' : s' ≫ g' = 𝟙 Y')
    {q : Y ⟶ Z} {q' : Y' ⟶ Z'}
    (e : f ≫ q = g ≫ q) (e' : f' ≫ q' = g' ≫ q')
    (hq : IsColimit (Cofork.ofπ q e)) (hq' : IsColimit (Cofork.ofπ q' e')) :
    IsColimit (Cofork.ofπ (f := f ⊗ₘ f') (g := g ⊗ₘ g') (q ⊗ₘ q') (by rw [tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, e, e'])) := by
  let R (A : V) := tensorRight A
  let L (A : V) := tensorLeft A
  have hc := (isColimitMapCoconeCoforkEquiv (R Y') e) (isColimitOfPreserves (R Y') hq)
  have hc' := (isColimitMapCoconeCoforkEquiv (L Z) e') (isColimitOfPreserves (L Z) hq')
  have hx := (isColimitMapCoconeCoforkEquiv (R X') e) (isColimitOfPreserves (R X') hq)
  let d₁ (t : Cofork (f ⊗ₘ f') (g ⊗ₘ g')) : Z ⊗ Y' ⟶ t.pt :=
    have h₁ : (f ▷ Y') ≫ t.π = (g ▷ Y') ≫ t.π := by
      have hh := congrArg (fun k => (𝟙 X ⊗ₘ s') ≫ k) t.condition
      simpa only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
        sf', sg', tensorHom_id] using hh
    hc.desc (Cofork.ofπ t.π h₁)
  have hd (t) : (q ▷ Y') ≫ d₁ t = t.π := Cofork.IsColimit.π_desc hc
  let d₂ (t : Cofork (f ⊗ₘ f') (g ⊗ₘ g')) : Z ⊗ Z' ⟶ t.pt :=
    have h₂ : (Z ◁ f') ≫ d₁ t = (Z ◁ g') ≫ d₁ t := by
      apply Cofork.IsColimit.hom_ext hx
      change (q ▷ X') ≫ (Z ◁ f') ≫ d₁ t = (q ▷ X') ≫ (Z ◁ g') ≫ d₁ t
      have hh := congrArg (fun k => (s ⊗ₘ 𝟙 X') ≫ k) t.condition
      have hk : (Y ◁ f') ≫ t.π = (Y ◁ g') ≫ t.π := by
        simpa only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
          sf, sg, id_tensorHom] using hh
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, hd, hk]
    hc'.desc (Cofork.ofπ (d₁ t) h₂)
  have hd' (t) : (Z ◁ q') ≫ d₂ t = d₁ t := Cofork.IsColimit.π_desc hc'
  have fac (t) : (q ⊗ₘ q') ≫ d₂ t = t.π := by
    rw [MonoidalCategory.tensorHom_def q q', Category.assoc, hd', hd]
  refine Cofork.IsColimit.mk _ d₂ fac (fun t m hm => ?_)
  apply Cofork.IsColimit.hom_ext hc'
  apply Cofork.IsColimit.hom_ext hc
  change (q ▷ Y') ≫ (Z ◁ q') ≫ m = (q ▷ Y') ≫ (Z ◁ q') ≫ d₂ t
  rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.tensorHom_def q q']
  exact hm.trans (fac t).symm

lemma oma_pow_id {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (X : V) (n : ℕ) : tensorPowMap (𝟙 X) n = 𝟙 (tensorPow X n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorPowMap (𝟙 X) n ⊗ₘ 𝟙 X = 𝟙 (tensorPow X n ⊗ X)
    rw [ih, id_tensorHom_id]

lemma oma_pow_eq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y Z : V} {f g : X ⟶ Y} {q : Y ⟶ Z} (e : f ≫ q = g ≫ q) (n : ℕ) :
    tensorPowMap f n ≫ tensorPowMap q n = tensorPowMap g n ≫ tensorPowMap q n := by
  rw [← oma_pow_comp, ← oma_pow_comp, e]

noncomputable def oma_pow_coeq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [∀ X : V, (tensorLeft X).IsLeftAdjoint]
    [∀ X : V, (tensorRight X).IsLeftAdjoint]
    {X Y Z : V} {f g : X ⟶ Y} {s : Y ⟶ X}
    (sf : s ≫ f = 𝟙 Y) (sg : s ≫ g = 𝟙 Y)
    {q : Y ⟶ Z} (e : f ≫ q = g ≫ q)
    (hq : IsColimit (Cofork.ofπ q e)) (n : ℕ) :
    IsColimit (Cofork.ofπ (tensorPowMap q n) (oma_pow_eq e n)) := by
  induction n with
  | zero =>
    refine Cofork.IsColimit.mk _ (fun t => t.π) (fun t => ?_) (fun t m hm => ?_)
    · exact Category.id_comp _
    · exact (Category.id_comp m).symm.trans hm
  | succ n ih =>
    apply oma_tensor_coeq (s := tensorPowMap s n) (s' := s) _ _ sf sg (oma_pow_eq e n) e ih hq
    · rw [← oma_pow_comp, sf, oma_pow_id]
    · rw [← oma_pow_comp, sg, oma_pow_id]

lemma oma_add_nat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y : V} (f : X ⟶ Y) (p q : ℕ) :
    (tensorPowMap f p ⊗ₘ tensorPowMap f q) ≫ (tensorPowAddIso Y p q).hom =
      (tensorPowAddIso X p q).hom ≫ tensorPowMap f (p + q) := by
  induction q with
  | zero =>
    change (tensorPowMap f p ⊗ₘ 𝟙 (𝟙_ V)) ≫ (ρ_ (tensorPow Y p)).hom = _
    rw [tensorHom_id]
    exact rightUnitor_naturality (tensorPowMap f p)
  | succ q ih =>
    change (tensorPowMap f p ⊗ₘ (tensorPowMap f q ⊗ₘ f)) ≫ (α_ (tensorPow Y p) (tensorPow Y q) Y).inv ≫ ((tensorPowAddIso Y p q).hom ▷ Y) =
      ((α_ (tensorPow X p) (tensorPow X q) X).inv ≫ ((tensorPowAddIso X p q).hom ▷ X)) ≫ (tensorPowMap f (p + q) ⊗ₘ f)
    rw [associator_inv_naturality_assoc, Category.assoc, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, ih]

lemma oma_add_inv_nat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y : V} (f : X ⟶ Y) (p q : ℕ) :
    tensorPowMap f (p + q) ≫ (tensorPowAddIso Y p q).inv =
      (tensorPowAddIso X p q).inv ≫ (tensorPowMap f p ⊗ₘ tensorPowMap f q) := by
  rw [← cancel_mono (tensorPowAddIso Y p q).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, oma_add_nat, Iso.inv_hom_id_assoc]

lemma oma_one_nat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y : V} (f : X ⟶ Y) :
    tensorPowMap f 1 ≫ (tensorPowOneIso Y).hom = (tensorPowOneIso X).hom ≫ f := by
  change (𝟙 (𝟙_ V) ⊗ₘ f) ≫ (λ_ Y).hom = _
  rw [id_tensorHom]
  exact leftUnitor_naturality f

lemma oma_one_inv_nat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y : V} (f : X ⟶ Y) :
    f ≫ (tensorPowOneIso Y).inv = (tensorPowOneIso X).inv ≫ tensorPowMap f 1 := by
  rw [← cancel_mono (tensorPowOneIso Y).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, oma_one_nat, Iso.inv_hom_id_assoc]

lemma oma_insert_nat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y : V} (f : X ⟶ Y) (a b n : ℕ)
    {gx : tensorPow X n ⟶ X} {gy : tensorPow Y n ⟶ Y}
    (h : tensorPowMap f n ≫ gy = gx ≫ f) :
    tensorPowMap f (a + n + b) ≫ tensorPowInsert Y a b n gy =
      tensorPowInsert X a b n gx ≫ tensorPowMap f (a + 1 + b) := by
  simp only [tensorPowInsert, Category.assoc, reassoc_of% oma_add_inv_nat,
    ← oma_add_nat, ← tensorHom_id, reassoc_of% tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp]
  rw [← Category.assoc (tensorPowMap f n), h, Category.assoc gx, oma_one_inv_nat f]

instance oma_forget_faithful {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (O : NonSymOperad.{w}) : (OperadAlgebra.forget O V).Faithful where
  map_injective := by
    intro A B f g h
    change OperadAlgebraHom A B at f g
    change f.f = g.f at h
    cases f
    cases g
    cases h
    rfl

lemma oma_operad_coeq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [∀ X : V, (tensorLeft X).IsLeftAdjoint]
    [∀ X : V, (tensorRight X).IsLeftAdjoint]
    {O : NonSymOperad.{w}} {A B : OperadAlgebra O V}
    {f g : A ⟶ B} {s : B ⟶ A}
    (sf : s ≫ f = 𝟙 B) (sg : s ≫ g = 𝟙 B)
    {Z : V} {q : B.X ⟶ Z} (e : f.f ≫ q = g.f ≫ q)
    (hq : IsColimit (Cofork.ofπ q e)) :
    ∃ (D : OperadAlgebra O V) (p : B ⟶ D) (ep : f ≫ p = g ≫ p),
      let U := OperadAlgebra.forget O V
      Nonempty (IsColimit (Cofork.ofπ p ep)) ∧
        ∃ i : D.X ≅ Z, U.map p ≫ i.hom = q := by
  let U := OperadAlgebra.forget O V
  have H (n : ℕ) := oma_pow_coeq (congrArg (fun k => U.map k) sf)
    (congrArg (fun k => U.map k) sg) e hq n
  let act (n : ℕ) (θ : O.ops n) : tensorPow Z n ⟶ Z :=
    (H n).desc (Cofork.ofπ (f := tensorPowMap f.f n) (g := tensorPowMap g.f n) (B.action n θ ≫ q) (by
      rw [← Category.assoc, ← Category.assoc, f.comm, g.comm, Category.assoc, Category.assoc, e]))
  have hact (n : ℕ) (θ : O.ops n) :
      tensorPowMap q n ≫ act n θ = B.action n θ ≫ q := Cofork.IsColimit.π_desc (H n)
  let D : OperadAlgebra O V :=
    { X := Z
      action := act
      map_unit := by
        apply Cofork.IsColimit.hom_ext (H 1)
        change tensorPowMap q 1 ≫ act 1 O.unit = tensorPowMap q 1 ≫ (tensorPowOneIso Z).hom
        rw [hact, B.map_unit, oma_one_nat]
      map_comp := fun a b n θ ψ => by
        apply Cofork.IsColimit.hom_ext (H (a + n + b))
        change tensorPowMap q (a + n + b) ≫ act _ _ =
          tensorPowMap q (a + n + b) ≫ tensorPowInsert Z a b n (act n ψ) ≫ act _ θ
        rw [hact, B.map_comp, ← Category.assoc (tensorPowMap q (a + n + b)),
          oma_insert_nat q a b n (hact n ψ)]
        simp only [Category.assoc, hact] }
  let p : B ⟶ D := { f := q, comm := hact }
  have ep : f ≫ p = g ≫ p := by
    apply U.map_injective
    exact e
  refine ⟨D, p, ep, ⟨?_⟩, Iso.refl Z, ?_⟩
  · let desc (t : Cofork f g) : D ⟶ t.pt :=
      have et : f.f ≫ t.π.f = g.f ≫ t.π.f := congrArg (fun k => U.map k) t.condition
      let k : Z ⟶ t.pt.X := hq.desc (Cofork.ofπ t.π.f et)
      have hk : q ≫ k = t.π.f := Cofork.IsColimit.π_desc hq
      { f := k
        comm := fun n θ => by
          apply Cofork.IsColimit.hom_ext (H n)
          change tensorPowMap q n ≫ tensorPowMap k n ≫ t.pt.action n θ =
            tensorPowMap q n ≫ act n θ ≫ k
          rw [← Category.assoc, ← oma_pow_comp, hk, t.π.comm,
            ← Category.assoc (tensorPowMap q n), hact, Category.assoc, hk] }
    have hdesc (t : Cofork f g) : q ≫ (desc t).f = t.π.f := Cofork.IsColimit.π_desc hq
    refine Cofork.IsColimit.mk _ desc (fun t => ?_) (fun t m hm => ?_)
    · apply U.map_injective
      exact hdesc t
    · apply U.map_injective
      apply Cofork.IsColimit.hom_ext hq
      exact (congrArg (fun k => U.map k) hm).trans (hdesc t).symm
  · exact Category.comp_id q

lemma oma_lift_coeq {C : Type u} [Category.{v} C] (T : CategoryTheory.Monad C)
    [MonoidalCategory T.Algebra]
    [∀ X : T.Algebra, (tensorLeft X).IsLeftAdjoint]
    [∀ X : T.Algebra, (tensorRight X).IsLeftAdjoint]
    {O : NonSymOperad.{w}} {A B : OperadAlgebra O T.Algebra}
    (f g : A ⟶ B) [IsReflexivePair f g]
    [(OperadAlgebra.forget O T.Algebra ⋙ T.forget).IsSplitPair f g] :
    HasCoequalizer f g ∧
      PreservesColimit (parallelPair f g) (OperadAlgebra.forget O T.Algebra ⋙ T.forget) := by
  let U := OperadAlgebra.forget O T.Algebra
  let G := U ⋙ T.forget
  have : T.forget.IsSplitPair (U.map f) (U.map g) :=
    inferInstanceAs (G.IsSplitPair f g)
  let := Monad.createsGSplitCoequalizersOfMonadic T.forget (U.map f) (U.map g)
  have : HasColimit (parallelPair (U.map f) (U.map g) ⋙ T.forget) := by
    rw [hasColimit_iff_of_iso (diagramIsoParallelPair _)]
    exact inferInstanceAs (HasCoequalizer (G.map f) (G.map g))
  have := hasColimit_of_created (parallelPair (U.map f) (U.map g)) T.forget
  obtain ⟨s, sf, sg⟩ := (show IsReflexivePair f g from inferInstance)
  let q := coequalizer.π (U.map f) (U.map g)
  have e := coequalizer.condition (U.map f) (U.map g)
  have hq : IsColimit (Cofork.ofπ q e) := coequalizerIsCoequalizer _ _
  obtain ⟨D, p, ep, ⟨hp⟩, i, hi⟩ := oma_operad_coeq sf sg e hq
  have eqG : G.map f ≫ G.map p = G.map g ≫ G.map p := by
    rw [← G.map_comp, ← G.map_comp, ep]
  have hqG := isColimitOfHasCoequalizerOfPreservesColimit T.forget (U.map f) (U.map g)
  have hpG : IsColimit (Cofork.ofπ (G.map p) eqG) := by
    refine IsColimit.ofIsoColimit hqG (Cofork.ext (T.forget.mapIso i) ?_).symm
    change T.forget.map (U.map p) ≫ T.forget.map i.hom = T.forget.map q
    exact (T.forget.map_comp (U.map p) i.hom).symm.trans
      (congrArg (fun k => T.forget.map k) hi)
  exact ⟨⟨⟨_, hp⟩⟩, preservesColimit_of_preserves_colimit_cocone hp
    ((isColimitMapCoconeCoforkEquiv G ep).symm hpG)⟩

instance oma_forget_reflects {V : Type u} [Category.{v} V] [MonoidalCategory V]
    (O : NonSymOperad.{w}) : (OperadAlgebra.forget O V).ReflectsIsomorphisms where
  reflects := by
    intro A B f hf
    let U := OperadAlgebra.forget O V
    have hf' : IsIso f.f := hf
    let k : B.X ⟶ A.X := inv f.f
    have h₁ : k ≫ f.f = 𝟙 B.X := IsIso.inv_hom_id f.f
    have h₂ : f.f ≫ k = 𝟙 A.X := IsIso.hom_inv_id f.f
    let g : B ⟶ A :=
      { f := k
        comm := fun n θ => by
          apply (cancel_mono f.f).mp
          rw [Category.assoc, ← f.comm, ← Category.assoc (tensorPowMap k n),
            ← oma_pow_comp, h₁, oma_pow_id, Category.id_comp, Category.assoc, h₁, Category.comp_id] }
    refine ⟨⟨g, ?_, ?_⟩⟩
    · apply U.map_injective
      exact h₂
    · apply U.map_injective
      exact h₁

open CategoryTheory.Monad.MonadicityInternal

theorem OMA.solution : type_of% @OMA.S_mo_269059.main := by
  intro C _ T _ _ _ O F adj
  let G := OperadAlgebra.forget O T.Algebra ⋙ T.forget
  have data (X : adj.toMonad.Algebra) :
      HasCoequalizer (F.map X.a) (adj.counit.app (F.obj X.A)) ∧
        PreservesColimit (parallelPair (F.map X.a) (adj.counit.app (F.obj X.A))) G := by
    let := main_pair_reflexive adj X
    let := main_pair_G_split adj X
    exact oma_lift_coeq T _ _
  have : ∀ X : adj.toMonad.Algebra,
      HasCoequalizer (F.map X.a) (adj.counit.app (F.obj X.A)) := fun X => (data X).1
  have : ∀ X : adj.toMonad.Algebra,
      PreservesColimit (parallelPair (F.map X.a) (adj.counit.app (F.obj X.A))) G :=
    fun X => (data X).2
  have : ∀ X : adj.toMonad.Algebra, IsIso ((comparisonAdjunction adj).unit.app X) := by
    intro X
    apply @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget adj.toMonad) ?_ _
    change IsIso ((comparisonAdjunction adj).unit.app X).f
    rw [comparisonAdjunction_unit_f]
    exact (IsColimit.coconePointUniqueUpToIso (Monad.beckCoequalizer X)
      (unitColimitOfPreservesCoequalizer X)).isIso_hom
  have : ∀ Y : OperadAlgebra O T.Algebra, IsIso ((comparisonAdjunction adj).counit.app Y) := by
    intro Y
    rw [comparisonAdjunction_counit_app]
    change IsIso (IsColimit.coconePointUniqueUpToIso _ ?_).hom
    · infer_instance
    · let X := (Monad.comparison adj).obj Y
      have : HasCoequalizer (F.map (G.map (adj.counit.app Y)))
          (adj.counit.app (F.obj (G.obj Y))) := (data X).1
      have : PreservesColimit
          (parallelPair (F.map (G.map (adj.counit.app Y)))
            (adj.counit.app (F.obj (G.obj Y)))) G := (data X).2
      have : ReflectsColimit
          (parallelPair (F.map (G.map (adj.counit.app Y)))
            (adj.counit.app (F.obj (G.obj Y)))) G := by
        apply reflectsColimit_of_reflectsIsomorphisms
      exact counitCoequalizerOfReflectsCoequalizer adj Y
  exact (comparisonAdjunction adj).toEquivalence.isEquivalence_inverse
