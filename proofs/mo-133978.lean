import OMAStatements.S_mo_133978
import Mathlib.RingTheory.Unramified.LocalStructure

open OMA.S_mo_133978
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe u v

private noncomputable abbrev moFree {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] : C ⥤ Sheaf J AddCommGrpCat.{v} :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf _ _

private noncomputable def moAdj {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] :=
  (AddCommGrpCat.adj.whiskerRight (C := Cᵒᵖ)).comp
    (sheafificationAdjunction J AddCommGrpCat.{v})

private noncomputable def moEval {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] (W : C) (F : Sheaf J AddCommGrpCat.{v}) :
    ( (moFree J).obj W ⟶ F) ≃ F.obj.obj (op W) :=
  ((moAdj J).homEquiv (yoneda.obj W) F).trans (yonedaEquiv (F := F.obj ⋙ forget _) (X := W))

private lemma moEval_comp {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{v}] {W : C} {F G : Sheaf J AddCommGrpCat.{v}}
    (p : F ⟶ G) (a : (moFree J).obj W ⟶ F) :
    moEval J W G (a ≫ p) = p.hom.app (op W) (moEval J W F a) := by
  change yonedaEquiv ((moAdj J).homEquiv _ G (a ≫ p)) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

private lemma moRefine (K : Type u) [Field K]
    (V : (Spec (CommRingCat.of K)).Etale) (v : V.left) :
    ∃ U : (Spec (CommRingCat.of K)).Etale,
      IsFinite U.hom ∧ Surjective U.hom ∧ Nonempty (U ⟶ V) := by
  obtain ⟨i, x, hx⟩ := V.left.affineCover.exists_eq v
  let f := V.left.affineCover.f i
  let U := Scheme.Etale.mk (f ≫ V.hom)
  refine ⟨U, ?_, ?_, ⟨MorphismProperty.Over.homMk f rfl⟩⟩
  · have hf : LocallyQuasiFinite (f ≫ V.hom) := by
      constructor
      intro A hA B hB e
      let φ := ((f ≫ V.hom).appLE A B e).hom
      let := φ.toAlgebra
      have h : Algebra.Etale _ _ := (f ≫ V.hom).etale_appLE hA hB e
      change Algebra.QuasiFinite _ _
      infer_instance
    have hqs : QuasiSeparatedSpace ↥(Spec (CommRingCat.of K)) := inferInstance
    have hc : QuasiCompact (f ≫ V.hom) := quasiCompact_of_compactSpace (Y := Spec (CommRingCat.of K)) (f ≫ V.hom)
    have hArt : IsLocallyArtinian (Spec (CommRingCat.of K)) := inferInstance
    exact IsFinite.of_locallyQuasiFinite (Y := Spec (CommRingCat.of K)) (f ≫ V.hom)
  · constructor
    intro y
    change ∃ z, (f ≫ V.hom) z = y
    have hsub : Subsingleton ↥(Spec (CommRingCat.of K)) := inferInstance
    exact ⟨x, @Subsingleton.elim _ hsub _ _⟩

private lemma moLocalLift {X : Scheme.{u}} {W : X.Etale} (w : W.left)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (p : F ⟶ G) [Epi p]
    (a : (moFree X.smallEtaleTopology).obj W ⟶ G) :
    ∃ (V : X.Etale) (f : V ⟶ W) (b : (moFree X.smallEtaleTopology).obj V ⟶ F),
      Nonempty ↥V.left ∧ (moFree X.smallEtaleTopology).map f ≫ a = b ≫ p := by
  let J := X.smallEtaleTopology
  let s := moEval J W G a
  let R : Sieve W := Presheaf.imageSieve p.hom s
  have : Sheaf.IsLocallySurjective p :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat p).mpr inferInstance
  have hR : R ∈ J W := Presheaf.imageSieve_mem J p.hom s
  let ι := Σ V : X.Etale, {f : V ⟶ W // R f}
  let Z (i : ι) := i.1
  let g (i : ι) : Z i ⟶ W := i.2.1
  have heq : Sieve.ofArrows Z g = R := by
    ext V f
    constructor
    · rintro ⟨U, k, l, ⟨i⟩, rfl⟩
      exact R.downward_closed i.2.2 k
    · intro hf
      exact ⟨V, 𝟙 _, f, ⟨(⟨V, f, hf⟩ : ι)⟩, Category.id_comp _⟩
  have hcov : Sieve.ofArrows Z g ∈ X.smallEtaleTopology W := by
    rw [heq]
    exact hR
  have hUn := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mp hcov
  have hw : w ∈ ⋃ i, Set.range (g i).left := by rw [hUn]; exact Set.mem_univ _
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hw
  let V := Z i
  let f := g i
  have hs : R f := i.2.2
  obtain ⟨t, ht⟩ := hs
  let b := (moEval J V F).symm t
  refine ⟨V, f, b, ⟨z⟩, ?_⟩
  have hh : G.obj.map f.op (moEval J W G a) = moEval J V G (b ≫ p) := by
    rw [moEval_comp]
    simpa [b, s] using ht.symm
  apply (moEval J V G).injective
  change yonedaEquiv ((moAdj J).homEquiv _ G
    (((Functor.whiskeringRight X.Etaleᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free ⋙
      presheafToSheaf J AddCommGrpCat.{u}).map (yoneda.map f) ≫ a)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality (((moAdj J).homEquiv (yoneda.obj W) G) a) f).symm.trans hh

set_option maxHeartbeats 800000 in
private lemma moVanish {X : Scheme.{u}} {W : X.Etale} (w : W.left) (n : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (a : Ext ((moFree X.smallEtaleTopology).obj W) F (n + 1)) :
    ∃ (V : X.Etale) (f : V ⟶ W), Nonempty ↥V.left ∧
      (Ext.mk₀ ((moFree X.smallEtaleTopology).map f)).comp a (zero_add _) = 0 := by
  let J := X.smallEtaleTopology
  let B := moFree J
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact := by
      have hm : Mono S.f := by dsimp [S]; infer_instance
      have he : Epi S.g := by dsimp [S]; infer_instance
      exact ShortComplex.ShortExact.mk (S.exact_of_g_is_cokernel (cokernelIsCokernel _))
    have hz : a.comp (Ext.mk₀ S.f) (add_zero _) = 0 :=
      Ext.eq_zero_of_injective _
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ (B.obj W) hS a hz
      (n₀ := 0) rfl
    obtain ⟨c, rfl⟩ := (Ext.mk₀_bijective (B.obj W) S.X₃).surjective b
    have he : Epi S.g := hS.epi_g
    obtain ⟨V, f, d, hV, hd⟩ := moLocalLift w S.g c
    refine ⟨V, f, hV, ?_⟩
    rw [← hb, ← Ext.comp_assoc _ _ _ (zero_add 0) rfl (by omega),
      Ext.mk₀_comp_mk₀, hd, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega), hS.comp_extClass]
    simp
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact := by
      have hm : Mono S.f := by dsimp [S]; infer_instance
      have he : Epi S.g := by dsimp [S]; infer_instance
      exact ShortComplex.ShortExact.mk (S.exact_of_g_is_cokernel (cokernelIsCokernel _))
    have hz : a.comp (Ext.mk₀ S.f) (add_zero _) = 0 :=
      Ext.eq_zero_of_injective _
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ (B.obj W) hS a hz
      (n₀ := n + 1) rfl
    obtain ⟨V, f, hV, hf⟩ := ih S.X₃ b
    refine ⟨V, f, hV, ?_⟩
    rw [← hb, ← Ext.comp_assoc _ _ _ (zero_add (n + 1)) rfl (by omega), hf]
    simp

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_133978.main := by
  intro K _ X T F _ n hn P a
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let W : X.Etale := Scheme.Etale.mk (𝟙 X)
  let x : ↥W.left := (default : ↥(Spec (CommRingCat.of K)))
  let w : ↥T.left := (terminal.from W).left x
  obtain ⟨V, f, ⟨v⟩, hf⟩ := moVanish w n F a
  obtain ⟨U, hfin, hsurj, ⟨g⟩⟩ := moRefine K V v
  refine ⟨U, hfin, hsurj, ?_⟩
  have heq : g ≫ f = terminal.from U := terminal.hom_ext _ _
  have hh : P.map f.op a = 0 := hf
  rw [← heq, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hh, map_zero]
