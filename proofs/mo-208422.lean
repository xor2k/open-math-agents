import OMAStatements.S_mo_208422
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SheafOfModules Opposite
open OMA.S_mo_208422
universe u
namespace OMA_Helpers
noncomputable section
variable {X : Scheme.{u}}

open TopologicalSpace
abbrev O (X : Scheme.{u}) := unit.{u} X.ringCatSheaf
abbrev SM (X : Scheme.{u}) := SheafOfModules.{u} X.ringCatSheaf
lemma basis (V : X.Opens) (x : X) (hx : x ∈ V) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ U.1 ≤ V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, h, h'⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact ⟨⟨U,hU⟩, h, h'⟩

lemma cover (X : Scheme.{u}) :
    (Opens.grothendieckTopology X).CoversTop (fun U : X.affineOpens => U.1) := by
  intro V x hx
  obtain ⟨U,h,h'⟩ := basis V x hx
  exact ⟨U.1, homOfLE h', ⟨U, ⟨𝟙 _⟩⟩, h⟩

set_option maxHeartbeats 1000000 in
lemma extO {U : X.Opens} {M N : SheafOfModules.{u} (X.ringCatSheaf.over U)}
    (f g : M ⟶ N) (h : ∀ V : Over U, IsAffineOpen V.left →
      f.val.app (op V) = g.val.app (op V)) : f = g := by
  ext1
  ext1 V
  induction V using Opposite.rec with
  | _ V =>
    let a : M.val.presheaf.obj (op V) ⟶ N.val.presheaf.obj (op V) :=
      (forget₂ _ AddCommGrpCat).map (f.val.app (op V))
    let b : M.val.presheaf.obj (op V) ⟶ N.val.presheaf.obj (op V) :=
      (forget₂ _ AddCommGrpCat).map (g.val.app (op V))
    let S : Sieve V := {
      arrows := fun _ i => a ≫ N.val.presheaf.map i.op = b ≫ N.val.presheaf.map i.op
      downward_closed := by intro W Z i hi j; simp only [op_comp, Functor.map_comp, ← Category.assoc, hi] }
    have hs : S ∈ (Opens.grothendieckTopology X).over U V := by
      rw [GrothendieckTopology.mem_over_iff]
      intro x hx
      obtain ⟨W,hw,hw'⟩ := basis V.left x hx
      refine ⟨W.1, homOfLE hw', ?_, hw⟩
      rw [Sieve.overEquiv_iff]
      let i : Over.mk (homOfLE hw' ≫ V.hom) ⟶ V := Over.homMk (homOfLE hw')
      change a ≫ N.val.presheaf.map i.op = b ≫ N.val.presheaf.map i.op
      ext t
      exact (PresheafOfModules.naturality_apply f.val i.op t).symm.trans
        ((congrArg (fun p => p (M.val.map i.op t)) (h (Over.mk (homOfLE hw' ≫ V.hom)) W.2)).trans
          (PresheafOfModules.naturality_apply g.val i.op t))
    have e := N.isSheaf.hom_ext ⟨S,hs⟩ a b (fun i => i.hf)
    exact (forget₂ _ AddCommGrpCat).map_injective e

variable {Y : Scheme.{u}} (p : Y ⟶ X)
abbrev q := unitToPushforwardObjUnit.{u} p.toRingCatSheafHom
abbrev K := kernel (q p)
abbrev ev (M : SM X) (V : X.Opens) : ModuleCat Γ(X,V) := M.val.obj (op V)
abbrev k (V : X.Opens) : ev (K p) V →ₗ[Γ(X,V)] Γ(X,V) :=
  ((kernel.ι (q p)).val.app (op V)).hom
lemma krange (V : X.Opens) :
    LinearMap.range (k p V) = RingHom.ker (p.app V).hom := by
  let F := evaluation.{u} X.ringCatSheaf (op V)
  have : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let S := ShortComplex.mk (F.map (kernel.ι (q p))) (F.map (q p))
    (by rw [← F.map_comp, kernel.condition, F.map_zero])
  exact (S.moduleCat_exact_iff_range_eq_ker).mp
    (S.exact_of_f_is_kernel (isLimitOfHasKernelOfPreservesLimit F (q p)))
lemma kinj (V : X.Opens) : Function.Injective (k p V) := by
  let F := evaluation.{u} X.ringCatSheaf (op V)
  exact (ModuleCat.mono_iff_injective (F.map (kernel.ι (q p)))).mp inferInstance

def gens (U : X.Opens) (x : (K p).val.obj (op U)) : ((K p).over U).sections :=
  PresheafOfModules.sectionsMk (fun V => (K p).val.map V.unop.hom.op x)
    (by
      intro A B i
      change (K p).val.map i.unop.left.op _ = _
      rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w])

set_option maxHeartbeats 1600000 in
lemma genepi [QuasiCompact p] (U : X.affineOpens) :
    Epi (((K p).over U.1).freeHomEquiv.symm (gens p U.1)) := by
  constructor
  intro N f g h
  apply extO
  intro V hV
  let W : X.affineOpens := ⟨V.left,hV⟩
  let A : Submodule Γ(X,V.left) (ev (K p) V.left) :=
    LinearMap.eqLocus (f.val.app (op V)).hom (g.val.app (op V)).hom
  have he : ∀ x : (K p).val.obj (op U.1), (K p).val.map V.hom.op x ∈ A := by
    intro x
    have e := congrArg (fun r => (N.freeHomEquiv r x).1 (op V)) h
    change f.val.app (op V) (((((K p).over U.1).freeHomEquiv
      (((K p).over U.1).freeHomEquiv.symm (gens p U.1))) x).1 (op V)) =
      g.val.app (op V) (((((K p).over U.1).freeHomEquiv
      (((K p).over U.1).freeHomEquiv.symm (gens p U.1))) x).1 (op V)) at e
    rw [Equiv.apply_symm_apply] at e
    exact e
  have hl : LinearMap.range (k p V.left) ≤ A.map (k p V.left) := by
    rw [krange, ← p.ker_apply W, ← p.ker.map_ideal (show W ≤ U from leOfHom V.hom),
      p.ker_apply U, ← krange]
    apply Ideal.map_le_iff_le_comap.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_, he x, PresheafOfModules.naturality_apply (kernel.ι (q p)).val V.hom.op x⟩
  ext x
  obtain ⟨y,hy,ey⟩ := hl (LinearMap.mem_range_self (k p V.left) x)
  exact (kinj p _ ey ▸ hy : x ∈ A)

set_option maxHeartbeats 1500000 in
def pres {U : X.Opens} {M : SheafOfModules.{u} (X.ringCatSheaf.over U)}
    {I : Type u} (a : free I ⟶ unit (X.ringCatSheaf.over U))
    (b : unit (X.ringCatSheaf.over U) ⟶ M) (ep : Epi b) (w : a ≫ b = 0)
    (l : ∀ {N : SheafOfModules.{u} (X.ringCatSheaf.over U)}
      (t : unit (X.ringCatSheaf.over U) ⟶ N), a ≫ t = 0 → ∃ z, b ≫ z = t) :
    M.Presentation := by
  have : Epi b := ep
  let e : free (PUnit.{u+1}) ≅ unit.{u} (X.ringCatSheaf.over U) :=
    coproductUniqueIso (fun _ => unit _)
  have hw : (a ≫ e.inv) ≫ e.hom ≫ b = 0 := by simp [w]
  refine presentationOfIsCokernelFree _ _ hw ?_
  refine CokernelCofork.IsColimit.ofπ' _ _ (fun {N} t ht => ?_)
  let h := l (e.inv ≫ t) (by rwa [← Category.assoc])
  let z := h.choose
  have hz : b ≫ z = _ := h.choose_spec
  exact ⟨z, by simp [hz]⟩

lemma oqc (X : Scheme.{u}) : (O X).IsQuasicoherent := by
  refine QuasicoherentData.isQuasicoherent (M := O X) (QuasicoherentData.mk (M := O X) X.affineOpens (fun U => U.1) (cover X) (fun U => ?_))
  exact pres (M := unit.{u} (X.ringCatSheaf.over U.1)) (U := U.1) (I := PUnit.{u+1}) 0 (𝟙 (unit.{u} (X.ringCatSheaf.over U.1))) (by constructor; intro Z g h H; exact (Category.id_comp g).symm.trans (H.trans (Category.id_comp h))) (Category.comp_id _) (fun t _ => ⟨t,Category.id_comp _⟩)

abbrev Q := cokernel (kernel.ι (q p))
abbrev b : O X ⟶ Q p := cokernel.π _
set_option maxHeartbeats 1800000 in
lemma qqc [QuasiCompact p] : (Q p).IsQuasicoherent := by
  refine QuasicoherentData.isQuasicoherent (M := Q p) (QuasicoherentData.mk (M := Q p) X.affineOpens (fun U => U.1) (cover X) (fun U => ?_))
  let F := overFunctor.{u} X.ringCatSheaf U.1
  have : F.IsLeftAdjoint := by unfold F overFunctor; infer_instance
  have : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let a := ((K p).over U.1).freeHomEquiv.symm (gens p U.1)
  have : Epi a := genepi p U
  have : Epi (b p) := by unfold b; infer_instance
  have ep : Epi (F.map (b p)) := by infer_instance
  refine pres (M := F.obj (Q p)) (U := U.1) (a ≫ F.map (kernel.ι (q p))) (F.map (b p)) ep ?_ ?_
  · erw [Category.assoc, ← F.map_comp, show kernel.ι (q p) ≫ b p = 0 from cokernel.condition _, F.map_zero, comp_zero]
  · intro N t ht
    erw [Category.assoc] at ht
    have ht' : F.map (kernel.ι (q p)) ≫ t = 0 := (cancel_epi a).mp (ht.trans (comp_zero).symm)
    have hc := isColimitOfHasCokernelOfPreservesColimit F (kernel.ι (q p))
    exact ⟨hc.desc (CokernelCofork.ofπ t ht'), hc.fac _ WalkingParallelPair.one⟩

def S (X : Scheme.{u}) : Ideal Γ(X,⊤) := Ideal.span {r : Γ(X,⊤) | IsAffineOpen (X.basicOpen r)}

lemma geom (U : X.affineOpens) (hp : Set.range p = (U.1 : Set X)ᶜ)
    (r : Γ(X,⊤)) (hr : p.app ⊤ r = 0) : r ∈ S X := by
  apply Ideal.subset_span
  change IsAffineOpen (X.basicOpen r)
  have hl : X.basicOpen r ≤ U.1 := by
    intro x hx
    by_contra hn
    obtain ⟨y,rfl⟩ := (show x ∈ Set.range p by rw [hp]; exact hn)
    have hy : y ∈ p ⁻¹ᵁ X.basicOpen r := hx
    rw [Scheme.preimage_basicOpen, hr, Scheme.basicOpen_zero] at hy
    exact hy
  convert! IsAffineOpen.basicOpen U.2 (X.presheaf.map (homOfLE le_top).op r) using 1
  rw [X.basicOpen_res, inf_eq_right.mpr hl]

lemma vanish (U : X.affineOpens) (hp : Set.range p = (U.1 : Set X)ᶜ) :
    (b p).val.app (op U.1) = 0 := by
  have he : p ⁻¹ᵁ U.1 = ⊥ := by
    ext x
    have h : p x ∈ (U.1 : Set X)ᶜ := hp ▸ Set.mem_range_self x
    exact iff_of_false h (fun e => e)
  have hs : Subsingleton Γ(Y,p ⁻¹ᵁ U.1) := by rw [he]; infer_instance
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x ∈ LinearMap.range (k p U.1) := by
    rw [krange]
    exact Subsingleton.elim _ _
  obtain ⟨y,rfl⟩ := hx
  have h : kernel.ι (q p) ≫ b p = 0 := cokernel.condition _
  exact congrArg (fun t => t.val.app (op U.1) y) h

abbrev A (X : Scheme.{u}) : (quasiCoherent X).FullSubcategory := ⟨O X, oqc X⟩
abbrev B (p : Y ⟶ X) [QuasiCompact p] : (quasiCoherent X).FullSubcategory := ⟨Q p, qqc p⟩

set_option maxHeartbeats 1500000 in
lemma factor [QuasiCompact p] [(globalSections X).IsEquivalence]
    (U : X.affineOpens) (hp : Set.range p = (U.1 : Set X)ᶜ)
    {M : (quasiCoherent X).FullSubcategory} (t : A X ⟶ M)
    (ht : ∀ r ∈ S X, (globalSections X).map t r = 0) :
    t.hom.val.app (op U.1) = 0 := by
  let G := globalSections X
  let f : A X ⟶ B p := ObjectProperty.homMk (b p)
  have he : Epi (b p) := by unfold b; infer_instance
  have : Epi f := by
    constructor
    intro N a c h
    apply ObjectProperty.hom_ext
    apply (cancel_epi (b p)).mp
    exact congrArg (fun r => r.hom) h
  have hs := (ModuleCat.epi_iff_surjective (G.map f)).mp (G.map_epi f)
  let d := (G.map f).hom
  have hk : LinearMap.ker d ≤ LinearMap.ker (G.map t).hom := by
    intro r hr
    apply ht
    apply geom p U hp
    let l := cokernel.desc (kernel.ι (q p)) (q p) (kernel.condition _)
    have h : b p ≫ l = q p := cokernel.π_desc _ _ _
    change (q p).val.app (op ⊤) r = 0
    rw [← h]
    change l.val.app (op ⊤) (d r) = 0
    rw [show d r = 0 from hr]
    exact map_zero (l.val.app (op ⊤)).hom
  let e := LinearMap.quotKerEquivOfSurjective d hs
  let z := ModuleCat.ofHom (((LinearMap.ker d).liftQ (G.map t).hom hk).comp e.symm.toLinearMap)
  have h : f ≫ G.preimage z = t := by
    apply G.map_injective
    rw [G.map_comp, G.map_preimage]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((LinearMap.ker d).liftQ (G.map t).hom hk) (e.symm (e (Submodule.Quotient.mk x))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [← h]
  change (b p).val.app (op U.1) ≫ (G.preimage z).hom.val.app (op U.1) = 0
  rw [vanish p U hp, zero_comp]

set_option maxHeartbeats 1300000 in
lemma kill [(globalSections X).IsEquivalence]
    {M : (quasiCoherent X).FullSubcategory} (t : A X ⟶ M)
    (ht : ∀ r ∈ S X, (globalSections X).map t r = 0) :
    (globalSections X).map t = 0 := by
  let a := (forget₂ _ AddCommGrpCat).map (t.hom.val.app (op ⊤))
  have h : a = 0 := by
    refine M.obj.isSheaf.hom_ext ((cover X).cover ⊤) a 0 ?_
    intro i
    obtain ⟨U,⟨j⟩⟩ := i.hf
    let Z : Closeds X := ⟨(U.1 : Set X)ᶜ, U.1.2.isClosed_compl⟩
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    have hp : Set.range I.subschemeι = (U.1 : Set X)ᶜ := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have hv := factor I.subschemeι U hp t ht
    let l : U.1 ⟶ (⊤ : X.Opens) := homOfLE le_top
    rw [show i.f = j ≫ l from Subsingleton.elim _ _, op_comp, Functor.map_comp, ← Category.assoc, zero_comp]
    have ha : a ≫ M.obj.val.presheaf.map l.op = 0 := by
      ext x
      exact (PresheafOfModules.naturality_apply t.hom.val l.op x).symm.trans
        (by rw [hv]; rfl)
    erw [← Category.assoc, ha]
  exact (forget₂ (ModuleCat Γ(X,⊤)) AddCommGrpCat).map_injective h

end
end OMA_Helpers

open OMA_Helpers

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_208422.main := by
  intro X hX
  apply isAffine_of_isAffineOpen_basicOpen {r : Γ(X,⊤) | IsAffineOpen (X.basicOpen r)} _ (fun _ h => h)
  change S X = ⊤
  let G := globalSections X
  let L := ModuleCat.of Γ(X,⊤) (Γ(X,⊤) ⧸ S X)
  let e := G.objObjPreimageIso L
  let m₀ : ModuleCat.of Γ(X,⊤) Γ(X,⊤) ⟶ L := ModuleCat.ofHom (S X).mkQ
  let m : G.obj (A X) ⟶ L := m₀
  let t := G.preimage (m ≫ e.inv)
  have he : G.map t = m ≫ e.inv := G.map_preimage _
  have hz : G.map t = 0 := by
    apply kill
    intro r hr
    rw [he]
    change e.inv.hom ((S X).mkQ r) = 0
    rw [show (S X).mkQ r = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hr]
    exact map_zero _
  have hm : m = 0 := (cancel_mono e.inv).mp (he.symm.trans (hz.trans zero_comp.symm))
  apply top_unique
  intro r _
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact congrArg (fun z => z.hom r) hm
