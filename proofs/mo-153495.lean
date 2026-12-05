import OMAStatements.S_mo_153495
import Mathlib
open OMA.S_mo_153495
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace IsLocalRing
universe u

open scoped AlgebraicGeometry
namespace OMA.Mo153495

lemma artinianPower (S : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (n : ℕ) :
    IsArtinianRing (S ⧸ maximalIdeal S ^ (n + 1)) := by
  let I := maximalIdeal S ^ (n + 1)
  have hle : I ≤ maximalIdeal S := Ideal.pow_le_self (Nat.succ_ne_zero n)
  have : Nontrivial (S ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hle)
  have : IsNoetherianRing (S ⧸ I) :=
    isNoetherianRing_of_surjective S _ _ Ideal.Quotient.mk_surjective
  letI : IsLocalRing (S ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hm : maximalIdeal (S ⧸ I) = (maximalIdeal S).map (Ideal.Quotient.mk I) := by
    let q := Ideal.Quotient.mk I
    have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
    rw [← maximalIdeal_comap q, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  have hpow : maximalIdeal (S ⧸ I) ^ (n + 1) = 0 := by
    rw [hm, ← Ideal.map_pow, Ideal.zero_eq_bot]
    exact Ideal.map_quotient_self I
  exact (isArtinianRing_iff_isNilpotent_maximalIdeal (S ⧸ I)).mpr ⟨_, hpow⟩

lemma eq_of_quotientPowers (S : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {a b : S} (h : ∀ n : ℕ, Ideal.Quotient.mk (maximalIdeal S ^ (n + 1)) a =
      Ideal.Quotient.mk (maximalIdeal S ^ (n + 1)) b) : a = b := by
  apply sub_eq_zero.mp
  have hz : a - b ∈ ⨅ n : ℕ, maximalIdeal S ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    cases n with
    | zero => simp
    | succ n =>
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, h n, sub_self]
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top,
    Ideal.mem_bot] at hz

lemma restrictIdeal {X : Scheme.{u}} (J : X.IdealSheafData)
    [IsLocallyNoetherian X] [X.IsSeparated] {z : X} (U : X.affineOpens)
    (hz : z ∈ (U : X.Opens))
    (h : ∀ s ∈ J.ideal U, X.presheaf.germ U z hz s = 0) :
    ∃ V : X.Opens, z ∈ V ∧ J ≤ V.ι.ker := by
  classical
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (J.ideal U)
  have he (s : Γ(X, U)) (hs : s ∈ t) :
      ∃ (W : X.Opens) (l : W ≤ U), z ∈ W ∧ X.presheaf.map (homOfLE l).op s = 0 := by
    have hs' : s ∈ J.ideal U := ht ▸ Ideal.subset_span hs
    obtain ⟨W, l, hzW, hsW⟩ :=
      X.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero U s ⟨z, hz⟩ (h s hs')
    exact ⟨W, l.le, hzW, hsW⟩
  have hall (t' : Finset Γ(X, U)) (ht' : t' ⊆ t) :
      ∃ (W : X.Opens) (l : W ≤ U), z ∈ W ∧
        ∀ s ∈ t', X.presheaf.map (homOfLE l).op s = 0 := by
    induction t' using Finset.induction_on with
    | empty => exact ⟨U, le_rfl, hz, by simp⟩
    | @insert s t' hs ih =>
      obtain ⟨V, hVU, hzV, hV⟩ := ih (fun a ha => ht' (Finset.mem_insert_of_mem ha))
      obtain ⟨W, hWU, hzW, hW⟩ := he s (ht' (Finset.mem_insert_self _ _))
      refine ⟨V ⊓ W, inf_le_left.trans hVU, ⟨hzV, hzW⟩, ?_⟩
      intro a ha
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · have heq : homOfLE (inf_le_left.trans hVU : V ⊓ W ≤ U) =
            homOfLE (inf_le_right : V ⊓ W ≤ W) ≫ homOfLE hWU := Subsingleton.elim _ _
        rw [heq, op_comp, Functor.map_comp, CommRingCat.comp_apply, hW, map_zero]
      · have heq : homOfLE (inf_le_left.trans hVU : V ⊓ W ≤ U) =
            homOfLE (inf_le_left : V ⊓ W ≤ V) ≫ homOfLE hVU := Subsingleton.elim _ _
        rw [heq, op_comp, Functor.map_comp, CommRingCat.comp_apply, hV _ ha, map_zero]
  obtain ⟨W, hWU, hzW, hW⟩ := hall t (fun _ h => h)
  obtain ⟨V, hV, hzV, hVW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hzW
  let V' : X.affineOpens := ⟨V, hV⟩
  have hVU : V' ≤ U := hVW.trans hWU
  have hzero : J.ideal V' = ⊥ := by
    rw [← J.map_ideal hVU, Ideal.map_eq_bot_iff_le_ker, ← ht, Ideal.span_le]
    intro a ha
    change X.presheaf.map (homOfLE hVU).op a = 0
    have heq : (homOfLE hVU).op = (homOfLE hWU).op ≫ (homOfLE hVW).op :=
      Subsingleton.elim _ _
    rw [heq, Functor.map_comp, CommRingCat.comp_apply, hW a ha, map_zero]
  refine ⟨V, hzV, fun T => ?_⟩
  let Q : X.Opens := (Scheme.Opens.ι V) ''ᵁ ((Scheme.Opens.ι V) ⁻¹ᵁ (T : X.Opens))
  have hQ : Q = (T : X.Opens) ⊓ V := by
    ext x
    constructor
    · rintro ⟨⟨y, hyv⟩, hyt, rfl⟩
      exact ⟨hyt, hyv⟩
    · rintro ⟨hxt, hxv⟩
      exact ⟨⟨x, hxv⟩, hxt, rfl⟩
  let P : X.affineOpens := ⟨Q, hQ.symm ▸ T.property.inf hV⟩
  have hpv : P ≤ V' := by
    change Q ≤ V
    rw [hQ]
    exact inf_le_right
  have hpt : P ≤ T := by
    change Q ≤ (T : X.Opens)
    rw [hQ]
    exact inf_le_left
  have hP : J.ideal P = ⊥ := by
    rw [← J.map_ideal hpv, hzero, Ideal.map_bot]
  intro a ha
  have hz' := J.ideal_le_comap_ideal hpt ha
  rw [(Scheme.Opens.ι V).ker_apply, RingHom.mem_ker, Scheme.Opens.ι_app]
  exact Ideal.mem_bot.mp (hP ▸ hz')

lemma formalGerm {k : Type u} [Field k]
    {X Y : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of k))
    (e : Spec (CommRingCat.of k) ⟶ X) (he : e ≫ a = 𝟙 _)
    (i : Y ⟶ X) (z : X) (hz : z = e (closedPoint k))
    [IsNoetherianRing (X.presheaf.stalk z)]
    (H : ∀ (R : Type u) [CommRing R] [Algebra k R] [IsLocalRing R] [IsArtinianRing R]
      (r : R →ₐ[k] k) (v : Spec (CommRingCat.of R) ⟶ X),
      v ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k R)) →
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = e →
      ∃ l : Spec (CommRingCat.of R) ⟶ Y, l ≫ i = v)
    (U : X.affineOpens) (hzU : z ∈ (U : X.Opens)) :
    ∀ s ∈ i.ker.ideal U, X.presheaf.germ U z hzU s = 0 := by
  intro s hs
  let S := X.presheaf.stalk z
  let b : S ⟶ CommRingCat.of k := eqToHom (congrArg (fun x => X.presheaf.stalk x) hz) ≫
    Scheme.stalkClosedPointTo e
  have hb : Spec.map b ≫ X.fromSpecStalk z = e := by
    subst z
    simpa [b] using Scheme.Spec_stalkClosedPointTo_fromSpecStalk e
  have hbLocal : IsLocalHom b.hom := by
    subst z
    simpa [b] using (inferInstance : IsLocalHom (Scheme.stalkClosedPointTo e).hom)
  let c := Spec.preimage (X.fromSpecStalk z ≫ a)
  have hc : Spec.map c = X.fromSpecStalk z ≫ a := Spec.map_preimage _
  have hcb : c ≫ b = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hc, ← Category.assoc, hb, he, Spec.map_id]
  letI : Algebra k S := c.hom.toAlgebra
  let b' : S →ₐ[k] k :=
    { toRingHom := b.hom
      commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcb) x }
  have hk (x : S) (hx : x ∈ maximalIdeal S) : b' x = 0 := by
    rw [← maximalIdeal_comap b.hom, maximalIdeal_eq_bot] at hx
    exact hx
  apply eq_of_quotientPowers S
  intro n
  let I := maximalIdeal S ^ (n + 1)
  have hle : I ≤ maximalIdeal S := Ideal.pow_le_self (Nat.succ_ne_zero n)
  have : Nontrivial (S ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hle)
  have : IsLocalRing (S ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (S ⧸ I) := artinianPower S n
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hq : IsLocalHom q.hom := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let r : (S ⧸ I) →ₐ[k] k := Ideal.Quotient.liftₐ I b' (fun x hx => hk x (hle hx))
  let v := Spec.map q ≫ X.fromSpecStalk z
  have hv : v ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k (S ⧸ I))) := by
    rw [Category.assoc, ← hc, ← Spec.map_comp]
    rfl
  have hred : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = e := by
    rw [← Category.assoc, ← Spec.map_comp]
    exact hb
  obtain ⟨l, hl⟩ := H (S ⧸ I) r v hv hred
  have hvz : v (closedPoint (S ⧸ I)) = z := by
    change X.fromSpecStalk z (PrimeSpectrum.comap q.hom (closedPoint (S ⧸ I))) = z
    have hh : PrimeSpectrum.comap q.hom (closedPoint (S ⧸ I)) = closedPoint S :=
      comap_closedPoint q.hom
    exact (congrArg (fun x : PrimeSpectrum S => X.fromSpecStalk z x) hh).trans
      Scheme.fromSpecStalk_closedPoint
  have hs0 : v.app U s = 0 := by
    rw [← hl, Scheme.Hom.comp_app]
    change l.app (i ⁻¹ᵁ (U : X.Opens)) (i.app U s) = 0
    rw [(show i.app U s = 0 from i.ideal_ker_le U hs), map_zero]
  have hvU : v (closedPoint (S ⧸ I)) ∈ (U : X.Opens) := hvz.symm ▸ hzU
  have hm := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk q U hvU
  have hm' := congrArg (fun f : Γ(X, U) ⟶ CommRingCat.of (S ⧸ I) => f s) hm
  change (Scheme.stalkClosedPointTo v) (X.presheaf.germ U _ hvU s) =
    q (X.presheaf.germ U z hzU s) at hm'
  have hz0 : (Scheme.stalkClosedPointTo v) (X.presheaf.germ U _ hvU s) = 0 := by
    have h := Scheme.germ_stalkClosedPointTo v U hvU
    have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) s
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h'
    exact h'.trans (by rw [show (v.app U).hom s = 0 from hs0, map_zero])
  rw [map_zero]
  exact hm'.symm.trans hz0

open MonoidalCategory SemiCartesianMonoidalCategory CartesianMonoidalCategory

lemma translate_comm {S : Scheme.{u}} {A : Over S} [GrpObj A]
    (f : A ⟶ A) [IsMonHom f] (a : 𝟙_ (Over S) ⟶ A) (ha : a ≫ f = a) :
    (GrpObj.mulRight a).hom ≫ f = f ≫ (GrpObj.mulRight a).hom := by
  change (lift (𝟙 A) (toUnit A ≫ a) ≫ MonObj.mul) ≫ f =
    f ≫ lift (𝟙 A) (toUnit A ≫ a) ≫ MonObj.mul
  simp only [Category.assoc, IsMonHom.mul_hom, lift_map_assoc, comp_lift_assoc,
    Category.id_comp, Category.comp_id, ha, comp_toUnit_assoc]

lemma translate_one {S : Scheme.{u}} {A : Over S} [GrpObj A]
    (a : 𝟙_ (Over S) ⟶ A) :
    MonObj.one ≫ (GrpObj.mulRight a).hom = a := by
  change MonObj.one ≫ lift (𝟙 A) (toUnit A ≫ a) ≫ MonObj.mul = a
  rw [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc]
  have h : toUnit (𝟙_ (Over S)) = 𝟙 _ := toUnit_unique _ _
  have ho : (MonObj.one (X := A)) = toUnit (𝟙_ (Over S)) ≫ MonObj.one := by rw [h, Category.id_comp]
  calc
    _ = lift (toUnit (𝟙_ (Over S)) ≫ MonObj.one) (toUnit (𝟙_ (Over S)) ≫ a) ≫
        MonObj.mul := by rw [← ho]
    _ = a := by rw [MonObj.lift_comp_one_left, h, Category.id_comp]

lemma globalFixed {k : Type u} [Field k] [IsAlgClosed k]
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom] [ConnectedSpace A.left]
    (f : A ⟶ A) [IsMonHom f]
    (U : A.left.Opens) (hU : (MonObj.one (X := A)).left (closedPoint k) ∈ U)
    (hfix : U.ι ≫ f.left = U.ι) :
    f = 𝟙 A := by
  let i := equalizer.ι f (𝟙 A)
  have hi : i ≫ f = i := by
    simpa [i] using equalizer.condition f (𝟙 A)
  have hi' : i.left ≫ f.left = i.left := congrArg Over.Hom.left hi
  let F : Set A.left := Set.range i.left
  have hF : IsClosed F := i.left.isClosedEmbedding.isClosed_range
  let W : Set A.left := {z | ∃ V : A.left.Opens, z ∈ V ∧ V.ι ≫ f.left = V.ι}
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨V, hzV, hv⟩
    exact Filter.mem_of_superset (V.isOpen.mem_nhds hzV) (fun x hx => ⟨V, hx, hv⟩)
  have hWF : W ⊆ F := by
    rintro z ⟨V, hzV, hv⟩
    let j : Over.mk (V.ι ≫ A.hom) ⟶ A := Over.homMk V.ι
    have hj : j ≫ f = j ≫ 𝟙 A := by
      ext1
      exact hv
    let l := equalizer.lift j hj
    have hl : l.left ≫ i.left = V.ι := congrArg Over.Hom.left (equalizer.lift_ι j hj)
    exact ⟨l.left ⟨z, hzV⟩, by
      have hh := congrArg (fun g : (V : Scheme) ⟶ A.left => g ⟨z, hzV⟩) hl
      exact hh⟩
  have hFW : ∀ z ∈ F, IsClosed ({z} : Set A.left) → z ∈ W := by
    rintro z ⟨x, rfl⟩ hx
    let a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A :=
      Over.homMk (pointOfClosedPoint A.hom (i.left x) hx) (pointOfClosedPoint_comp A.hom _ hx)
    have ha : a.left (closedPoint k) = i.left x :=
      pointOfClosedPoint_apply A.hom _ hx _
    have haf : a ≫ f = a := by
      ext1
      apply ext_of_apply_closedPoint_eq A.hom
      · exact Over.w (a ≫ f)
      · exact Over.w a
      · change f.left (a.left (closedPoint k)) = a.left (closedPoint k)
        rw [ha]
        exact congrArg (fun g : (equalizer f (𝟙 A)).left ⟶ A.left => g x) hi'
    let t := GrpObj.mulRight a
    have ht : t.hom.left ≫ f.left = f.left ≫ t.hom.left :=
      congrArg Over.Hom.left (translate_comm f a haf)
    have hta : (MonObj.one (X := A)).left ≫ t.hom.left = a.left :=
      congrArg Over.Hom.left (translate_one a)
    let j := U.ι ≫ t.hom.left
    have : IsIso t.hom.left := inferInstanceAs (IsIso ((Over.forget _).map t.hom))
    have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (U.ι ≫ t.hom.left))
    have hjf : j ≫ f.left = j := by
      change (U.ι ≫ t.hom.left) ≫ f.left = _
      rw [Category.assoc, ht, ← Category.assoc, hfix]
    let V := j.opensRange
    have hzV : i.left x ∈ V := by
      change i.left x ∈ (V : Set A.left)
      rw [show (V : Set A.left) = Set.range j from j.coe_opensRange]
      refine ⟨⟨_, hU⟩, ?_⟩
      change t.hom.left ((MonObj.one (X := A)).left (closedPoint k)) = i.left x
      exact (congrArg (fun g : Spec (CommRingCat.of k) ⟶ A.left => g (closedPoint k)) hta).trans ha
    have hr : Set.range V.ι ⊆ Set.range j := by
      rw [Scheme.Opens.range_ι, j.coe_opensRange]
    let l := IsOpenImmersion.lift j V.ι hr
    refine ⟨V, hzV, ?_⟩
    rw [← IsOpenImmersion.lift_fac j V.ι hr, Category.assoc, hjf]
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  have hdiff : IsClosed (F \ W) := hF.inter hW.isClosed_compl
  have hnone : (F \ W) ∩ closedPoints A.left = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨hz, hn⟩, hc⟩
    exact hn (hFW z hz hc)
  have hempty := JacobsonSpace.closure_inter_closedPoints_eq_closure hdiff.isLocallyClosed
  rw [hnone, closure_empty, hdiff.closure_eq] at hempty
  have heq : F = W := Set.Subset.antisymm (by
    intro z hz
    by_contra hn
    have hh : z ∈ F \ W := ⟨hz, hn⟩
    rw [← hempty] at hh
    exact hh) hWF
  have htop : F = Set.univ := (show IsClopen F from ⟨hF, heq ▸ hW⟩).eq_univ
    ⟨_, hWF ⟨U, hU, hfix⟩⟩
  have hall (z : A.left) : z ∈ W := by rw [← heq, htop]; trivial
  ext1
  apply Scheme.hom_ext_of_forall
  intro z
  obtain ⟨V, hz, hv⟩ := hall z
  exact ⟨V, hz, by simpa using hv⟩

end OMA.Mo153495

open OMA.Mo153495

theorem OMA.solution : type_of% @OMA.S_mo_153495.main := by
  intro k _ _ p _ _ A _ _ _ _ _ f _ H
  classical
  apply Iso.ext
  change f.hom = 𝟙 A
  let e := (MonObj.one (X := A)).left
  let z := e (closedPoint k)
  let i := equalizer.ι f.hom (𝟙 A)
  have he : e ≫ A.hom = 𝟙 _ := Over.w (MonObj.one (X := A))
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : A.left.IsSeparated := ⟨by
    have hh : IsSeparated (A.hom ≫ terminal.from (Spec (CommRingCat.of k))) := inferInstance
    rwa [terminal.comp_from] at hh⟩
  have hh : ∀ (R : Type _) [CommRing R] [Algebra k R] [IsLocalRing R] [IsArtinianRing R]
      (r : R →ₐ[k] k) (v : Spec (CommRingCat.of R) ⟶ A.left),
      v ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) →
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = e →
      ∃ l : Spec (CommRingCat.of R) ⟶ (equalizer f.hom (𝟙 A)).left, l ≫ i.left = v := by
    intro R _ _ _ _ r v hv hr
    let x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶ A := Over.homMk v hv
    have hx : x ≫ f.hom = x ≫ 𝟙 A := by simpa only [Category.comp_id] using H R r x hr
    exact ⟨(equalizer.lift x hx).left, congrArg Over.Hom.left (equalizer.lift_ι x hx)⟩
  obtain ⟨U, hU, hzU, -⟩ := Opens.isBasis_iff_nbhd.mp A.left.isBasis_affineOpens
    (show z ∈ (⊤ : A.left.Opens) from trivial)
  have hg := formalGerm A.hom e he i.left z rfl hh ⟨U, hU⟩ hzU
  obtain ⟨V, hzV, hV⟩ := restrictIdeal i.left.ker ⟨U, hU⟩ hzU hg
  have hi : IsClosedImmersion i.left := inferInstanceAs
    (IsClosedImmersion (equalizer.ι f.hom (𝟙 A)).left)
  let l := IsClosedImmersion.lift i.left V.ι hV
  have hl : l ≫ i.left = V.ι := IsClosedImmersion.lift_fac i.left V.ι hV
  have hif : i.left ≫ f.hom.left = i.left := by
    simpa [i] using congrArg Over.Hom.left (equalizer.condition f.hom (𝟙 A))
  apply globalFixed A f.hom V hzV
  rw [← hl, Category.assoc, hif]
