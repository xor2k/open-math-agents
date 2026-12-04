import OMAStatements.S_mo_263722
open OMA.S_mo_263722
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CategoryTheory.Limits

universe u

namespace MO263722

abbrev structureRing (X : Scheme.{u}) : Sheaf (Opens.grothendieckTopology X) RingCat.{u} :=
  X.ringCatSheaf

abbrev mods (X : Scheme.{u}) := SheafOfModules.{u} (structureRing X)

noncomputable abbrev lin (X : Scheme.{u}) :=
  PresheafOfModules.free (structureRing X).obj ⋙
    PresheafOfModules.sheafification (𝟙 (structureRing X).obj)

noncomputable abbrev linAdj (X : Scheme.{u}) :=
  (PresheafOfModules.freeAdjunction (structureRing X).obj).comp
    (PresheafOfModules.sheafificationAdjunction (𝟙 (structureRing X).obj))

lemma lin_bij (X : Scheme.{u}) {P Q : X.Opensᵒᵖ ⥤ Type u} (f : P ⟶ Q)
    (h : (Opens.grothendieckTopology X).W f) (M : mods X) :
    Function.Bijective (fun g : (lin X).obj Q ⟶ M => (lin X).map f ≫ g) := by
  let a := linAdj X
  have H := h _ (((sheafCompose (Opens.grothendieckTopology X)
    (forget AddCommGrpCat)).obj ((SheafOfModules.toSheaf (structureRing X)).obj M)).property)
  refine ⟨?_, ?_⟩
  · intro g k hg
    apply (a.homEquiv Q M).injective
    apply H.injective
    exact (a.homEquiv_naturality_left f g).symm.trans
      ((congrArg (a.homEquiv P M) hg).trans (a.homEquiv_naturality_left f k))
  · intro g
    obtain ⟨k, hk⟩ := H.surjective (a.homEquiv P M g)
    refine ⟨(a.homEquiv Q M).symm k, (a.homEquiv P M).injective ?_⟩
    change a.homEquiv P M ((lin X).map f ≫ (a.homEquiv Q M).symm k) = _
    exact (a.homEquiv_naturality_left f _).trans
      ((congrArg (fun z => f ≫ z) ((a.homEquiv Q M).apply_symm_apply k)).trans hk)

lemma lin_iso (X : Scheme.{u}) {P Q : X.Opensᵒᵖ ⥤ Type u} (f : P ⟶ Q)
    (h : (Opens.grothendieckTopology X).W f) : IsIso ((lin X).map f) := by
  obtain ⟨g, hg⟩ := (lin_bij X f h ((lin X).obj P)).surjective (𝟙 _)
  change (lin X).map f ≫ g = 𝟙 _ at hg
  refine ⟨⟨g, hg, (lin_bij X f h ((lin X).obj Q)).injective ?_⟩⟩
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

abbrev supportSheaf (X : Scheme.{u}) (V : X.Opens) : TopCat.Sheaf (Type u) X :=
  ⟨yoneda.obj V, by
    apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types (X := X)
    intro ι U sf hc
    exact ⟨homOfLE (iSup_le (fun i => leOfHom (sf i))),
      (fun i => by apply @Subsingleton.elim (U i ⟶ V)),
      (fun s hs => by apply @Subsingleton.elim ((⨆ i, U i) ⟶ V))⟩⟩

def piece (X : Scheme.{u}) (V : ℕ → X.Opens) : X.Opensᵒᵖ ⥤ Type u where
  obj U := {n : ULift.{u} ℕ // U.unop ≤ V n.down}
  map f := ↾fun n => ⟨n.1, (leOfHom f.unop).trans n.2⟩

def pieceToSupport (X : Scheme.{u}) (V : ℕ → X.Opens) :
    piece X V ⟶ (supportSheaf X (⨆ n, V n)).obj where
  app U := ↾fun n => homOfLE (n.2.trans (le_iSup V n.1.down))

lemma pieceToSupport_W (X : Scheme.{u}) (V : ℕ → X.Opens)
    (hd : ∀ i j, i ≠ j → Disjoint (V i) (V j)) :
    (Opens.grothendieckTopology X).W (pieceToSupport X V) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · constructor
    intro U a b hab x hx
    refine ⟨U.unop, 𝟙 _, ?_, hx⟩
    change a = b
    apply Subtype.ext
    apply ULift.ext
    by_contra hn
    have hh : V a.1.down ⊓ V b.1.down ≤ ⊥ := (hd _ _ hn).le_bot
    exact hh ⟨a.2 hx, b.2 hx⟩
  · apply (TopCat.Presheaf.isLocallySurjective_iff _).2
    intro U t x hx
    obtain ⟨n, hn⟩ := Opens.mem_iSup.mp ((leOfHom t) hx)
    exact ⟨U ⊓ V n, inf_le_left, ⟨⟨⟨n⟩, inf_le_right⟩, by apply @Subsingleton.elim (U ⊓ V n ⟶ _)⟩, ⟨hx, hn⟩⟩

abbrev constP (X : Scheme.{u}) (I : Type u) : X.Opensᵒᵖ ⥤ Type u :=
  (Functor.const _).obj I

def both (X : Scheme.{u}) (V W : ℕ → X.Opens) : X.Opensᵒᵖ ⥤ Type u where
  obj U := Sum ((piece X V).obj U) ((piece X W).obj U)
  map f := ↾Sum.map ((piece X V).map f) ((piece X W).map f)
  map_id U := by ext s; cases s <;> rfl
  map_comp f g := by ext s; cases s <;> rfl

def incl (X : Scheme.{u}) (V W : ℕ → X.Opens) : piece X V ⟶ both X V W where
  app U := ↾Sum.inl

def bothToConst (X : Scheme.{u}) (V W : ℕ → X.Opens) :
    both X V W ⟶ constP X (ULift.{u} ℕ) where
  app U := ↾Sum.elim Subtype.val Subtype.val
  naturality U U' f := by ext s; cases s <;> rfl

lemma both_W (X : Scheme.{u}) (V W : ℕ → X.Opens)
    (hc : ∀ n, (W n : Set X) = (V n : Set X)ᶜ) :
    (Opens.grothendieckTopology X).W (bothToConst X V W) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · constructor
    intro U a b hab x hx
    refine ⟨U.unop, 𝟙 _, ?_, hx⟩
    suffices a = b by subst b; rfl
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext hab)
      | inr b =>
        have e : a.1 = b.1 := hab
        have h := b.2 hx
        rw [← e] at h
        change x ∈ (W a.1.down : Set X) at h
        rw [hc] at h
        exact False.elim (h (a.2 hx))
    | inr a =>
      cases b with
      | inl b =>
        have e : a.1 = b.1 := hab
        have h := a.2 hx
        rw [e] at h
        change x ∈ (W b.1.down : Set X) at h
        rw [hc] at h
        exact False.elim (h (b.2 hx))
      | inr b => exact congrArg Sum.inr (Subtype.ext hab)
  · apply (TopCat.Presheaf.isLocallySurjective_iff _).2
    intro U n x hx
    by_cases h : x ∈ V n.down
    · exact ⟨U ⊓ V n.down, inf_le_left, ⟨Sum.inl ⟨n, inf_le_right⟩, rfl⟩, ⟨hx,h⟩⟩
    · exact ⟨U ⊓ W n.down, inf_le_left, ⟨Sum.inr ⟨n, inf_le_right⟩, rfl⟩,
        ⟨hx, by change x ∈ (W n.down : Set X); rw [hc]; exact h⟩⟩

noncomputable def proj (X : Scheme.{u}) (V W : ℕ → X.Opens) :
    (PresheafOfModules.free (structureRing X).obj).obj (both X V W) ⟶
    (PresheafOfModules.free (structureRing X).obj).obj (piece X V) :=
  PresheafOfModules.freeHomEquiv.symm {
    app U := ↾Sum.elim ModuleCat.freeMk (fun _ => 0)
    naturality U U' f := by
      ext s
      cases s with
      | inl s =>
        exact congrArg (fun t => (ConcreteCategory.hom t) s)
          ((PresheafOfModules.freeAdjunctionUnit (structureRing X).obj (piece X V)).naturality f)
      | inr s =>
        change 0 = ConcreteCategory.hom ((PresheafOfModules.freeObj
          (R := (structureRing X).obj) (piece X V)).presheaf.map f) 0
        exact (map_zero _).symm }

lemma incl_proj (X : Scheme.{u}) (V W : ℕ → X.Opens) :
    (PresheafOfModules.free (structureRing X).obj).map (incl X V W) ≫ proj X V W = 𝟙 _ := by
  let a := PresheafOfModules.freeAdjunction (structureRing X).obj
  apply (a.homEquiv (piece X V) _).injective
  rw [a.homEquiv_naturality_left]
  dsimp only [a]
  simp only [PresheafOfModules.freeAdjunction_homEquiv]
  unfold proj
  refine (congrArg (fun t => incl X V W ≫ t) (Equiv.apply_symm_apply _ _)).trans ?_
  ext U s
  rfl

def constEquiv (X : Scheme.{u}) (I : Type u) (M : mods X) :
    (constP X I ⟶ M.val.presheaf ⋙ forget AddCommGrpCat) ≃ (I → M.sections) where
  toFun t i := ⟨fun U => t.app U i, fun {_ _} f => by
    exact (congrArg (fun k => (ConcreteCategory.hom k) i) (t.naturality f)).symm⟩
  invFun s := {
    app U := ↾fun i => (s i).1 U
    naturality U U' f := by ext i; exact ((s i).2 f).symm }
  left_inv t := by ext U i; rfl
  right_inv s := rfl

noncomputable abbrev linConstEquiv (X : Scheme.{u}) (I : Type u) (M : mods X) :
    ((lin X).obj (constP X I) ⟶ M) ≃ (I → M.sections) :=
  ((linAdj X).homEquiv _ _).trans (constEquiv X I M)

lemma linConstEquiv_comp (X : Scheme.{u}) (I : Type u) {M N : mods X}
    (f : (lin X).obj (constP X I) ⟶ M) (g : M ⟶ N) :
    linConstEquiv X I N (f ≫ g) =
      fun i => SheafOfModules.sectionsMap g (linConstEquiv X I M f i) := by
  have h := (linAdj X).homEquiv_naturality_right f g
  change constEquiv X I N ((linAdj X).homEquiv _ _ (f ≫ g)) = _
  rw [h]
  rfl

noncomputable def freeIso (X : Scheme.{u}) (I : Type u) :
    SheafOfModules.free (R := (structureRing X)) I ≅ (lin X).obj (constP X I) := by
  let A : mods X := SheafOfModules.free I
  let B : mods X := (lin X).obj (constP X I)
  let e (M : mods X) : (A ⟶ M) ≃ (B ⟶ M) :=
    (SheafOfModules.freeHomEquiv M).trans (linConstEquiv X I M).symm
  have he {M N : mods X} (f : A ⟶ M) (g : M ⟶ N) :
      e N (f ≫ g) = e M f ≫ g := by
    apply (linConstEquiv X I N).injective
    trans (fun i => SheafOfModules.sectionsMap g (SheafOfModules.freeHomEquiv M f i))
    · change linConstEquiv X I N ((linConstEquiv X I N).symm _) = _
      rw [Equiv.apply_symm_apply]
      funext i
      exact SheafOfModules.freeHomEquiv_comp_apply f g i
    · refine Eq.trans ?_ (linConstEquiv_comp X I (e M f) g).symm
      exact congrArg (fun s : I → M.sections => fun i => SheafOfModules.sectionsMap g (s i))
        ((linConstEquiv X I M).apply_symm_apply _).symm
  let h := (e B).symm (𝟙 B)
  let k := e A (𝟙 A)
  have hh : e B h = 𝟙 B := (e B).apply_symm_apply _
  have hk : h ≫ k = 𝟙 A := (e A).injective (by
    rw [he h k, hh, Category.id_comp])
  exact ⟨h, k, hk, by
    have H := he (𝟙 A) h
    change k ≫ h = 𝟙 B
    rw [Category.id_comp, hh] at H
    exact H.symm⟩

lemma retract_qc (X : Scheme.{u}) (M : mods X) (I : Type u)
    (i : M ⟶ SheafOfModules.free (R := structureRing X) I)
    (p : SheafOfModules.free (R := structureRing X) I ⟶ M)
    (h : i ≫ p = 𝟙 M) : M.IsQuasicoherent := by
  let q : SheafOfModules.free (R := (structureRing X)) I ⟶ SheafOfModules.free I := 𝟙 _ - p ≫ i
  have hq : q ≫ p = 0 := by
    change (𝟙 _ - p ≫ i) ≫ p = 0
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, h, Category.comp_id, sub_self]
  apply (SheafOfModules.presentationOfIsCokernelFree q p hq ?_).isQuasicoherent
  refine Cofork.IsColimit.mk _ (fun s => i ≫ s.π) ?_ ?_
  · intro s
    have hs := s.condition
    rw [zero_comp] at hs
    change (𝟙 _ - p ≫ i) ≫ s.π = 0 at hs
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, sub_eq_zero] at hs
    exact hs.symm
  · intro s m hm
    change p ≫ m = s.π at hm
    change m = i ≫ s.π
    rw [← hm, ← Category.assoc, h]
    exact (Category.id_comp m).symm

lemma support_qc (X : Scheme.{u}) (V : ℕ → X.Opens)
    (hd : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hc : ∀ n, IsClopen ((V n : X.Opens) : Set X)) :
    (freeModule X (supportSheaf X (⨆ n, V n))).IsQuasicoherent := by
  let W (n : ℕ) : X.Opens := ⟨(V n : Set X)ᶜ, (hc n).1.isOpen_compl⟩
  let f := pieceToSupport X V
  let g := bothToConst X V W
  have := lin_iso X f (pieceToSupport_W X V hd)
  have := lin_iso X g (both_W X V W (fun _ => rfl))
  let a := asIso ((lin X).map f)
  let b := asIso ((lin X).map g) ≪≫ (freeIso X (ULift.{u} ℕ)).symm
  let S := PresheafOfModules.sheafification (𝟙 (structureRing X).obj)
  have h : (lin X).map (incl X V W) ≫ S.map (proj X V W) = 𝟙 _ := by
    exact (S.map_comp _ _).symm.trans (by rw [incl_proj, S.map_id]; rfl)
  change ((lin X).obj (supportSheaf X (⨆ n, V n)).obj).IsQuasicoherent
  exact retract_qc X _ _
    (a.inv ≫ (lin X).map (incl X V W) ≫ b.hom)
    (b.inv ≫ S.map (proj X V W) ≫ a.hom) (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc ((lin X).map (incl X V W)), h, Category.id_comp, Iso.inv_hom_id])

lemma support_not_constant (X : Scheme.{u}) (V : X.Opens)
    (hV : ¬ IsClosed (V : Set X)) : ¬ IsLocallyConstantSheaf X (supportSheaf X V) := by
  intro h
  obtain ⟨x, hx, hxV⟩ : ∃ x ∈ closure (V : Set X), x ∉ V := by
    by_contra! hh
    exact hV (closure_eq_iff_isClosed.mp (Set.Subset.antisymm hh subset_closure))
  obtain ⟨U, hxU, hU⟩ := h x
  let F := (U.sheafRestrict (C := Type u)).obj (supportSheaf X V)
  obtain ⟨A, ⟨e⟩⟩ := hU.mem_essImage
  let J := Opens.grothendieckTopology U
  let j := U.isOpenEmbedding.functor
  have ha : IsEmpty A := ⟨fun a => by
    have s := e.hom.hom.app (op ⊤) ((toSheafify J ((Functor.const _).obj A)).app (op ⊤) a)
    change j.obj ⊤ ⟶ V at s
    apply hxV
    exact (leOfHom s) (by rwa [Opens.isOpenEmbedding_obj_top])⟩
  have hh := (mem_closure_iff.1 hx) U U.isOpen hxU
  obtain ⟨y, hyU, hyV⟩ := hh
  let W := (Opens.map U.inclusion').obj V
  have t : F.obj.obj (op W) := by
    change j.obj W ⟶ V
    apply homOfLE
    change j.obj ((Opens.map U.inclusion').obj V) ≤ V
    rw [Opens.functor_map_eq_inf]
    exact inf_le_left
  let τ : (Functor.const _).obj A ⟶ ((constantSheaf J (Type u)).obj A).obj :=
    toSheafify J ((Functor.const _).obj A)
  have ht := (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of U) τ).1
    (show Presheaf.IsLocallySurjective J (toSheafify J ((Functor.const _).obj A)) from inferInstance)
  obtain ⟨Z, f, ⟨a, _⟩, _⟩ := ht W (e.inv.hom.app (op W) t) ⟨y, hyU⟩ hyV
  exact ha.false a

abbrev coeff := ULift.{u} (ZMod 2)
abbrev seqRing := ℕ → coeff.{u}
noncomputable abbrev affine : Scheme.{u} := Scheme.Spec.obj (op (CommRingCat.of seqRing.{u}))

def delta (n : ℕ) : seqRing.{u} := fun i => if i = n then 1 else 0

def basic (n : ℕ) : (affine.{u}).Opens := PrimeSpectrum.basicOpen (delta n)

lemma basic_clopen (n : ℕ) : IsClopen ((basic n : (affine.{u}).Opens) : Set affine.{u}) := by
  let e : seqRing.{u} := delta n
  have he : e * (1 - e) = 0 := by
    ext i
    by_cases h : i = n <;> simp [e, delta, h]
  let W : (affine.{u}).Opens := PrimeSpectrum.basicOpen (1 - e)
  have hc : (W : Set affine.{u}) =
      ((basic n : (affine.{u}).Opens) : Set affine.{u})ᶜ := by
    ext x
    change (1 - e ∉ x.asIdeal) ↔ ¬ (e ∉ x.asIdeal)
    have hm := x.isPrime.mem_or_mem (show e * (1 - e) ∈ x.asIdeal from he ▸ x.asIdeal.zero_mem)
    constructor
    · intro h h'
      exact hm.elim h' h
    · intro h h'
      have h1 := x.asIdeal.add_mem (not_not.mp h) h'
      have heq : e + (1 - e) = 1 := by abel
      rw [heq] at h1
      exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have ho : IsOpen ((basic n : (affine.{u}).Opens) : Set affine.{u})ᶜ := hc ▸ W.isOpen
  exact ⟨by simpa only [compl_compl] using ho.isClosed_compl, (basic n).isOpen⟩

lemma basic_disjoint (i j : ℕ) (h : i ≠ j) :
    Disjoint (basic i : (affine.{u}).Opens) (basic j) := by
  have hm : (delta i : seqRing.{u}) * delta j = 0 := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [delta, h]
    · simp [delta, hki]
  change Disjoint (PrimeSpectrum.basicOpen (delta i : seqRing.{u})) (PrimeSpectrum.basicOpen (delta j))
  rw [disjoint_iff, ← PrimeSpectrum.basicOpen_mul, hm, PrimeSpectrum.basicOpen_zero]

lemma basic_nonempty (n : ℕ) : ((basic n : (affine.{u}).Opens) : Set affine.{u}).Nonempty := by
  let x : PrimeSpectrum coeff.{u} := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun _ : ℕ => coeff.{u}) n) x, ?_⟩
  change ¬ (delta n n : coeff.{u}) ∈ (⊥ : Ideal coeff.{u})
  simp [delta]

lemma union_not_closed :
    ¬ IsClosed (((⨆ n, basic n) : (affine.{u}).Opens) : Set affine.{u}) := by
  classical
  intro h
  have hp : CompactSpace affine.{u} :=
    inferInstanceAs (CompactSpace (PrimeSpectrum seqRing.{u}))
  obtain ⟨s, hs⟩ := h.isCompact.elim_finite_subcover
    (fun n => ((basic n : (affine.{u}).Opens) : Set affine.{u}))
    (fun n => (basic n : (affine.{u}).Opens).isOpen)
    (by intro x hx; exact Set.mem_iUnion.2 (Opens.mem_iSup.mp hx))
  obtain ⟨n, hn⟩ := Set.infinite_univ.exists_notMem_finset s
  obtain ⟨x, hx⟩ := basic_nonempty.{u} n
  obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.1 (hs (Opens.mem_iSup.mpr ⟨n, hx⟩))
  exact (basic_disjoint.{u} n m (fun e => hn.2 (e ▸ hm))).le_bot ⟨hx, hxm⟩

end MO263722

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263722.main) := by
  intro h
  exact MO263722.support_not_constant _ _ MO263722.union_not_closed
    (h _ _ (MO263722.support_qc _ _ MO263722.basic_disjoint MO263722.basic_clopen))
