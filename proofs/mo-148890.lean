import OMAStatements.S_mo_148890

open OMA.S_mo_148890
open CategoryTheory CategoryTheory.Limits

universe u

namespace MO148890

abbrev C := CochainComplex AddCommGrpCat.{u} ℤ

open HomologicalComplex

lemma comp_val {X Y Z : AddCommGrpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

lemma zero_val {X Y : AddCommGrpCat.{u}} (x : X) : (0 : X ⟶ Y) x = 0 := rfl

lemma epi_surj {X Y : AddCommGrpCat.{u}} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f :=
  (AddCommGrpCat.epi_iff_surjective f).mp inferInstance

lemma mono_inj {X Y : AddCommGrpCat.{u}} (f : X ⟶ Y) [Mono f] :
    Function.Injective f :=
  (AddCommGrpCat.mono_iff_injective f).mp inferInstance

lemma cycle_zero (M : C) (i j : ℤ) (z : M.cycles i) :
    M.d i j (M.iCycles i z) = 0 := by
  rw [← comp_val, M.iCycles_d, zero_val]

lemma next_int (i : ℤ) : (ComplexShape.up ℤ).next i = i+1 :=
  (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)

noncomputable def cyc (M : C) (i : ℤ) (x : M.X i) (h : M.d i (i+1) x = 0) :
    M.cycles i :=
  (M.sc i).abCyclesIso.inv ⟨x, by
    change M.d i ((ComplexShape.up ℤ).next i) x = 0
    rwa [next_int]⟩

@[simp] lemma cyc_val (M : C) (i : ℤ) (x : M.X i) (h : M.d i (i+1) x = 0) :
    M.iCycles i (cyc M i x h) = x := (M.sc i).abCyclesIso_inv_apply_iCycles _

lemma short_boundary (S : ShortComplex AddCommGrpCat.{u}) (z : S.cycles) :
    S.homologyπ z = 0 ↔ ∃ x : S.X₁, S.f x = S.iCycles z := by
  let e := (colimit.isColimit (parallelPair S.toCycles 0)).coconePointUniqueUpToIso S.homologyIsCokernel
  have he : cokernel.π S.toCycles ≫ e.hom = S.homologyπ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one
  have hex := (ShortComplex.ab_exact_iff _).1 (ShortComplex.cokernelSequence_exact S.toCycles)
  constructor
  · intro hz
    have hz' : cokernel.π S.toCycles z = 0 := by
      apply mono_inj e.hom
      change ((cokernel.π S.toCycles) ≫ e.hom) z = e.hom 0
      rw [he, map_zero]
      exact hz
    obtain ⟨x, hx⟩ := hex z hz'
    change S.toCycles x = z at hx
    refine ⟨x, ?_⟩
    exact (congrArg (fun g : S.X₁ ⟶ S.X₂ => g x) S.toCycles_i).symm.trans
      (congrArg (S.iCycles ·) hx)
  · rintro ⟨x, hx⟩
    have hx' : S.toCycles x = z := by
      apply mono_inj S.iCycles
      change (S.toCycles ≫ S.iCycles) x = _
      rwa [S.toCycles_i]
    rw [← hx', ← comp_val, S.toCycles_comp_homologyπ, zero_val]

lemma boundary (M : C) (i j : ℤ) (h : i+1=j) (z : M.cycles j) :
    M.homologyπ j z = 0 ↔ ∃ x : M.X i, M.d i j x = M.iCycles j z := by
  have hi := (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i j from h)
  subst i
  exact short_boundary (M.sc j) z

abbrev I (H : AddCommGrpCat.{u}) :=
  AddCommGrpCat.of (CharacterModule H → ULift.{u} (AddCircle (1 : ℚ)))

noncomputable def emb (H : AddCommGrpCat.{u}) : H ⟶ I H :=
  AddCommGrpCat.ofHom
    { toFun := fun x c => ULift.up (c x)
      map_zero' := by ext c; simp
      map_add' := by intro x y; ext c; simp }

instance (H : AddCommGrpCat.{u}) : Mono (emb H) := by
  apply (AddCommGrpCat.mono_iff_injective _).2
  apply (injective_iff_map_eq_zero (emb H).hom).2
  intro x hx
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  exact congrArg (fun y : I H => (y c).down) hx

instance (H : AddCommGrpCat.{u}) : Injective (I H) :=
  AddCommGrpCat.injective_of_divisible _

noncomputable abbrev cok (H : AddCommGrpCat.{u}) :=
  AddCommGrpCat.of (I H ⧸ (emb H).hom.range)

noncomputable def proj (H : AddCommGrpCat.{u}) : I H ⟶ cok H :=
  AddCommGrpCat.ofHom (QuotientAddGroup.mk' (emb H).hom.range)

instance (H : AddCommGrpCat.{u}) : Epi (proj H) := by
  exact (AddCommGrpCat.epi_iff_surjective _).2 QuotientAddGroup.mk_surjective

lemma proj_zero (H : AddCommGrpCat.{u}) (x : I H) :
    proj H x = 0 ↔ ∃ t : H, emb H t = x := by
  exact QuotientAddGroup.eq_zero_iff x

noncomputable instance (H : AddCommGrpCat.{u}) : DivisibleBy (cok H) ℤ where
  div x n := proj H (DivisibleBy.div ((epi_surj (proj H) x).choose) n)
  div_cancel x hn := by
    rw [← map_zsmul, DivisibleBy.div_cancel _ hn]
    exact (epi_surj (proj H) x).choose_spec
  div_zero x := by rw [DivisibleBy.div_zero, map_zero]

instance (H : AddCommGrpCat.{u}) : Injective (cok H) :=
  @AddCommGrpCat.injective_of_divisible (cok H) _ (by infer_instance)

lemma exists_extend {X Y T : AddCommGrpCat.{u}} [Injective T]
    (d : X ⟶ Y) (f : X ⟶ T) (h : ∀ x : X, d x = 0 → f x = 0) :
    ∃ b : Y ⟶ T, d ≫ b = f := by
  let r := d.hom.rangeRestrict
  have hr : Function.Surjective r := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let g := AddCommGrpCat.ofHom
    ((r.liftOfSurjective hr) ⟨f.hom, fun x hx => h x (congrArg Subtype.val hx)⟩)
  let m := AddCommGrpCat.ofHom d.hom.range.subtype
  have : Mono m := (AddCommGrpCat.mono_iff_injective m).2 Subtype.val_injective
  refine ⟨Injective.factorThru g m, ?_⟩
  have hd : d = AddCommGrpCat.ofHom r ≫ m := rfl
  calc
    d ≫ Injective.factorThru g m = AddCommGrpCat.ofHom r ≫ g := by
      change (AddCommGrpCat.ofHom r ≫ m) ≫ Injective.factorThru g m = _
      rw [Category.assoc, Injective.comp_factorThru]
    _ = f := by
      ext x
      change ((r.liftOfSurjective hr) _) (r x) = f x
      simp [AddMonoidHom.liftOfSurjective]

noncomputable def pairHom {T A B : AddCommGrpCat.{u}} (f : T ⟶ A) (g : T ⟶ B) :
    T ⟶ AddCommGrpCat.of (A × B) :=
  AddCommGrpCat.ofHom (f.hom.prod g.hom)

noncomputable abbrev HI (M : C.{u}) (i : ℤ) := I (M.homology i)

noncomputable abbrev HC (M : C.{u}) (i : ℤ) := cok (M.homology (i-1))

noncomputable def p (M : C.{u}) (i j : ℤ) (h : i+1=j) : HI M i ⟶ HC M j :=
  eqToHom (congrArg (HI M) (by omega : i = j-1)) ≫ proj (M.homology (j-1))

lemma p_surj (M : C.{u}) (i j : ℤ) (h : i+1=j) : Function.Surjective (p M i j h) := by
  apply Function.Surjective.comp (epi_surj (proj (M.homology (j-1))))
  apply epi_surj

lemma p_zero (M : C.{u}) (i j : ℤ) (h : i+1=j) (x : HI M i) :
    p M i j h x = 0 ↔ ∃ t : M.homology i, emb (M.homology i) t = x := by
  have he : i = j-1 := by omega
  unfold p
  cases he
  exact proj_zero _ x

noncomputable def step (M : C.{u}) (i j : ℤ) (h : i+1=j) :
    AddCommGrpCat.of (HI M i × HC M i) ⟶ AddCommGrpCat.of (HI M j × HC M j) :=
  pairHom 0 (AddCommGrpCat.ofHom ((p M i j h).hom.comp (AddMonoidHom.fst _ _)))

lemma step_val (M : C.{u}) (i j : ℤ) (h : i+1=j) (x : HI M i × HC M i) :
    step M i j h x = (0, p M i j h x.1) := rfl

noncomputable def Q (M : C.{u}) : C.{u} :=
  CochainComplex.of (fun i => AddCommGrpCat.of (HI M i × HC M i))
    (fun i => step M i (i+1) rfl) (by
      intro i
      apply ConcreteCategory.hom_ext
      intro x
      change (0, p M (i+1) (i+1+1) rfl 0) = (0, 0)
      rw [map_zero])

lemma Q_d (M : C.{u}) (i j : ℤ) (h : i+1=j) :
    (Q M).d i j = step M i j h := by
  subst j
  apply CochainComplex.of_d

lemma Q_boundary (M : C.{u}) (i : ℤ) (z : (Q M).cycles i) :
    (Q M).homologyπ i z = 0 ↔ ((Q M).iCycles i z : HI M i × HC M i).1 = 0 := by
  have h : i-1+1=i := by omega
  rw [boundary (Q M) (i-1) i h z, Q_d M (i-1) i h]
  constructor
  · rintro ⟨x, hx⟩
    exact (congrArg Prod.fst hx).symm
  · intro hz
    obtain ⟨x, hx⟩ := p_surj M (i-1) i h ((Q M).iCycles i z).2
    refine ⟨(x, 0), ?_⟩
    exact Prod.ext hz.symm hx

noncomputable def a (M : C.{u}) (i : ℤ) : M.X i ⟶ HI M i :=
  Injective.factorThru (M.homologyπ i ≫ emb (M.homology i)) (M.iCycles i)

lemma a_val (M : C.{u}) (i : ℤ) (z : M.cycles i) :
    a M i (M.iCycles i z) = emb (M.homology i) (M.homologyπ i z) :=
  congrArg (fun g : M.cycles i ⟶ HI M i => g z) (Injective.comp_factorThru _ _)

lemma a_on_boundary (M : C.{u}) (i j : ℤ) (x : M.X i) :
    a M j (M.d i j x) = 0 := by
  have hπ : M.homologyπ j (M.toCycles i j x) = 0 := by
    change (M.toCycles i j ≫ M.homologyπ j) x = 0
    rw [M.toCycles_comp_homologyπ, zero_val]
  have hi : M.iCycles j (M.toCycles i j x) = M.d i j x :=
    congrArg (fun g : M.X i ⟶ M.X j => g x) (M.toCycles_i i j)
  rw [← hi, a_val, hπ, map_zero]

lemma b_exists (M : C.{u}) (j : ℤ) :
    ∃ b : M.X j ⟶ HC M j, M.d (j-1) j ≫ b =
      a M (j-1) ≫ p M (j-1) j (by omega) := by
  apply exists_extend
  intro x hx
  let z := cyc M (j-1) x (by rw [show j-1+1=j by omega]; exact hx)
  change p M (j-1) j (by omega) (a M (j-1) x) = 0
  rw [p_zero]
  refine ⟨M.homologyπ (j-1) z, ?_⟩
  rw [← a_val, cyc_val]

noncomputable def b (M : C.{u}) (j : ℤ) : M.X j ⟶ HC M j :=
  (b_exists M j).choose

lemma b_val (M : C.{u}) (i j : ℤ) (h : i+1=j) (x : M.X i) :
    b M j (M.d i j x) = p M i j h (a M i x) := by
  have he : i = j-1 := by omega
  subst i
  exact congrArg (fun g : M.X (j-1) ⟶ HC M j => g x) (b_exists M j).choose_spec

noncomputable def toQ (M : C.{u}) : M ⟶ Q M :=
  CochainComplex.ofHom (fun i => pairHom (a M i) (b M i)) (by
    intro i
    rw [Q_d M i (i+1) rfl]
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (a_on_boundary M i (i+1) x).symm (b_val M i (i+1) rfl x).symm)

noncomputable def zeroC (M : C.{u}) : C where
  X := fun i => M.homology i
  d := fun _ _ => 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

noncomputable def zeroToQ (M : C.{u}) : zeroC M ⟶ Q M :=
  CochainComplex.ofHom (fun i => pairHom (emb (M.homology i)) 0) (by
    intro i
    rw [Q_d M i (i+1) rfl]
    change pairHom (emb (M.homology i)) 0 ≫ step M i (i+1) rfl =
      (0 : (zeroC M).X i ⟶ (zeroC M).X (i+1)) ≫ pairHom (emb (M.homology (i+1))) 0
    rw [zero_comp]
    apply ConcreteCategory.hom_ext
    intro x
    change (0, p M i (i+1) rfl (emb (M.homology i) x)) = (0, 0)
    rw [(p_zero M i (i+1) rfl _).2 ⟨x, rfl⟩])

lemma hom_val {L N : C.{u}} (f : L ⟶ N) (i : ℤ) (z : L.cycles i) :
    homologyMap f i (L.homologyπ i z) = N.homologyπ i (cyclesMap f i z) :=
  congrArg (fun g : L.cycles i ⟶ N.homology i => g z) (homologyπ_naturality f i)

lemma cyc_map_val {L N : C.{u}} (f : L ⟶ N) (i : ℤ) (z : L.cycles i) :
    N.iCycles i (cyclesMap f i z) = f.f i (L.iCycles i z) :=
  congrArg (fun g : L.cycles i ⟶ N.X i => g z) (cyclesMap_i f i)

lemma Q_hom_eq (M : C.{u}) (i : ℤ) (z w : (Q M).cycles i)
    (h : ((Q M).iCycles i z).1 = ((Q M).iCycles i w).1) :
    (Q M).homologyπ i z = (Q M).homologyπ i w := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Q_boundary M i (z-w)).2
  rw [map_sub]
  change ((Q M).iCycles i z).1 - ((Q M).iCycles i w).1 = 0
  exact sub_eq_zero.mpr h

lemma Q_cycle (M : C.{u}) (i : ℤ) (z : (Q M).cycles i) :
    ∃ t : M.homology i, emb (M.homology i) t = ((Q M).iCycles i z).1 := by
  have he := cycle_zero (Q M) i (i+1) z
  rw [Q_d M i (i+1) rfl] at he
  change (0, p M i (i+1) rfl ((Q M).iCycles i z).1) = (0, 0) at he
  exact (p_zero M i (i+1) rfl _).1 (congrArg Prod.snd he)

lemma quasi_to_Q (M L : C.{u}) (f : L ⟶ Q M)
    (hzero : ∀ i (z : L.cycles i), (f.f i (L.iCycles i z)).1 = 0 → L.homologyπ i z = 0)
    (hhit : ∀ i (t : M.homology i), ∃ z : L.cycles i,
      (f.f i (L.iCycles i z)).1 = emb (M.homology i) t) :
    QuasiIso f := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap f i).2 ?_⟩
  have hI : Function.Injective (homologyMap f i) := by
    apply (injective_iff_map_eq_zero (homologyMap f i).hom).2
    intro x hx
    obtain ⟨z, rfl⟩ := epi_surj (L.homologyπ i) x
    change homologyMap f i (L.homologyπ i z) = 0 at hx
    rw [hom_val] at hx
    apply hzero i z
    rw [← cyc_map_val]
    exact (Q_boundary M i _).1 hx
  have hS : Function.Surjective (homologyMap f i) := by
    intro x
    obtain ⟨w, rfl⟩ := epi_surj ((Q M).homologyπ i) x
    obtain ⟨t, ht⟩ := Q_cycle M i w
    obtain ⟨z, hz⟩ := hhit i t
    refine ⟨L.homologyπ i z, ?_⟩
    rw [hom_val]
    exact Q_hom_eq M i _ _ (by rw [cyc_map_val, hz, ht])
  have : Mono (homologyMap f i) := (AddCommGrpCat.mono_iff_injective _).2 hI
  have : Epi (homologyMap f i) := (AddCommGrpCat.epi_iff_surjective _).2 hS
  exact isIso_of_mono_of_epi _

lemma toQ_quasi (M : C.{u}) : QuasiIso (toQ M) := by
  apply quasi_to_Q M M
  · intro i z hz
    change a M i (M.iCycles i z) = 0 at hz
    rw [a_val] at hz
    apply mono_inj (emb (M.homology i))
    rwa [map_zero]
  · intro i t
    obtain ⟨z, hz⟩ := epi_surj (M.homologyπ i) t
    refine ⟨z, ?_⟩
    change a M i (M.iCycles i z) = _
    rw [a_val, hz]

lemma zeroToQ_quasi (M : C.{u}) : QuasiIso (zeroToQ M) := by
  apply quasi_to_Q M (zeroC M)
  · intro i z hz
    change emb (M.homology i) ((zeroC M).iCycles i z) = 0 at hz
    have hz' : (zeroC M).iCycles i z = 0 := by
      apply mono_inj (emb (M.homology i))
      exact hz.trans ((emb (M.homology i)).hom.map_zero).symm
    apply (boundary (zeroC M) (i-1) i (by omega) z).2
    exact ⟨0, hz'.symm⟩
  · intro i t
    have ht : (zeroC M).d i (i+1) t = 0 := rfl
    refine ⟨cyc (zeroC M) i t ht, ?_⟩
    change emb (M.homology i) ((zeroC M).iCycles i (cyc (zeroC M) i t ht)) = _
    exact congrArg (fun x : (zeroC M).X i => emb (M.homology i) x) (cyc_val (zeroC M) i t ht)

abbrev ambientOf {T : Type*} (_ : T) := T

end MO148890

open MO148890

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_148890.main := by
  intro M
  let J := Discrete PUnit
  refine ⟨J, inferInstance, ?_⟩
  let j : J := ⟨PUnit.unit⟩
  have hj : IsInitial j :=
    IsInitial.ofUniqueHom (fun k => Discrete.eqToHom (Subsingleton.elim j.as k.as))
      (fun _ _ => Subsingleton.elim _ _)
  let A : J ⥤ ambientOf M := (Functor.const J).obj (zeroC M)
  refine ⟨A, fun _ => rfl, ?_⟩
  let W : MorphismProperty (ambientOf M) := HomologicalComplex.quasiIso AddCommGrpCat (ComplexShape.up ℤ)
  let WJ := W.functorCategory J
  let F := (lim (J := J) (C := ambientOf M)).comp W.Q
  have hπ (X : J ⥤ ambientOf M) : IsIso (limit.π X j) :=
    (limit.isLimit X).isIso_π_app_of_isInitial j hj
  have hF : WJ.IsInvertedBy F := by
    intro X Y f hf
    have hfx : IsIso (W.Q.map (f.app j)) :=
      Localization.inverts W.Q W _ (hf j)
    have hcomp : IsIso (W.Q.map (lim.map f) ≫ W.Q.map (limit.π Y j)) := by
      rw [← W.Q.map_comp, lim_map, limMap_π, W.Q.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right (W.Q.map (lim.map f)) (W.Q.map (limit.π Y j))
  let R := Localization.lift F hF WJ.Q
  let e : WJ.Q ⋙ R ≅ F := Localization.fac F hF WJ.Q
  refine ⟨R, e.inv, Functor.isRightDerivedFunctor_of_inverts WJ R e, ?_⟩
  have hm : IsIso (W.Q.map (toQ M)) :=
    Localization.inverts W.Q W _ (toQ_quasi M)
  have hz : IsIso (W.Q.map (zeroToQ M)) :=
    Localization.inverts W.Q W _ (zeroToQ_quasi M)
  exact ⟨asIso (W.Q.map (toQ M)) ≪≫ (asIso (W.Q.map (zeroToQ M))).symm ≪≫
    W.Q.mapIso (asIso (limit.π A j)).symm ≪≫ e.symm.app A⟩
