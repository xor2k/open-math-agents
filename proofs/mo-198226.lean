import OMAStatements.S_mo_198226
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_198226 OMA.S_mo_198226.MO198226
open scoped ZeroObject

namespace OMA_Helpers

section
variable {C : Type 1} [Category.{0} C] [Abelian C]

lemma key {X : C} (S : Splitting X) {R : C} (hR : reduced C R) (g : X ⟶ R) :
    S.p ≫ S.s ≫ g = g := by
  have h : (𝟙 X - S.p ≫ S.s) ≫ g = 0 := by
    rw [S.ab, Category.assoc, hR S.J S.inj (S.b ≫ g), comp_zero]
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, sub_eq_zero] at h
  exact h.symm

lemma key_id {X : C} (S : Splitting X) (hR : reduced C X) : S.p ≫ S.s = 𝟙 X := by
  simpa using key S hR (𝟙 X)

lemma sp_comp {X : C} (S : Splitting X) {R : C} (g : S.R.obj ⟶ R) : S.s ≫ S.p ≫ g = g := by
  rw [← Category.assoc, S.sp, Category.id_comp]

lemma full_aux {X Y : C} (S : Splitting X) (T : Splitting Y) (g : S.R.obj ⟶ T.R.obj) :
    S.s ≫ (S.p ≫ g ≫ T.s) ≫ T.p = g := by
  simp only [Category.assoc, T.sp, Category.comp_id, sp_comp]

lemma add_aux {X Y : C} (S : Splitting X) (T : Splitting Y) (f g : X ⟶ Y) :
    S.s ≫ (f + g) ≫ T.p = S.s ≫ f ≫ T.p + S.s ≫ g ≫ T.p := by
  simp

def Q (S : ∀ X : C, Splitting X) : C ⥤ Red C where
  obj X := (S X).R
  map {X Y} f := ObjectProperty.homMk ((S X).s ≫ f ≫ (S Y).p)
  map_id X := by
    ext
    simpa using (S X).sp
  map_comp {X Y Z} f g := by
    ext
    have := key (S Y) (S Z).R.property (g ≫ (S Z).p)
    simp [this]

def adj (S : ∀ X : C, Splitting X) : Q S ⊣ (reduced C).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => (S X).p ≫ f.hom
          invFun := fun g => ObjectProperty.homMk ((S X).s ≫ g)
          left_inv := fun f => by
            ext
            exact sp_comp (S X) f.hom
          right_inv := fun g => key (S X) Y.property g }
      homEquiv_naturality_left_symm := by
        intro X X' Y f g
        ext
        change (S X).s ≫ f ≫ g = ((S X).s ≫ f ≫ (S X').p) ≫ (S X').s ≫ g
        have := key (S X') Y.property g
        simp only [Category.assoc]
        rw [this]
      homEquiv_naturality_right := by
        intro X Y Y' f g
        exact (Category.assoc (S X).p f.hom g.hom).symm }

lemma represents [HasLimits C] [HasColimits C] (S : ∀ X : C, Splitting X) :
    RepresentsPointed (Red C) := by
  letI : Reflective (reduced C).ι := { L := Q S, adj := adj S }
  haveI : HasLimits (Red C) := hasLimits_of_reflective (reduced C).ι
  haveI : HasColimits (Red C) := hasColimits_of_reflective (reduced C).ι
  refine ⟨⟨⟨(0 : C), fun J _ u => (isZero_zero C).eq_of_tgt _ _⟩, ?_⟩,
    inferInstance, inferInstance, ?_⟩
  · rw [IsZero.iff_id_eq_zero]
    ext
  · intro A B _ _ u F
    exact ⟨fun Y => by
      unfold Functor.HasPointwiseLeftKanExtensionAt; infer_instance, fun Y => by
      unfold Functor.HasPointwiseRightKanExtensionAt; infer_instance⟩

lemma stable (S : ∀ X : C, Splitting X) : StableQuotient (Q S) := by
  refine ⟨⟨fun {X Y} g => ⟨(S X).p ≫ g.hom ≫ (S Y).s, ?_⟩⟩, ⟨fun R => ⟨R.obj, ⟨?_⟩⟩⟩, ⟨?_⟩, ?_⟩
  · ext
    exact full_aux (S X) (S Y) g.hom
  · refine ⟨ObjectProperty.homMk (S R.obj).s, ObjectProperty.homMk (S R.obj).p, ?_, ?_⟩
    · ext
      exact (S R.obj).sp
    · ext
      exact key_id (S R.obj) R.property
  · intro X Y f g
    ext
    exact add_aux (S X) (S Y) f g
  · intro X Y f g
    constructor
    · intro h
      have h' : (S X).s ≫ f ≫ (S Y).p = (S X).s ≫ g ≫ (S Y).p :=
        congrArg (fun k => k.hom) h
      have h2 : f ≫ (S Y).p = g ≫ (S Y).p := by
        rw [← key (S X) (S Y).R.property (f ≫ (S Y).p), h',
          key (S X) (S Y).R.property (g ≫ (S Y).p)]
      refine ⟨(S Y).J, (S Y).inj, (f - g) ≫ (S Y).a, (S Y).b, ?_⟩
      rw [Category.assoc, ← (S Y).ab, Preadditive.comp_sub, Category.comp_id,
        ← Category.assoc, Preadditive.sub_comp f g, h2, sub_self, zero_comp, sub_zero]
    · rintro ⟨J, hJ, a, b, h⟩
      ext
      change (S X).s ≫ f ≫ (S Y).p = (S X).s ≫ g ≫ (S Y).p
      have : (f - g) ≫ (S Y).p = 0 := by
        rw [h, Category.assoc, (S Y).R.property J hJ (b ≫ (S Y).p), comp_zero]
      rw [Preadditive.sub_comp, sub_eq_zero] at this
      rw [this]

lemma squares (S : ∀ X : C, Splitting X) : PreservesSquares (Q S) := by
  intro W X Y Z f g h i hp
  haveI := (adj S).leftAdjoint_preservesColimits
  exact hp.map (Q S)

lemma zero_of_inj (S : ∀ X : C, Splitting X) (I : C) (hI : Injective I) :
    IsZero ((Q S).obj I) := by
  rw [IsZero.iff_id_eq_zero]
  ext
  have h := (S I).R.property I hI (S I).p
  have h2 := (S I).sp
  rw [h, comp_zero] at h2
  exact h2.symm

lemma example_cone (S : ∀ X : C, Splitting X) : ExampleCone (Q S) := by
  intro X I f hX hI hf
  have hz := zero_of_inj S I hI
  refine ⟨fun hiso => hX.1 ?_, hz, ?_⟩
  · have hx : IsZero ((Q S).obj X) := hz.of_iso (asIso ((Q S).map f))
    have h0 : (S X).p = 0 := by
      have : 𝟙 (S X).R.obj = 0 := congrArg (fun k => k.hom) (hx.eq_of_src (𝟙 _) 0)
      rw [← Category.comp_id (S X).p, this, comp_zero]
    have hab := (S X).ab
    rw [h0, zero_comp, sub_zero] at hab
    haveI := (S X).inj
    exact ⟨fun g m _ => ⟨Injective.factorThru (g ≫ (S X).a) m ≫ (S X).b, by
      rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, ← hab,
        Category.comp_id]⟩⟩
  · refine ⟨⟨hz.eq_of_tgt _ _⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => s.inl) ?_ ?_ ?_⟩⟩
    · intro s; simp
    · intro s; exact hz.eq_of_src _ _
    · intro s m _ _; exact hz.eq_of_src _ _

lemma general : GeneralCase := by
  intro C _ _ _ _ _ h
  let S : ∀ X : C, Splitting X := fun X => (h X).some
  exact ⟨represents S, Q S, stable S, squares S, example_cone S⟩
end

lemma divis (J : AddCommGrpCat.{0}) (hJ : Injective J) (n : ℤ) (hn : n ≠ 0) (x : J) :
    ∃ y : J, n • y = x := by
  let m : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft n)
  haveI : Mono m := (AddCommGrpCat.mono_iff_injective m).2 (fun a b h => mul_left_cancel₀ hn h)
  let g : AddCommGrpCat.of ℤ ⟶ J := AddCommGrpCat.ofHom (zmultiplesHom J x)
  have h : m ≫ Injective.factorThru g m = g := Injective.comp_factorThru g m
  refine ⟨(Injective.factorThru g m).hom (1 : ℤ), ?_⟩
  have h2 := congrArg (fun k => k.hom (1 : ℤ)) h
  have h3 : (Injective.factorThru g m).hom (n * 1 : ℤ) = (1 : ℤ) • x := h2
  rw [one_smul] at h3
  rw [← h3, ← map_zsmul]
  rfl

lemma inj_of (J : AddCommGrpCat.{0}) (h : ∀ n : ℤ, n ≠ 0 → ∀ x : J, ∃ y : J, n • y = x) :
    Injective J := by
  letI : DivisibleBy J ℤ := divisibleByOfSMulRightSurj J ℤ (fun {n} hn x => h n hn x)
  exact AddCommGrpCat.injective_of_divisible J

def Dv (X : Type) [AddCommGroup X] : AddSubgroup X :=
  sSup {S | ∀ n : ℤ, n ≠ 0 → S ≤ S.map (zsmulAddGroupHom n)}

lemma Dv_div (X : Type) [AddCommGroup X] (n : ℤ) (hn : n ≠ 0) :
    Dv X ≤ (Dv X).map (zsmulAddGroupHom n) :=
  sSup_le fun S hS => (hS n hn).trans (AddSubgroup.map_mono (le_sSup hS))

lemma split (X : AddCommGrpCat.{0}) : Nonempty (Splitting X) := by
  let D := AddCommGrpCat.of (Dv X)
  have hD : Injective D := inj_of D (by
    rintro n hn ⟨x, hx⟩
    obtain ⟨y, hy, h⟩ := Dv_div X n hn hx
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩)
  let i : D ⟶ X := AddCommGrpCat.ofHom (Dv X).subtype
  haveI : Mono i := (AddCommGrpCat.mono_iff_injective i).2 Subtype.val_injective
  let r : X ⟶ D := Injective.factorThru (𝟙 D) i
  have hr : i ≫ r = 𝟙 D := Injective.comp_factorThru _ _
  have hR : reduced AddCommGrpCat.{0} (kernel r) := by
    intro J hJ u
    let v : J ⟶ X := u ≫ kernel.ι r
    have hv : ∀ x : J, v.hom x ∈ Dv X := by
      intro x
      have : v.hom.range ≤ Dv X := le_sSup (by
        rintro n hn _ ⟨z, rfl⟩
        obtain ⟨y, rfl⟩ := divis J hJ n hn z
        exact ⟨v.hom y, ⟨y, rfl⟩, (map_zsmul v.hom n y).symm⟩)
      exact this ⟨x, rfl⟩
    let w : J ⟶ D := AddCommGrpCat.ofHom (v.hom.codRestrict (Dv X) hv)
    have hw : w ≫ i = v := by ext x; rfl
    have hw0 : w = 0 := by
      rw [← Category.comp_id w, ← hr, ← Category.assoc, hw, Category.assoc,
        kernel.condition, comp_zero]
    rw [← cancel_mono (kernel.ι r), zero_comp]
    change v = 0
    rw [← hw, hw0, zero_comp]
  exact ⟨{
    R := ⟨kernel r, hR⟩
    J := D
    inj := hD
    p := kernel.lift r (𝟙 X - r ≫ i) (by
      rw [Preadditive.sub_comp, Category.assoc, hr]; simp)
    s := kernel.ι r
    a := r
    b := i
    sp := by
      rw [← cancel_mono (kernel.ι r)]
      simp [Preadditive.comp_sub]
    ab := by simp }⟩

lemma injQ : Injective (AddCommGrpCat.of ℚ) := inj_of _ (by
  intro n hn (x : ℚ)
  refine ⟨(x / n : ℚ), ?_⟩
  change n • (x / n : ℚ) = x
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [zsmul_eq_mul]
  field_simp)

lemma monoZQ : Mono integersInRationals :=
  (AddCommGrpCat.mono_iff_injective _).2 (fun a b h => Int.cast_injective (α := ℚ) h)

lemma dimZ : DimensionOne (AddCommGrpCat.of ℤ) := by
  refine ⟨fun h => ?_, AddCommGrpCat.of ℚ, injQ, integersInRationals, monoZQ, inj_of _ ?_⟩
  · obtain ⟨y, hy⟩ := divis _ h 2 (by norm_num) (1 : ℤ)
    have hy' : (2 : ℤ) • (show ℤ from y) = 1 := hy
    rw [smul_eq_mul] at hy'
    omega
  · intro n hn x
    obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
      (cokernel.π integersInRationals)).1 inferInstance x
    obtain ⟨y, rfl⟩ := divis _ injQ n hn z
    exact ⟨(cokernel.π integersInRationals).hom y, (map_zsmul _ n y).symm⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_198226.main := by
  obtain ⟨h1, F, h2, h3, h4⟩ := general AddCommGrpCat.{0} split
  obtain ⟨h5, h6, h7⟩ := h4 integersInRationals dimZ injQ monoZQ
  exact ⟨general, split, dimZ, injQ, monoZQ, h1, F, h2, h3, h5, h6, h7⟩
