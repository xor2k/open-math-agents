import OMAStatements.S_mo_442857

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_442857

namespace Counter
noncomputable section

open TrivSqZeroExt
abbrev V := ℕ →₀ ℚ
abbrev A := TrivSqZeroExt ℚ V

lemma trivial (M : ModuleCat.{0} A) (h : CoherentModule A M) : Subsingleton M := by
  suffices ∀ x : M, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  by_contra hx
  obtain ⟨y, hy, hv⟩ : ∃ y : M, y ≠ 0 ∧ ∀ v : V, (inr v : A) • y = 0 := by
    by_cases H : ∀ v : V, (inr v : A) • x = 0
    · exact ⟨x, hx, H⟩
    push Not at H
    obtain ⟨v,hv⟩ := H
    exact ⟨_, hv, fun w => by rw [smul_smul, inr_mul_inr, zero_smul]⟩
  let f := (LinearMap.proj (0 : Fin 1) : (Fin 1 → A) →ₗ[A] A).smulRight y
  obtain ⟨s,hs⟩ := h.2 1 f
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset (s.biUnion fun g => (g 0).snd.support)
  let v : V := Finsupp.single i 1
  have H : (fun _ : Fin 1 => (inr v : A)) ∈ Submodule.span A (↑s : Set (Fin 1 → A)) := by
    rw [hs]
    exact LinearMap.mem_ker.mpr (hv v)
  have B : ∀ g ∈ Submodule.span A (↑s : Set (Fin 1 → A)),
      (g 0).fst = 0 ∧ (g 0).snd i = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      have hk : g ∈ LinearMap.ker f := hs ▸ Submodule.subset_span hg
      have he : g 0 • y = 0 := hk
      constructor
      · by_contra hn
        exact hy ((isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)).smul_eq_zero.mp he)
      · exact Finsupp.notMem_support_iff.mp fun hi' =>
          hi (Finset.mem_biUnion.mpr ⟨g,hg,hi'⟩)
    | zero => simp
    | add a b _ _ ha hb => simp [ha.1,ha.2,hb.1,hb.2]
    | smul a b _ hb =>
      simp [smul_eq_mul, fst_mul, snd_mul, hb.1, hb.2]
  simpa [v] using (B _ H).2

open ZeroObject

lemma sections {X : Scheme.{0}} (M : X.Modules) :
    IsZero M ↔ ∀ U : X.Opens, IsZero Γ(M, U) := by
  simp only [IsZero.iff_id_eq_zero]
  constructor
  · intro h U
    exact congrArg (fun f => Scheme.Modules.Hom.app f U) h
  · intro h
    ext U x
    rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app, h U]

lemma inhab (X : Scheme.{0}) : Nonempty (Coh X) := by
  refine ⟨⟨0, ?_⟩⟩
  intro R j hj
  let N := ModuleCat.of R (Fin 0 → R)
  have : Subsingleton N := inferInstanceAs (Subsingleton (Fin 0 → R))
  have zn : IsZero N := by
    rw [IsZero.iff_id_eq_zero]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  refine ⟨N, ⟨?_, ?_⟩, ⟨IsZero.iso ((tilde.functor R).map_isZero zn) ?_⟩⟩
  · exact inferInstanceAs (Module.Finite R (Fin 0 → R))
  · intro n f
    have H : LinearMap.ker f = ⊤ := eq_top_iff.mpr fun x _ =>
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [H]
    exact Module.Finite.fg_top
  · apply (sections _).mpr
    intro U
    exact ((sections _).mp (isZero_zero X.Modules) _).of_iso
      (Scheme.Modules.restrictAppIso j 0 U)

lemma cohThin (R : CommRingCat.{0})
    (h : ∀ M : ModuleCat.{0} R, CoherentModule R M → Subsingleton M) :
    Quiver.IsThin (Coh (Spec R)) := by
  intro M P
  obtain ⟨N, hn, ⟨e⟩⟩ := M.property R (𝟙 _)
  haveI := h N hn
  have zn : IsZero N := by
    rw [IsZero.iff_id_eq_zero]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  have z := ((tilde.functor R).map_isZero zn).of_iso e.symm
  have zm : IsZero M.obj := by
    apply (sections _).mpr
    intro U
    have hz := ((sections _).mp z U).of_iso (M.obj.restrictAppIso (𝟙 _) U).symm
    simpa using hz
  exact ⟨fun f g => ObjectProperty.hom_ext _ (zm.eq_of_src _ _)⟩

section
variable (C : Type*) [Category* C] [Preadditive C] [Nonempty C] [Quiver.IsThin C]

def ab : Abelian C := by
  let Z := Classical.choice (inferInstance : Nonempty C)
  have lim {J : Type} [Category.{0} J] (F : J ⥤ C) : HasLimit F :=
    ⟨⟨⟨Z, 0⟩, ⟨fun _ => 0, by intros; apply Subsingleton.elim,
      by intros; apply Subsingleton.elim⟩⟩⟩
  have colim {J : Type} [Category.{0} J] (F : J ⥤ C) : HasColimit F :=
    ⟨⟨⟨Z, 0⟩, ⟨fun _ => 0, by intros; apply Subsingleton.elim,
      by intros; apply Subsingleton.elim⟩⟩⟩
  letI : HasFiniteProducts C := ⟨fun _ => ⟨fun F => lim F⟩⟩
  letI : HasKernels C := ⟨fun _ => lim _⟩
  letI : HasCokernels C := ⟨fun _ => colim _⟩
  haveI {X Y : C} (f : X ⟶ Y) : IsIso f :=
    ⟨⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact Abelian.ofCoimageImageComparisonIsIso
end

lemma thin (C : Type 1) [Category.{0} C] [Abelian C] [Quiver.IsThin C]
    [HasDerivedCategory C] : Quiver.IsThin (DerivedCategory.Bounded C) := by
  have hz (X : DerivedCategory C) : IsZero X := by
    let F := DerivedCategory.Q (C := C)
    apply IsZero.of_iso _ (F.objObjPreimageIso X).symm
    apply F.map_isZero
    apply (IsZero.iff_id_eq_zero _).mpr
    ext i
    apply Subsingleton.elim
  intro X Y
  exact ⟨fun f g => ObjectProperty.hom_ext _ ((hz X.obj).eq_of_src _ _)⟩

open ZeroObject
open Pretriangulated
section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Quiver.IsThin C] [Quiver.IsThin D] [HasZeroObject C] [HasZeroObject D]

def iso (X Y : C) : X ≅ Y :=
  ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

def equiv (C D : Type*) [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Quiver.IsThin C] [Quiver.IsThin D] [HasZeroObject C] [HasZeroObject D] : C ≌ D where
  functor := 0
  inverse := 0
  unitIso := iso _ _
  counitIso := iso _ _
  functor_unitIso_comp := by intro; apply Subsingleton.elim

variable [HasShift C ℤ] [HasShift D ℤ]
def shift (F : C ⥤ D) : F.CommShift ℤ :=
  ⟨fun _ => iso _ _, by apply Subsingleton.elim, by intros; apply Subsingleton.elim⟩

variable [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
lemma dist (T : Triangle D) : T ∈ distinguishedTriangles := by
  apply isomorphic_distinguished _ (contractible_distinguished (0 : D)) _
  exact Triangle.isoMk _ _ (iso _ _) (iso _ _) (iso _ _)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
end


lemma derived (X Y : Scheme.{0}) [Quiver.IsThin (Coh X)] [Quiver.IsThin (Coh Y)] :
    derivedEquivalent X Y := by
  letI := inhab X
  letI := inhab Y
  letI := ab (Coh X)
  letI := ab (Coh Y)
  refine ⟨inferInstance, inferInstance, ?_⟩
  letI := HasDerivedCategory.standard (Coh X)
  letI := HasDerivedCategory.standard (Coh Y)
  letI := thin (Coh X)
  letI := thin (Coh Y)
  let e := equiv (DerivedCategory.Bounded (Coh X)) (DerivedCategory.Bounded (Coh Y))
  letI := shift e.functor
  exact ⟨e, this, ⟨fun _ _ => dist _⟩⟩
end
end Counter

open Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442857.main) := by
  intro H
  let R := CommRingCat.of A
  let S := CommRingCat.of (ZMod 1)
  haveI : Quiver.IsThin (Coh (Spec R)) := cohThin R trivial
  haveI : Quiver.IsThin (Coh (Spec S)) := cohThin S fun M _ => by
    haveI : Subsingleton S := inferInstanceAs (Subsingleton (ZMod 1))
    exact Module.subsingleton S M
  have h := H (Spec R) (Spec S) (derived _ _)
  haveI : IsEmpty (Spec S) := inferInstanceAs (IsEmpty (PrimeSpectrum (ZMod 1)))
  haveI : Nonempty (Spec R) := inferInstanceAs (Nonempty (PrimeSpectrum A))
  rw [Order.krullDim_eq_bot (α := ↥(Spec S)), Order.krullDim_eq_bot_iff] at h
  exact h.false (Classical.choice (inferInstance : Nonempty (Spec R)))
