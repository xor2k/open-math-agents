import OMAStatements.S_mo_117075
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Conj
import Mathlib.AlgebraicGeometry.AffineScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_117075
noncomputable section
namespace Aux117075

open Preadditive
def mat {C : Type 1} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
    (U : C) (n : ℕ) :
    End (⨁ fun _ : Fin n => U) ≃* Matrix (Fin n) (Fin n) (End U) := by
  let f := fun _ : Fin n => U
  let e : End (⨁ f) ≃ Matrix (Fin n) (Fin n) (End U) :=
    (biproduct.matrixEquiv (f := f) (g := f)).trans
      { toFun := fun a i j => a j i
        invFun := fun a i j => a j i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine { e with map_mul' := ?_ }
  intro a b
  ext i j
  change biproduct.ι f j ≫ (b ≫ a) ≫ biproduct.π f i =
    ∑ k, (biproduct.ι f j ≫ b ≫ biproduct.π f k) ≫
      (biproduct.ι f k ≫ a ≫ biproduct.π f i)
  simp only [Category.assoc, ← comp_sum]
  simp only [← Category.assoc, ← sum_comp, biproduct.total]
  erw [Category.comp_id]

def ev {C : Type} [Category C] (F : C ⥤ Type) {i : C} (h : IsInitial i) :
    F.sections ≃ F.obj i where
  toFun s := s.val i
  invFun x := ⟨fun j => F.map (h.to j) x, by
    intro j k f
    rw [← Functor.map_comp_apply, h.hom_ext (h.to j ≫ f) (h.to k)]⟩
  left_inv s := Subtype.ext (funext fun j => s.property (h.to j))
  right_inv x := by
    change F.map (h.to i) x = x
    rw [h.hom_ext (h.to i) (𝟙 i), F.map_id]; rfl

open SheafOfModules Opposite
abbrev U (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

def scal (X : Scheme.{0}) : End (U X) ≃+* Γ(X, ⊤) := by
  let t : X.Opensᵒᵖ := op ⊤
  let h : IsInitial t := (isTerminalTop : IsTerminal (⊤ : X.Opens)).op
  let e : End (U X) ≃ Γ(X, ⊤) := ((U X).unitHomEquiv).trans
    (ev ((U X).val.presheaf ⋙ forget _) h)
  refine { e with map_add' := ?_, map_mul' := ?_ }
  · intro a b
    let A : Γ(X, ⊤) →ₗ[Γ(X, ⊤)] Γ(X, ⊤) := (a.val.app t).hom
    change A (e b) = A 1 * e b
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · intro a b
    rfl

def aut (X : Scheme.{0}) (n : ℕ) :
    Aut (freeRank X n) ≃* Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤) := by
  letI : HasFiniteBiproducts (SheafOfModules.{0} X.ringCatSheaf) := HasFiniteBiproducts.of_hasFiniteCoproducts
  let f := fun _ : Fin n => U X
  let e := (mat (U X) n).trans (RingEquiv.mapMatrix (scal X)).toMulEquiv
  exact ((biproduct.isoCoproduct f).symm.conjAut.trans
    (Aut.unitsEndEquivAut (⨁ f)).symm).trans (Units.mapEquiv e)

variable {X T : Scheme.{0}}
def pb (x : T ⟶ X) (n : ℕ) :
    (Scheme.Modules.pullback x).obj (freeRank X n) ≅ freeRank T n := by
  letI : (SheafOfModules.pushforward.{0} x.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward x).IsRightAdjoint
  let F := Functor.fromPUnit.{0} (⊤ : X.Opens)
  let G := TopologicalSpace.Opens.map x.base
  letI : F.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (F ⋙ G).Final :=
    Functor.final_fromPUnit_of_isTerminal (isTerminalTop : IsTerminal (⊤ : T.Opens))
  letI : G.Final := Functor.final_of_final_comp F G
  exact SheafOfModules.pullbackObjFreeIso x.toRingCatSheafHom (Fin n)

abbrev D (E : X.Modules) (p : T ⟶ X ⨯ X) :=
  ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback prod.fst).obj E) ≅
   (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback prod.snd).obj E))

def fiber (E : X.Modules) (x y : T ⟶ X) :
    IsomFiber E x y ≃ D E (prod.lift x y) where
  toFun a := by
    have h : a.val.pair = prod.lift x y := prod.hom_ext
      (a.property.1.trans (prod.lift_fst x y).symm)
      (a.property.2.trans (prod.lift_snd x y).symm)
    exact h ▸ (show D E a.val.pair from a.val.iso)
  invFun i := ⟨⟨prod.lift x y, i⟩, prod.lift_fst x y, prod.lift_snd x y⟩
  left_inv := by
    rintro ⟨⟨p, i⟩, hx, hy⟩
    have h : p = prod.lift x y := prod.hom_ext
      (hx.trans (prod.lift_fst x y).symm) (hy.trans (prod.lift_snd x y).symm)
    subst p
    rfl
  right_inv _ := rfl

abbrev P (E : X.Modules) (x : T ⟶ X) := (Scheme.Modules.pullback x).obj E

def fe (E : X.Modules) (x y : T ⟶ X) :
    IsomFiber E x y ≃ (P E x ≅ P E y) :=
  (fiber E x y).trans (Iso.isoCongr
    ((Scheme.Modules.pullbackComp (prod.lift x y) prod.fst).app E ≪≫
      eqToIso (congrArg (P E) (prod.lift_fst x y)))
    ((Scheme.Modules.pullbackComp (prod.lift x y) prod.snd).app E ≪≫
      eqToIso (congrArg (P E) (prod.lift_snd x y))))

abbrev grp (E : X.Modules) (T : Scheme.{0}) : Groupoid.{0} (T ⟶ X) where
  Hom x y := P E x ≅ P E y
  id x := Iso.refl _
  comp f g := f ≪≫ g
  inv f := f.symm
  id_comp := by intros; apply Iso.ext; simp
  comp_id := by intros; apply Iso.ext; simp
  assoc := by intros; apply Iso.ext; simp
  inv_comp := by intros; apply Iso.ext; simp
  comp_inv := by intros; apply Iso.ext; simp

lemma distinct (k : Type) [Field k] :
    ∃ x y : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (k × k)), x ≠ y := by
  let f := CommRingCat.ofHom (RingHom.fst k k)
  let g := CommRingCat.ofHom (RingHom.snd k k)
  refine ⟨Scheme.Spec.map f.op, Scheme.Spec.map g.op, fun h => ?_⟩
  have he : f = g := Quiver.Hom.op_inj (Scheme.Spec.map_injective h)
  exact zero_ne_one (α := k) (congrArg (fun p => p.hom (0, 1)) he)

def fieldAut (k : Type) [Field k] (n : ℕ) :
    Aut (freeRank (Spec (CommRingCat.of k)) n) ≃* Matrix.GeneralLinearGroup (Fin n) k :=
  (aut _ n).trans (Units.mapEquiv
    (RingEquiv.mapMatrix (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv).toMulEquiv)

lemma regular {G A : Type} [Group G] (e : A ≃ G) :
    ∃ act : G → A → A, (∀ a, act 1 a = a) ∧
      (∀ g h a, act (g * h) a = act g (act h a)) ∧
      (∀ a b, ∃! g, act g a = b) := by
  refine ⟨fun g a => e.symm (g * e a), by simp, by simp [mul_assoc], ?_⟩
  intro a b
  refine ⟨e b * (e a)⁻¹, by simp, ?_⟩
  intro g hg
  exact (eq_mul_inv_iff_mul_eq).mpr (e.symm_apply_eq.mp hg)

end Aux117075
open Aux117075

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_117075.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X E
    constructor
    · intro T
      refine ⟨grp E T, fun x y => ⟨⟨(fe E x y).symm⟩, ⟨Equiv.refl _⟩⟩⟩
    · exact fun T x => ⟨fe E x x⟩
  · intro k _ n
    dsimp only
    obtain ⟨x, y, h⟩ := distinct k
    let a := (fe (freeRank _ n) x y).symm (pb x n ≪≫ (pb y n).symm)
    exact ⟨a.val, fun he => h (a.property.1.symm.trans (he.trans a.property.2))⟩
  · intro X T E n x y hx hy
    obtain ⟨i⟩ := hx
    obtain ⟨j⟩ := hy
    exact regular (((fe E x y).trans (Iso.isoCongr i j)).trans (aut T n).toEquiv)
  · intro k _ n
    let X := Spec (CommRingCat.of k)
    let i := (Scheme.Modules.pullbackId X).app (freeRank X n)
    exact ⟨⟨fieldAut k n⟩, ⟨((fe (freeRank X n) (𝟙 X) (𝟙 X)).trans
      (Iso.isoCongr i i)).trans (fieldAut k n).toEquiv⟩⟩
