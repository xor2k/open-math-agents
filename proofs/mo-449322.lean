import OMAStatements.S_mo_449322
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated Opposite
open Pretriangulated.Opposite

namespace OMA_Helpers

universe w v u
section efface
variable {C : Type u} [Category.{v} C] [Abelian C]
open HomologicalComplex

lemma exists_epi {X : C} {K : CochainComplex C ℤ} {i : ℤ}
    (π : K ⟶ (single C (ComplexShape.up ℤ) i).obj X) [K.IsStrictlyLE i] [QuasiIsoAt π i] :
    ∃ p : K.X i ⟶ X, Epi p ∧ π.f i = p ≫ (singleObjXSelf (ComplexShape.up ℤ) i X).inv := by
  let e := K.iCyclesIso i (i + 1) (by simp)
    ((K.isZero_of_isStrictlyLE i (i + 1) (by simp)).eq_of_tgt _ _)
  let α := e.inv ≫ K.homologyπ i ≫ homologyMap π i ≫ (singleObjHomologySelfIso _ _ _).hom
  refine ⟨α, ?_, ?_⟩
  · dsimp only [α]
    infer_instance
  · rw [← cancel_epi e.hom]
    simp only [α, Category.assoc, Iso.hom_inv_id_assoc]
    rw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom_assoc,
      ← singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc]
    exact (cyclesMap_i π i).symm

open DerivedCategory in
lemma efface_D [HasDerivedCategory.{w} C] {X : C} {L : CochainComplex C ℤ} {i : ℤ}
    (φ : Q.obj ((single C (ComplexShape.up ℤ) i).obj X) ⟶ Q.obj L)
    (n : ℤ) (hn : n < i) [L.IsStrictlyLE n] :
    ∃ (P : C) (p : P ⟶ X), Epi p ∧
      Q.map ((single C (ComplexShape.up ℤ) i).map p) ≫ φ = 0 := by
  obtain ⟨K, _, π, h, g, rfl⟩ := right_fac_of_isStrictlyLE φ i
  have h' := h
  rw [isIso_Q_map_iff_quasiIso] at h'
  obtain ⟨p, hp, hπ⟩ := exists_epi π
  refine ⟨_, p, hp, ?_⟩
  let ι : (single C (ComplexShape.up ℤ) i).obj (K.X i) ⟶ K := mkHomFromSingle (𝟙 _) (by
      rintro _ rfl
      apply (K.isZero_of_isStrictlyLE i (i + 1) (by simp)).eq_of_tgt)
  have h1 : (single C (ComplexShape.up ℤ) i).map p = ι ≫ π := by
    apply HomologicalComplex.from_single_hom_ext
    rw [single_map_f_self, comp_f, hπ, mkHomFromSingle_f, Category.comp_id]
  have h₂ : ι ≫ g = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    apply (L.isZero_of_isStrictlyLE n i hn).eq_of_tgt
  rw [h1, Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, h₂, Q.map_zero]

open DerivedCategory in
/-- Higher Ext classes are effaceable: they die after pullback along an epimorphism. -/
lemma efface [HasExt.{w} C] {X Y : C} {n : ℕ} (e : Ext.{w} X Y (n + 1)) :
    ∃ (P : C) (p : P ⟶ X), Epi p ∧ (Ext.mk₀ p).comp e (zero_add _) = 0 := by
  let := HasDerivedCategory.standard C
  let u := ((singleFunctors C).shiftIso (n + 1) (-(n + 1)) 0 (by lia)).hom.app Y
  have : CochainComplex.IsStrictlyLE
    ((single C (ComplexShape.up ℤ) (-((n:ℤ) + 1))).obj Y) (-((n:ℤ) + 1)) :=
    inferInstanceAs (CochainComplex.IsStrictlyLE
      ((CochainComplex.singleFunctor C (-((n:ℤ) + 1))).obj Y) (-((n:ℤ) + 1)))
  obtain ⟨P, p, hp, h⟩ := efface_D (X := X) (i := 0)
    (L := (single C (ComplexShape.up ℤ) (-((n:ℤ) + 1))).obj Y)
    (e.hom ≫ u) (-(n + 1)) (by lia)
  refine ⟨P, p, hp, ?_⟩
  apply Ext.homEquiv.injective
  rw [← cancel_mono u]
  refine Eq.trans ?_ (h.trans ?_)
  · have : ((Ext.mk₀ p).comp e (zero_add _)).hom = (singleFunctor C 0).map p ≫ e.hom := by
      rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
    refine (congrArg (fun t => t ≫ u) this).trans ?_
    exact Category.assoc _ _ _
  · have : (0 : Ext.{w} P Y (n+1)).hom = 0 := Ext.zero_hom _ _ _
    exact (zero_comp.symm.trans (congrArg (fun t => t ≫ u) this.symm))

lemma ext_ind [HasExt.{w} C] {motive : ∀ {X Y : C} {n : ℕ}, Ext.{w} X Y n → Prop}
    (h0 : ∀ {X Y : C} (f : X ⟶ Y), motive (Ext.mk₀ f))
    (h1 : ∀ {S : ShortComplex C} (hS : S.ShortExact) {Y : C} {n : ℕ} (x : Ext.{w} S.X₁ Y n),
      motive x → motive (hS.extClass.comp x (add_comm 1 n))) :
    ∀ {n : ℕ} {X Y : C} (e : Ext.{w} X Y n), motive e := by
  intro n
  induction n with
  | zero =>
    intro X Y e
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    exact h0 f
  | succ n ih =>
    intro X Y e
    obtain ⟨P, p, hp, h⟩ := efface e
    let S := ShortComplex.mk _ _ (kernel.condition p)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p }
    obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ e h (add_comm 1 n)
    exact h1 hS x (ih x)

variable {D : Type*} [Category.{v} D] [Abelian D] {E : Type*} [Category.{v} E] [Abelian E]
  [HasExt.{w} C] [HasExt.{w} D] [HasExt.{w} E]

lemma ext_nat (F F' : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] (t : F ⟶ F')
    {n : ℕ} {A B : C} (e : Ext.{w} A B n) :
    (e.mapExactFunctor F).comp (Ext.mk₀ (t.app B)) (add_zero n) =
      (Ext.mk₀ (t.app A)).comp (e.mapExactFunctor F') (zero_add n) := by
  refine ext_ind (motive := fun {A B n} e => (e.mapExactFunctor F).comp (Ext.mk₀ (t.app B))
    (add_zero n) = (Ext.mk₀ (t.app A)).comp (e.mapExactFunctor F') (zero_add n)) ?_ ?_ e
  · intro X Y f
    simp [Ext.mapExactFunctor_mk₀]
  · intro S hS Y n x ih
    have h := ShortComplex.ShortExact.extClass_naturality
      (hS.map_of_exact F) (hS.map_of_exact F') (S.mapNatTrans t)
    change (hS.map_of_exact F).extClass.comp (Ext.mk₀ (t.app S.X₁)) (add_zero 1) =
      (Ext.mk₀ (t.app S.X₃)).comp (hS.map_of_exact F').extClass (zero_add 1) at h
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero, ih,
      Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans ?_
    refine (congrArg (fun y => y.comp (x.mapExactFunctor F') (add_comm 1 n)) h).trans ?_
    exact Ext.comp_assoc _ _ _ _ _ (by omega)

lemma ext_id {n : ℕ} {A B : C} (e : Ext.{w} A B n) : e.mapExactFunctor (𝟭 C) = e := by
  refine ext_ind (motive := fun {A B n} e => e.mapExactFunctor (𝟭 C) = e) ?_ ?_ e
  · intro X Y f
    rw [Ext.mapExactFunctor_mk₀]; rfl
  · intro S hS Y n x ih
    rw [Ext.mapExactFunctor_comp, ih, Ext.mapExactFunctor_extClass]; rfl

lemma ext_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {n : ℕ} {A B : C} (e : Ext.{w} A B n) :
    e.mapExactFunctor (F ⋙ G) = (e.mapExactFunctor F).mapExactFunctor G := by
  refine ext_ind (motive := fun {A B n} e =>
    e.mapExactFunctor (F ⋙ G) = (e.mapExactFunctor F).mapExactFunctor G) ?_ ?_ e
  · intro X Y f
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]; rfl
  · intro S hS Y n x ih
    rw [Ext.mapExactFunctor_comp, ih, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass]
    refine Eq.trans ?_ (Ext.mapExactFunctor_comp G _ _ _).symm
    exact congrArg (fun y => y.comp ((x.mapExactFunctor F).mapExactFunctor G) (add_comm 1 n))
      (Ext.mapExactFunctor_extClass G (hS.map_of_exact F)).symm

variable (F : C ⥤ D) (G : D ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G)

lemma unit_nat {n : ℕ} {A B : C} (e : Ext.{w} A B n) :
    (Ext.mk₀ (adj.unit.app A)).comp ((e.mapExactFunctor F).mapExactFunctor G) (zero_add n) =
      e.comp (Ext.mk₀ (adj.unit.app B)) (add_zero n) := by
  have h := ext_nat (𝟭 C) (F ⋙ G) adj.unit e
  rw [ext_id, ext_comp] at h
  exact h.symm

lemma counit_nat {n : ℕ} {A B : D} (e : Ext.{w} A B n) :
    ((e.mapExactFunctor G).mapExactFunctor F).comp (Ext.mk₀ (adj.counit.app B)) (add_zero n) =
      (Ext.mk₀ (adj.counit.app A)).comp e (zero_add n) := by
  have h := ext_nat (G ⋙ F) (𝟭 D) adj.counit e
  rw [ext_id, ext_comp] at h
  exact h

lemma tri₁ {X : C} {Y : D} {n : ℕ} (e : Ext.{w} (F.obj X) Y n) :
    (Ext.mk₀ (F.map (adj.unit.app X))).comp
      (((e.mapExactFunctor G).mapExactFunctor F).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n))
      (zero_add n) = e := by
  refine (congrArg (fun z => (Ext.mk₀ (F.map (adj.unit.app X))).comp z (zero_add n))
    (counit_nat F G adj e)).trans ?_
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  refine (congrArg (fun m => (Ext.mk₀ m).comp e (zero_add n))
    (adj.left_triangle_components X)).trans ?_
  exact Ext.mk₀_id_comp e

lemma tri₂ {X : C} {Y : D} {n : ℕ} (e : Ext.{w} X (G.obj Y) n) :
    ((Ext.mk₀ (adj.unit.app X)).comp ((e.mapExactFunctor F).mapExactFunctor G) (zero_add n)).comp
      (Ext.mk₀ (G.map (adj.counit.app Y))) (add_zero n) = e := by
  refine (congrArg (fun z => Ext.comp z (Ext.mk₀ (G.map (adj.counit.app Y))) (add_zero n))
    (unit_nat F G adj e)).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg (fun z => e.comp z (add_zero n)) (Ext.mk₀_comp_mk₀ _ _)).trans ?_
  refine (congrArg (fun m => e.comp (Ext.mk₀ m) (add_zero n))
    (adj.right_triangle_components Y)).trans ?_
  exact Ext.comp_mk₀_id e

lemma adj_bij₁ (X : C) (Y : D) (n : ℕ) : Function.Bijective (fun e : Ext.{w} X (G.obj Y) n =>
    (e.mapExactFunctor F).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun e =>
    (Ext.mk₀ (adj.unit.app X)).comp (e.mapExactFunctor G) (zero_add n), fun e => ?_, fun e => ?_⟩
  · dsimp only
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    exact tri₂ F G adj e
  · dsimp only
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]
    exact tri₁ F G adj e

lemma adj_bij₂ (X : C) (Y : D) (n : ℕ) : Function.Bijective (fun e : Ext.{w} (F.obj X) Y n =>
    (Ext.mk₀ (adj.unit.app X)).comp (e.mapExactFunctor G) (zero_add n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun e =>
    (e.mapExactFunctor F).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n), fun e => ?_, fun e => ?_⟩
  · dsimp only
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]
    exact tri₁ F G adj e
  · dsimp only
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    exact tri₂ F G adj e

end efface

section tri
variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

noncomputable def post (A : D) {Y Z : D} {a b c : ℤ} (g : ShiftedHom Y Z b) (h : b + a = c) :
    ShiftedHom A Y a →+ ShiftedHom A Z c :=
  AddMonoidHom.mk' (fun x => x.comp g h) (fun x y => ShiftedHom.add_comp x y g h)

noncomputable def pre {A Y : D} (Z : D) {a b c : ℤ} (g : ShiftedHom A Y a) (h : b + a = c) :
    ShiftedHom Y Z b →+ ShiftedHom A Z c :=
  AddMonoidHom.mk' (fun x => g.comp x h) (fun x y => ShiftedHom.comp_add g x y h)

variable (T : Triangle D) (hT : T ∈ distTriang D) (A : D) (z : ℤ) (hz : z = 0)
include hT

lemma post₂ (n : ℤ) : Function.Exact
    (post A (ShiftedHom.mk₀ z hz T.mor₁) (show z + n = n by omega))
    (post A (ShiftedHom.mk₀ z hz T.mor₂) (show z + n = n by omega)) := by
  have := (preadditiveCoyoneda.obj (op A)).homologySequence_exact₂ T hT n
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  intro x
  simp only [post, AddMonoidHom.mk'_apply, Set.mem_range, ShiftedHom.comp_mk₀]
  exact this x

lemma post₃ (n m : ℤ) (h : n + 1 = m) : Function.Exact
    (post A (ShiftedHom.mk₀ z hz T.mor₂) (show z + n = n by omega))
    (post A (a := n) (b := 1) (c := m) T.mor₃ (by omega)) := by
  have := (preadditiveCoyoneda.obj (op A)).homologySequence_exact₃ T hT n m h
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  intro x
  simp only [post, AddMonoidHom.mk'_apply, Set.mem_range, ShiftedHom.comp_mk₀]
  have h2 := preadditiveCoyoneda_homologySequenceδ_apply T n m h (A := op A) x
  exact (Eq.congr_left h2.symm).trans (this x)

lemma post₁ (n m : ℤ) (h : n + 1 = m) : Function.Exact
    (post A (a := n) (b := 1) (c := m) T.mor₃ (by omega))
    (post A (ShiftedHom.mk₀ z hz T.mor₁) (show z + m = m by omega)) := by
  have := (preadditiveCoyoneda.obj (op A)).homologySequence_exact₁ T hT n m h
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  intro x
  simp only [post, AddMonoidHom.mk'_apply, Set.mem_range, ShiftedHom.comp_mk₀]
  refine (this x).trans ?_
  exact exists_congr fun y =>
    Eq.congr_left (preadditiveCoyoneda_homologySequenceδ_apply T n m h (A := op A) y)

lemma pre₂ (n : ℤ) : Function.Exact
    (pre A (ShiftedHom.mk₀ z hz T.mor₂) (show n + z = n by omega))
    (pre A (ShiftedHom.mk₀ z hz T.mor₁) (show n + z = n by omega)) := by
  have := (preadditiveYoneda.obj A).homologySequence_exact₂ _ (op_distinguished _ hT) n
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  intro x
  simp only [pre, AddMonoidHom.mk'_apply, Set.mem_range, ShiftedHom.mk₀_comp]
  exact this x

lemma pre₁ (n m : ℤ) (h : n + 1 = m) : Function.Exact
    (pre A (ShiftedHom.mk₀ z hz T.mor₁) (show n + z = n by omega))
    (pre A (a := 1) (b := n) (c := m) T.mor₃ (by omega)) := by
  have := (preadditiveYoneda.obj A).homologySequence_exact₃ _ (op_distinguished _ hT) n m h
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  intro x
  simp only [pre, AddMonoidHom.mk'_apply, Set.mem_range, ShiftedHom.mk₀_comp]
  have h2 := preadditiveYoneda_homologySequenceδ_apply T n m h (B := A) x
  exact (Eq.congr_left h2.symm).trans (this x)

lemma pre₃ (n m : ℤ) (h : n + 1 = m) : Function.Exact
    (pre A (a := 1) (b := n) (c := m) T.mor₃ (by omega))
    (pre A (ShiftedHom.mk₀ z hz T.mor₂) (show m + z = m by omega)) := by
  have := (preadditiveYoneda.obj A).homologySequence_exact₁ _ (op_distinguished _ hT) n m h
  rw [ShortComplex.ab_exact_iff_function_exact] at this
  intro x
  simp only [pre, AddMonoidHom.mk'_apply, Set.mem_range, ShiftedHom.mk₀_comp]
  refine (this x).trans ?_
  exact exists_congr fun y =>
    Eq.congr_left (preadditiveYoneda_homologySequenceδ_apply T n m h (B := A) y)

end tri

open OMA.S_mo_449322
section real
variable {A : Type 1} [Category.{0} A] [Abelian A] [HasExt.{0} A]
  {D : Type 1} [Category.{0} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (R : Realization A D)

abbrev rl (X Y : A) (n : ℕ) : Ext.{0} X Y n →+ ShiftedHom (R.H.obj X) (R.H.obj Y) (n : ℤ) := R.real

def Good (X Y : A) : Prop := ∀ n : ℕ, Function.Bijective (rl R X Y n)

lemma good0 (X Y : A) : Function.Bijective (rl R X Y 0) := by
  have := R.full
  have := R.faithful
  have h1 : Function.Bijective (fun f : X ⟶ Y => rl R X Y 0 (Ext.mk₀ f)) := by
    have : (fun f : X ⟶ Y => rl R X Y 0 (Ext.mk₀ f)) =
        (ShiftedHom.homEquiv ((0 : ℕ) : ℤ) (by simp)) ∘ R.H.map := by
      funext f
      exact R.real_mk₀ f
    rw [this]
    exact (Equiv.bijective _).comp ⟨R.H.map_injective, R.H.map_surjective⟩
  exact (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective X Y)).1 h1

lemma sqpost (X : A) {Y Z : A} {a b c : ℕ} (e : Ext.{0} Y Z b) (h : a + b = c) :
    (post (R.H.obj X) (R.real e) (by omega)).comp (rl R X Y a) =
      (rl R X Z c).comp (e.postcomp X h) := by
  ext x
  exact (R.real_comp x e h).symm

lemma sqpre (Z : A) {X Y : A} {a b c : ℕ} (e : Ext.{0} X Y a) (h : a + b = c) :
    (pre (R.H.obj Z) (R.real e) (by omega)).comp (rl R Y Z b) =
      (rl R X Z c).comp (e.precomp Z h) := by
  ext x
  exact (R.real_comp e x h).symm

section
variable {S : ShortComplex A} (hS : S.ShortExact) (X : A)
include hS

lemma d2 (n : ℕ) : Function.Exact
    (post (R.H.obj X) (R.real (Ext.mk₀ S.f)) (show ((0 : ℕ) : ℤ) + n = n by omega))
    (post (R.H.obj X) (R.real (Ext.mk₀ S.g)) (show ((0 : ℕ) : ℤ) + n = n by omega)) := by
  rw [R.real_mk₀, R.real_mk₀]
  exact post₂ _ (R.distinguished hS) _ _ _ _

lemma d3 (n m : ℕ) (h : n + 1 = m) : Function.Exact
    (post (R.H.obj X) (R.real (Ext.mk₀ S.g)) (show ((0 : ℕ) : ℤ) + n = n by omega))
    (post (R.H.obj X) (R.real hS.extClass) (show ((1 : ℕ) : ℤ) + n = m by omega)) := by
  rw [R.real_mk₀]
  exact post₃ _ (R.distinguished hS) _ _ _ _ _ (by omega)

lemma d1 (n m : ℕ) (h : n + 1 = m) : Function.Exact
    (post (R.H.obj X) (R.real hS.extClass) (show ((1 : ℕ) : ℤ) + n = m by omega))
    (post (R.H.obj X) (R.real (Ext.mk₀ S.f)) (show ((0 : ℕ) : ℤ) + m = m by omega)) := by
  rw [R.real_mk₀]
  exact post₁ _ (R.distinguished hS) _ _ _ _ _ (by omega)

lemma c2 (n : ℕ) : Function.Exact
    (pre (R.H.obj X) (R.real (Ext.mk₀ S.g)) (show (n : ℤ) + ((0 : ℕ) : ℤ) = n by omega))
    (pre (R.H.obj X) (R.real (Ext.mk₀ S.f)) (show (n : ℤ) + ((0 : ℕ) : ℤ) = n by omega)) := by
  rw [R.real_mk₀, R.real_mk₀]
  exact pre₂ _ (R.distinguished hS) _ _ _ _

lemma c1 (n m : ℕ) (h : 1 + n = m) : Function.Exact
    (pre (R.H.obj X) (R.real (Ext.mk₀ S.f)) (show (n : ℤ) + ((0 : ℕ) : ℤ) = n by omega))
    (pre (R.H.obj X) (R.real hS.extClass) (show (n : ℤ) + ((1 : ℕ) : ℤ) = m by omega)) := by
  rw [R.real_mk₀]
  exact pre₁ _ (R.distinguished hS) _ _ _ _ _ (by omega)

lemma c3 (n m : ℕ) (h : 1 + n = m) : Function.Exact
    (pre (R.H.obj X) (R.real hS.extClass) (show (n : ℤ) + ((1 : ℕ) : ℤ) = m by omega))
    (pre (R.H.obj X) (R.real (Ext.mk₀ S.g)) (show (m : ℤ) + ((0 : ℕ) : ℤ) = m by omega)) := by
  rw [R.real_mk₀]
  exact pre₃ _ (R.distinguished hS) _ _ _ _ _ (by omega)

lemma cov_mid (h1 : Good R X S.X₁) (h3 : Good R X S.X₃) : Good R X S.X₂ := by
  intro n
  cases n with
  | zero => exact good0 R _ _
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ (rl R X S.X₃ n) (rl R X S.X₁ (n + 1)) _ (rl R X S.X₃ (n + 1))
      (rl R X S.X₁ (n + 2))
      (sqpost R X hS.extClass rfl) (sqpost R X (Ext.mk₀ S.f) (add_zero _))
      (sqpost R X (Ext.mk₀ S.g) (add_zero _)) (sqpost R X hS.extClass rfl)
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₁' X hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₂' X hS (n + 1)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₃' X hS (n + 1) (n + 2) rfl))
      (d1 R hS X n (n + 1) rfl) (d2 R hS X (n + 1)) (d3 R hS X (n + 1) (n + 2) rfl)
      (h3 _).2 (h1 _) (h3 _) (h1 _).1

lemma cov_left (h2 : Good R X S.X₂) (h3 : Good R X S.X₃) : Good R X S.X₁ := by
  intro n
  cases n with
  | zero => exact good0 R _ _
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ (rl R X S.X₂ n) (rl R X S.X₃ n) _ (rl R X S.X₂ (n + 1))
      (rl R X S.X₃ (n + 1))
      (sqpost R X (Ext.mk₀ S.g) (add_zero _)) (sqpost R X hS.extClass rfl)
      (sqpost R X (Ext.mk₀ S.f) (add_zero _)) (sqpost R X (Ext.mk₀ S.g) (add_zero _))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₃' X hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₁' X hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₂' X hS (n + 1)))
      (d3 R hS X n (n + 1) rfl) (d1 R hS X n (n + 1) rfl) (d2 R hS X (n + 1))
      (h2 _).2 (h3 _) (h2 _) (h3 _).1

lemma con_mid (h1 : Good R S.X₁ X) (h3 : Good R S.X₃ X) : Good R S.X₂ X := by
  intro n
  cases n with
  | zero => exact good0 R _ _
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ (rl R S.X₁ X n) (rl R S.X₃ X (n + 1)) _ (rl R S.X₁ X (n + 1))
      (rl R S.X₃ X (n + 2))
      (sqpre R X hS.extClass (add_comm _ _)) (sqpre R X (Ext.mk₀ S.g) (zero_add _))
      (sqpre R X (Ext.mk₀ S.f) (zero_add _)) (sqpre R X hS.extClass (add_comm _ _))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₃' hS X n (n + 1) (add_comm _ _)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₂' hS X (n + 1)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' hS X (n + 1) (n + 2) (add_comm _ _)))
      (c3 R hS X n (n + 1) (add_comm _ _)) (c2 R hS X (n + 1))
      (c1 R hS X (n + 1) (n + 2) (add_comm _ _))
      (h1 _).2 (h3 _) (h1 _) (h3 _).1

lemma con_right (h1 : Good R S.X₁ X) (h2 : Good R S.X₂ X) : Good R S.X₃ X := by
  intro n
  cases n with
  | zero => exact good0 R _ _
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ (rl R S.X₂ X n) (rl R S.X₁ X n) _ (rl R S.X₂ X (n + 1))
      (rl R S.X₁ X (n + 1))
      (sqpre R X (Ext.mk₀ S.f) (zero_add _)) (sqpre R X hS.extClass (add_comm _ _))
      (sqpre R X (Ext.mk₀ S.g) (zero_add _)) (sqpre R X (Ext.mk₀ S.f) (zero_add _))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' hS X n (n + 1) (add_comm _ _)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₃' hS X n (n + 1) (add_comm _ _)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₂' hS X (n + 1)))
      (c1 R hS X n (n + 1) (add_comm _ _)) (c3 R hS X n (n + 1) (add_comm _ _))
      (c2 R hS X (n + 1))
      (h2 _).2 (h1 _) (h2 _) (h1 _).1
end

lemma good_isoY {X Y Y' : A} (i : Y ≅ Y') (h : Good R X Y) : Good R X Y' := by
  intro n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro e he
    have h1 : R.real (e.comp (Ext.mk₀ i.inv) (add_zero n)) = 0 := by
      rw [R.real_comp e _ (add_zero n)]
      erw [he]
      exact ShiftedHom.zero_comp _ _ _ _
    have h2 := (injective_iff_map_eq_zero _).1 (h n).1 _ h1
    have h3 := congrArg (fun x => x.comp (Ext.mk₀ i.hom) (add_zero n)) h2
    simpa using h3
  · intro y
    obtain ⟨x, hx⟩ := (h n).2 (y.comp (R.real (Ext.mk₀ i.inv)) (by omega))
    refine ⟨x.comp (Ext.mk₀ i.hom) (add_zero n), ?_⟩
    refine (R.real_comp x _ (add_zero n)).trans ?_
    refine (congrArg (fun z => ShiftedHom.comp z _ _) hx).trans ?_
    rw [R.real_mk₀, R.real_mk₀, ShiftedHom.comp_mk₀, ShiftedHom.comp_mk₀, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, i.inv_hom_id]
    simp

lemma good_isoX {X X' Y : A} (i : X ≅ X') (h : Good R X Y) : Good R X' Y := by
  intro n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro e he
    have h1 : R.real ((Ext.mk₀ i.hom).comp e (zero_add n)) = 0 := by
      rw [R.real_comp _ e (zero_add n)]
      erw [he]
      exact ShiftedHom.comp_zero _ _ _
    have h2 := (injective_iff_map_eq_zero _).1 (h n).1 _ h1
    have h3 := congrArg (fun x => (Ext.mk₀ i.inv).comp x (zero_add n)) h2
    simpa using h3
  · intro y
    obtain ⟨x, hx⟩ := (h n).2 ((R.real (Ext.mk₀ i.hom)).comp y (by omega))
    refine ⟨(Ext.mk₀ i.inv).comp x (zero_add n), ?_⟩
    refine (R.real_comp _ x (zero_add n)).trans ?_
    refine (congrArg (fun z => ShiftedHom.comp _ z _) hx).trans ?_
    rw [R.real_mk₀, R.real_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.mk₀_comp, ← Category.assoc,
      ← Functor.map_comp, i.inv_hom_id]
    simp

lemma ses1 {P X : A} (f : P ⟶ X) :
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f)]; simp)).ShortExact where
  exact := by
    let φ : ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f)]; simp) ⟶
        ShortComplex.mk (kernel.ι f) f (kernel.condition f) :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := Abelian.image.ι f }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (Abelian.image.ι f))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel f)

lemma ses2 {P X : A} (f : P ⟶ X) :
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition _)).ShortExact where
  exact := ShortComplex.exact_kernel _

lemma devY (X : A) {Y Q : A} (f : Y ⟶ Q) (h1 : Good R X (kernel f)) (h2 : Good R X (cokernel f))
    (h3 : Good R X Q) : Good R X Y :=
  cov_mid R (ses1 f) X h1 (cov_left R (ses2 f) X h3 h2)

lemma devX (Y : A) {P X : A} (f : P ⟶ X) (h1 : Good R (kernel f) Y) (h2 : Good R (cokernel f) Y)
    (h3 : Good R P Y) : Good R X Y :=
  con_mid R (ses2 f) Y (con_right R (ses1 f) Y h1 h3) h2

variable {AU : Type 1} [Category.{0} AU] [Abelian AU] [HasExt.{0} AU]
  {DU : Type 1} [Category.{0} DU] [Preadditive DU] [HasZeroObject DU] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DU]
  {AZ : Type 1} [Category.{0} AZ] [Abelian AZ] [HasExt.{0} AZ]
  {DZ : Type 1} [Category.{0} DZ] [Preadditive DZ] [HasZeroObject DZ] [HasShift DZ ℤ]
  [∀ n : ℤ, (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
  {R} {RU : Realization AU DU} {RZ : Realization AZ DZ} (g : Gluing R RU RZ)
include g

lemma good_jst (hU : Beilinson RU) (F : A) (G : AU) : Good R F (g.jst.F.obj G) := by
  intro n
  haveI := g.jre.add
  haveI := g.jre.lim
  haveI := g.jre.colim
  haveI := g.jst.add
  haveI := g.jst.lim
  haveI := g.jst.colim
  refine (Function.Bijective.of_comp_iff' (g.adjst_bijective F G n) _).1 ?_
  have h := (hU _ _ n).comp (adj_bij₁ g.jre.F g.jst.F g.adjst F G n)
  convert h using 1
  funext e
  refine (congrArg (fun z => z ≫ (shiftFunctor DU (n : ℤ)).map
    (RU.H.map (g.adjst.counit.app G))) (g.jreD_real e)).trans ?_
  refine Eq.trans ?_ (RU.real_comp (g.jre.ext e) (Ext.mk₀ (g.adjst.counit.app G))
    (add_zero n)).symm
  rw [RU.real_mk₀]
  exact (ShiftedHom.comp_mk₀ _ _ _ _).symm

lemma good_jsh (hU : Beilinson RU) (F : AU) (G : A) : Good R (g.jsh.F.obj F) G := by
  intro n
  haveI := g.jre.add
  haveI := g.jre.lim
  haveI := g.jre.colim
  haveI := g.jsh.add
  haveI := g.jsh.lim
  haveI := g.jsh.colim
  refine (Function.Bijective.of_comp_iff' (g.adjsh_bijective F G n) _).1 ?_
  have h := (hU _ _ n).comp (adj_bij₂ g.jsh.F g.jre.F g.adjsh F G n)
  convert h using 1
  funext e
  refine (congrArg (fun z => RU.H.map (g.adjsh.unit.app F) ≫ z) (g.jreD_real e)).trans ?_
  refine Eq.trans ?_ (RU.real_comp (Ext.mk₀ (g.adjsh.unit.app F)) (g.jre.ext e)
    (zero_add n)).symm
  rw [RU.real_mk₀]
  exact (ShiftedHom.mk₀_comp _ _ _ _).symm

lemma inc_ext0 (hZ : Beilinson RZ) {F G : AZ} (u : g.inc.F.obj F ⟶ g.inc.F.obj G) :
    ∃ a : Ext.{0} F G 0, g.inc.ext a = Ext.mk₀ u := by
  obtain ⟨y, hy⟩ := (g.incD_bijective F G 0).2 (R.real (Ext.mk₀ u))
  obtain ⟨a, rfl⟩ := (hZ F G 0).2 y
  exact ⟨a, (good0 R _ _).1 ((g.incD_real a).symm.trans hy)⟩

/-- Vanishing cycles make every Ext class between objects from Z come from Z. -/
lemma inc_surj (hZ : Beilinson RZ) {F G : AZ} {n : ℕ}
    (e : Ext.{0} (g.inc.F.obj F) (g.inc.F.obj G) n) : ∃ a : Ext.{0} F G n, g.inc.ext a = e := by
  haveI := g.inc.add
  haveI := g.inc.lim
  haveI := g.inc.colim
  haveI := g.T.add
  haveI := g.T.lim
  haveI := g.T.colim
  haveI := g.Phi.add
  haveI := g.Phi.lim
  haveI := g.Phi.colim
  haveI := g.toId_iso F
  haveI := g.toPhi_iso G
  have h1 := ext_nat g.T.F (𝟭 A) g.toId e
  have h2 := ext_nat g.T.F (g.Phi.F ⋙ g.inc.F) g.toPhi e
  rw [ext_id] at h1
  rw [ext_comp] at h2
  obtain ⟨a, ha⟩ := inc_ext0 g hZ (F := F) (G := g.Phi.F.obj (g.inc.F.obj F))
    (inv (g.toId.app (g.inc.F.obj F)) ≫ g.toPhi.app (g.inc.F.obj F))
  obtain ⟨b, hb⟩ := inc_ext0 g hZ (F := g.Phi.F.obj (g.inc.F.obj G)) (G := G)
    (inv (g.toPhi.app (g.inc.F.obj G)) ≫ g.toId.app (g.inc.F.obj G))
  change Ext.mapExactFunctor g.inc.F a = _ at ha
  change Ext.mapExactFunctor g.inc.F b = _ at hb
  have k : (Ext.mk₀ (g.toPhi.app (g.inc.F.obj F))).comp
      (((e.mapExactFunctor g.Phi.F).mapExactFunctor g.inc.F).comp
        (Ext.mk₀ (inv (g.toPhi.app (g.inc.F.obj G)) ≫ g.toId.app (g.inc.F.obj G)))
        (add_zero n)) (zero_add n) =
      (e.mapExactFunctor g.T.F).comp (Ext.mk₀ (g.toId.app (g.inc.F.obj G))) (add_zero n) := by
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans ?_
    refine (congrArg (fun x => Ext.comp x (Ext.mk₀ (inv (g.toPhi.app (g.inc.F.obj G)) ≫
      g.toId.app (g.inc.F.obj G))) (add_zero n)) h2.symm).trans ?_
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
    rw [Ext.mk₀_comp_mk₀, IsIso.hom_inv_id_assoc]
  refine ⟨a.comp ((e.mapExactFunctor g.Phi.F).comp b (add_zero n)) (zero_add n), ?_⟩
  change Ext.mapExactFunctor g.inc.F _ = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, ha, hb]
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).symm.trans ?_
  refine (congrArg (fun x => (Ext.mk₀ (inv (g.toId.app (g.inc.F.obj F)))).comp x (zero_add n))
    (k.trans h1)).trans ?_
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  rw [IsIso.inv_hom_id]
  exact Ext.mk₀_id_comp _

lemma good_inc (hZ : Beilinson RZ) (F G : AZ) : Good R (g.inc.F.obj F) (g.inc.F.obj G) := by
  intro n
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := inc_surj g hZ x
    obtain ⟨b, rfl⟩ := inc_surj g hZ y
    have := (g.incD_real a).trans (hxy.trans (g.incD_real b).symm)
    rw [(hZ F G n).1 ((g.incD_bijective F G n).1 this)]
  · intro y
    obtain ⟨z, rfl⟩ := (g.incD_bijective F G n).2 y
    obtain ⟨a, rfl⟩ := (hZ F G n).2 z
    exact ⟨g.inc.ext a, (g.incD_real a).symm⟩

lemma good_supp (hZ : Beilinson RZ) {F G : A} (hF : IsZero (g.jre.F.obj F))
    (hG : IsZero (g.jre.F.obj G)) : Good R F G := by
  obtain ⟨F', ⟨i⟩⟩ := g.supported F hF
  obtain ⟨G', ⟨j⟩⟩ := g.supported G hG
  exact good_isoX R i (good_isoY R j (good_inc g hZ F' G'))

lemma ker_zero {X Y : A} (f : X ⟶ Y) (hf : IsIso (g.jre.F.map f)) :
    IsZero (g.jre.F.obj (kernel f)) := by
  haveI := g.jre.add
  haveI := g.jre.lim
  refine IsZero.of_mono_eq_zero (g.jre.F.map (kernel.ι f)) ?_
  rw [← cancel_mono (g.jre.F.map f), ← Functor.map_comp, kernel.condition]
  simp

lemma coker_zero {X Y : A} (f : X ⟶ Y) (hf : IsIso (g.jre.F.map f)) :
    IsZero (g.jre.F.obj (cokernel f)) := by
  haveI := g.jre.add
  haveI := g.jre.colim
  refine IsZero.of_epi_eq_zero (g.jre.F.map (cokernel.π f)) ?_
  rw [← cancel_epi (g.jre.F.map f), ← Functor.map_comp, cokernel.condition]
  simp

lemma iso_unit (Y : A) : IsIso (g.jre.F.map (g.adjst.unit.app Y)) := by
  haveI := g.counit_iso (g.jre.F.obj Y)
  have h := g.adjst.left_triangle_components Y
  rw [← IsIso.eq_comp_inv, Category.id_comp] at h
  rw [h]
  infer_instance

lemma iso_counit (Y : A) : IsIso (g.jre.F.map (g.adjsh.counit.app Y)) := by
  haveI := g.unit_iso (g.jre.F.obj Y)
  have h := g.adjsh.right_triangle_components Y
  rw [← IsIso.eq_inv_comp, Category.comp_id] at h
  rw [h]
  infer_instance

lemma good_all (hU : Beilinson RU) (hZ : Beilinson RZ) (X Y : A) : Good R X Y := by
  have hs : ∀ X : A, IsZero (g.jre.F.obj X) → Good R X Y := fun X hX =>
    devY R X (g.adjst.unit.app Y)
      (good_supp g hZ hX (ker_zero g _ (iso_unit g Y)))
      (good_supp g hZ hX (coker_zero g _ (iso_unit g Y)))
      (good_jst g hU _ _)
  exact devX R Y (g.adjsh.counit.app X)
    (hs _ (ker_zero g _ (iso_counit g X))) (hs _ (coker_zero g _ (iso_counit g X)))
    (good_jsh g hU _ _)

end real
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_449322.main := by
  intro A _ _ _ D _ _ _ _ _ _ AU _ _ _ DU _ _ _ _ _ _ AZ _ _ _ DZ _ _ _ _ _ _ R RU RZ ⟨g⟩ hU hZ
  exact fun X Y n => OMA_Helpers.good_all g hU hZ X Y n
