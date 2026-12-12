import OMAStatements.S_mo_511777
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open CategoryTheory CategoryTheory.Limits OMA.S_mo_511777
open scoped ModuleCat.Algebra
noncomputable section
namespace Counter
universe u v

section
open DerivedCategory ZeroObject
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {A B : C} (d : A ⟶ B)

def D : CochainComplex C ℤ where
  X i := if i = 0 then A else if i = 1 then B else 0
  d i j := if h : i = 0 ∧ j = 1 then by
      obtain ⟨rfl, rfl⟩ := h
      exact d
    else 0
  shape i j h := by
    rw [dif_neg]
    rintro ⟨rfl, rfl⟩
    exact h (by decide)
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · rw [dif_neg (show ¬ (j = 0 ∧ k = 1) by omega), comp_zero]
    · rw [dif_neg h, zero_comp]

omit [HasDerivedCategory C] in
lemma dz (i : ℤ) (h : i ≠ 0) (g : i ≠ 1) : IsZero ((D d).X i) := by
  simpa [D, h, g] using (isZero_zero C)

lemma ge (h : ¬ Mono d) (n : ℤ) (hn : 0 < n) [e : (Q.obj (D d)).IsGE n] : False := by
  have := (isGE_Q_obj_iff _ _).mp e
  have a := (D d).exactAt_of_isGE n 0 hn
  rw [HomologicalComplex.exactAt_iff' _ (-1) _ 1 (ComplexShape.prev_eq' _ (by decide))
    (ComplexShape.next_eq' _ (by decide)),
    ShortComplex.exact_iff_mono _ ((dz d (-1) (by decide) (by decide)).eq_of_src _ _)] at a
  exact h a

lemma le (h : ¬ Epi d) (n : ℤ) (hn : n < 1) [e : (Q.obj (D d)).IsLE n] : False := by
  have := (isLE_Q_obj_iff _ _).mp e
  have a := (D d).exactAt_of_isLE n 1 hn
  rw [HomologicalComplex.exactAt_iff' _ 0 _ 2 (ComplexShape.prev_eq' _ (by decide))
    (ComplexShape.next_eq' _ (by decide)),
    ShortComplex.exact_iff_epi _ ((dz d 2 (by decide) (by decide)).eq_of_tgt _ _)] at a
  exact h a

lemma impossible (hm : ¬ Mono d) (he : ¬ Epi d) (M : C) (n : ℤ)
    (e : Q.obj (D d) ≅ ((singleFunctor C 0).obj M)⟦n⟧) : False := by
  let t := (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory C))
  by_cases hn : 0 < -n
  · have := t.isGE_shift ((singleFunctor C 0).obj M) 0 n (-n)
    have := t.isGE_of_iso e.symm (-n)
    exact ge d hm (-n) hn
  · have := t.isLE_shift ((singleFunctor C 0).obj M) 0 n (-n)
    have := t.isLE_of_iso e.symm (-n)
    exact le d he (-n) (by omega)

lemma surj (K L : CochainComplex C ℤ) [K.IsKProjective] (f : Q.obj K ⟶ Q.obj L) :
    ∃ g : K ⟶ L, Q.map g = f := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (q.obj L)).surjective f
  exact ⟨q.preimage g, by change Qh.map (q.map _) = f; rw [q.map_preimage, hg]⟩

omit [HasDerivedCategory C] in
lemma upper : (D d).IsStrictlyLE 1 :=
  (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => dz d i (by omega) (by omega)

omit [HasDerivedCategory C] in
lemma kp [Projective A] [Projective B] : (D d).IsKProjective := by
  have := upper d
  have : ∀ i, Projective ((D d).X i) := by
    intro i
    by_cases h : i = 0
    · subst i; exact ‹Projective A›
    by_cases g : i = 1
    · subst i; exact ‹Projective B›
    exact (dz d i h g).projective
  exact CochainComplex.isKProjective_of_projective _ 1

variable [Projective A] [Projective B]

lemma neg (hz : ∀ f : B ⟶ A, f = 0) (i : ℤ) (hi : i < 0)
    (f : Q.obj (D d) ⟶ (Q.obj (D d))⟦i⟧) : f = 0 := by
  have := kp d
  let e := (Q.commShiftIso i).app (D d)
  obtain ⟨g, hg⟩ := surj (D d) ((D d)⟦i⟧) (f ≫ e.inv)
  have h : g = 0 := by
    ext j
    by_cases h : j = 1 ∧ i = -1
    · obtain ⟨rfl, rfl⟩ := h
      exact hz (g.f 1)
    by_cases hj : j = 0 ∨ j = 1
    · exact (dz d (j+i) (by omega) (by omega)).eq_of_tgt _ _
    exact (dz d j (by omega) (by omega)).eq_of_src _ _
  rw [h, Functor.map_zero] at hg
  rw [← cancel_mono e.inv, zero_comp, hg]

variable (k : Type*) [Field k] [Linear k C]

lemma scalar (hm : ¬ Mono d) (hd : d ≠ 0)
    (ha : ∀ f : A ⟶ A, ∃ a : k, f = a • 𝟙 A)
    (hb : ∀ f : B ⟶ B, ∃ a : k, f = a • 𝟙 B) :
    HasScalarEnd k (Q.obj (D d)) := by
  have := kp d
  constructor
  · have : Nontrivial (End (Q.obj (D d))) := by
      refine ⟨𝟙 _, 0, fun h => ?_⟩
      have z := (IsZero.iff_id_eq_zero _).mpr h
      have : (Q.obj (D d)).IsGE 1 :=
        (isGE_iff _ _).mpr fun i _ => (homologyFunctor C i).map_isZero z
      exact ge d hm 1 (by decide)
    exact (algebraMap k _).injective
  · intro f
    obtain ⟨g, rfl⟩ := surj (D d) (D d) f
    obtain ⟨a, h⟩ := ha (g.f 0)
    obtain ⟨b, l⟩ := hb (g.f 1)
    have hab : a = b := by
      have w : (g.f 0 : A ⟶ A) ≫ d = d ≫ (g.f 1 : B ⟶ B) := g.comm 0 1
      rw [h, l] at w
      change (a • 𝟙 A) ≫ d = d ≫ (b • 𝟙 B) at w
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at w
      exact smul_left_injective k hd w
    subst b
    have hg : g = a • 𝟙 (D d) := by
      ext i
      by_cases hi : i = 0
      · subst i; exact h
      by_cases hj : i = 1
      · subst i; exact l
      exact (dz d i hi hj).eq_of_src _ _
    refine ⟨a, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, hg, Functor.map_smul, Q.map_id]
    rfl
end

section
variable {R : Type u} [Ring R]

abbrev I (e : R) := LinearMap.range (LinearMap.mulRight R e)
abbrev P (e : R) := ModuleCat.of R (I e)
def gen (e : R) : I e := ⟨e, 1, one_mul e⟩

lemma fixed {e : R} (h : e * e = e) (x : I e) : x.val * e = x.val := by
  obtain ⟨x, y, rfl⟩ := x
  change y * e * e = y * e
  rw [mul_assoc, h]

lemma proj {e : R} (h : e * e = e) : Projective (P e) := by
  have : Projective (ModuleCat.of R R) := ModuleCat.projective_of_categoryTheory_projective _
  apply Retract.projective (Y := ModuleCat.of R R)
  refine ⟨ModuleCat.ofHom (I e).subtype, ModuleCat.ofHom (LinearMap.mulRight R e).rangeRestrict, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (fixed h x)

lemma fg (e : R) : Module.Finite R (P e) :=
  Module.Finite.of_surjective _ (LinearMap.range_rangeRestrict (LinearMap.mulRight R e) |>
    LinearMap.range_eq_top.mp)

lemma gent {e b : R} {f g : P e ⟶ P b}
    (h : f.hom (gen e) = g.hom (gen e)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := (show (x : I e).val ∈ I e from x.property)
  have he : x = y • gen e := Subtype.ext hy.symm
  rw [he, map_smul, map_smul, h]

lemma corner {e b : R} (he : e * e = e) (hb : b * b = b)
    (f : P e ⟶ P b) :
    let x := (f.hom (gen e) : I b).val
    e * x * b = x := by
  have h : e • gen e = gen e := Subtype.ext he
  have l := congrArg (fun y : I e => f.hom y) h
  dsimp only at l
  rw [map_smul] at l
  have m : e * (f.hom (gen e) : I b).val = (f.hom (gen e) : I b).val :=
    congrArg Subtype.val l
  dsimp only
  rw [m, fixed hb]

lemma backwards {e b : R} (he : e * e = e) (hb : b * b = b)
    (hz : ∀ x, e * x * b = 0) (f : P e ⟶ P b) : f = 0 := by
  apply gent
  exact Subtype.ext ((corner he hb f).symm.trans (hz _))

def ScalarMaps (k : Type*) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (X : C) : Prop :=
  ∀ f : X ⟶ X, ∃ a : k, f = a • 𝟙 X

lemma ends (k : Type*) [Field k] [Algebra k R] {e : R} (he : e * e = e)
    (hs : ∀ x, ∃ a : k, e * x * e = a • e) : ScalarMaps k (P e) := by
  intro f
  obtain ⟨a, ha⟩ := hs (f.hom (gen e) : I e).val
  refine ⟨a, gent (Subtype.ext ?_)⟩
  rw [← corner he he f, ha]
  change a • e = algebraMap k R a * e
  rw [Algebra.smul_def]

lemma arrow {e b a r s : R} (ha : a ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hea : e * a = a) (hab : a * b = a) (hre : r * e = r) (hbs : b * s = s)
    (hra : r * a = 0) (has : a * s = 0) :
    ∃ d : P e ⟶ P b, d ≠ 0 ∧ ¬ Mono d ∧ ¬ Epi d := by
  let d : P e ⟶ P b := ModuleCat.ofHom
    (((LinearMap.mulRight R a).comp (I e).subtype).codRestrict (I b)
      fun x => ⟨x.val * a, show x.val * a * b = x.val * a by rw [mul_assoc, hab]⟩)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro h
    have z := congrArg (fun f : P e ⟶ P b => (f.hom (gen e) : I b).val) h
    exact ha (hea.symm.trans z)
  · intro h
    let x : I e := ⟨r, r, hre⟩
    have l : d.hom x = d.hom 0 := by
      rw [map_zero]
      exact Subtype.ext hra
    have w : x = 0 := (ModuleCat.mono_iff_injective d).mp h l
    exact hr (congrArg Subtype.val w)
  · intro h
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective d).mp h (gen b)
    have w : (x : I e).val * a = b := congrArg Subtype.val hx
    apply hs
    rw [← hbs, ← w, mul_assoc, has, mul_zero]

variable [HasDerivedCategory (ModuleCat.{u} R)]

lemma bounded {e b : R} (d : P e ⟶ P b) :
    InBoundedFG (DerivedCategory.Q.obj (D d)) := by
  refine ⟨D d, 0, 1, (CochainComplex.isStrictlyGE_iff _ _).mpr
    (fun i hi => dz d i (by omega) (by omega)), upper d, ?_, ⟨Iso.refl _⟩⟩
  intro i
  by_cases h : i = 0
  · subst i; exact fg e
  by_cases g : i = 1
  · subst i; exact fg b
  have : Subsingleton ((D d).X i) :=
    ModuleCat.isZero_iff_subsingleton.mp (dz d i h g)
  infer_instance
end

section
open MulOpposite
abbrev T := Fin 3 × Fin 2
variable (k : Type u) [Field k]
abbrev N := Nakayama k 3 2 (by decide)
abbrev πN := RingQuot.mkAlgHom k (PathRel k 3 2 (by decide))
def p (i : Fin 3) (j : Fin 2) : N k := πN k (pathGen k (i,j))

lemma prod (i : Fin 3) (j : Fin 2) (l : Fin 3) (m : Fin 2) :
    p k i j * p k l m =
      if h : (i.val + j.val) % 3 = l.val ∧ j.val + m.val < 2 then
        p k i ⟨j.val + m.val, h.2⟩ else 0 := by
  have h := RingQuot.mkAlgHom_rel k
    (PathRel.mul (s := 3) (t := 2) (k := k) (ht := by decide) (i,j) (l,m))
  rw [map_mul] at h
  unfold p πN
  rw [h]
  split <;> simp_all only [dite_false, map_zero]

lemma expand (i : Fin 3) (x : N k) :
    ∃ a b : k, p k i 0 * x = a • p k i 0 + b • p k i 1 := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (PathRel k 3 2 (by decide)) x
  suffices ∀ j, ∃ a b : k, p k i j * πN k y = a • p k i 0 + b • p k i 1 from this 0
  induction y using FreeAlgebra.induction with
  | grade0 a =>
    intro j
    rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
    fin_cases j
    · exact ⟨a, 0, by simp⟩
    · exact ⟨0, a, by simp⟩
  | grade1 q =>
    intro j
    obtain ⟨l,m⟩ := q
    change ∃ a b : k, p k i j * p k l m = a • p k i 0 + b • p k i 1
    rw [prod]
    split
    · rename_i h
      generalize (⟨j.val + m.val, h.2⟩ : Fin 2) = n
      fin_cases n
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
  | mul x y hx hy =>
    intro j
    obtain ⟨a,b,h⟩ := hx j
    obtain ⟨c,d,g⟩ := hy 0
    obtain ⟨r,s,l⟩ := hy 1
    refine ⟨a*c+b*r, a*d+b*s, ?_⟩
    rw [map_mul, ← mul_assoc, h, add_mul, smul_mul_assoc, smul_mul_assoc, g, l]
    simp only [smul_add, smul_smul, add_smul]
    abel
  | add x y hx hy =>
    intro j
    obtain ⟨a,b,h⟩ := hx j
    obtain ⟨c,d,g⟩ := hy j
    refine ⟨a+c,b+d,?_⟩
    rw [map_add, mul_add, h, g, add_smul, add_smul]
    abel

abbrev V := Fin 3 → k × k

def act (q : T) : Module.End k (V k) where
  toFun x l := if l = q.1 then
    if q.2 = 0 then x l else ((x (l + 1)).2, 0)
    else 0
  map_add' x y := by
    funext l
    split_ifs <;> simp_all
  map_smul' a x := by
    funext l
    split_ifs <;> simp_all

lemma rel : ∀ ⦃x y⦄, PathRel k 3 2 (by decide) x y →
    FreeAlgebra.lift k (act k) x = FreeAlgebra.lift k (act k) y := by
  intro x y h
  cases h with
  | unit =>
    rw [map_one, map_sum]
    simp only [pathGen, FreeAlgebra.lift_ι_apply, Fin.sum_univ_three]
    apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;> simp [act]
  | mul q r =>
    obtain ⟨i,j⟩ := q
    obtain ⟨l,m⟩ := r
    rw [map_mul]
    have h : (i.val + j.val) % 3 = l.val ↔ (if j = 0 then i else i + 1) = l := by
      fin_cases j <;> simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt i.isLt]
    split <;> rename_i hq
    all_goals
      try
        have hl := h.mp hq.1
        have ht := hq.2
      simp only [pathGen, FreeAlgebra.lift_ι_apply, map_zero]
      apply LinearMap.ext
      intro x
      funext a
      by_cases ha : a = i
      · subst a
        fin_cases j <;> fin_cases m <;>
          simp_all [act, Module.End.mul_apply] <;> split <;> simp
      · simp [act, Module.End.mul_apply, ha]

lemma nz (i : Fin 3) : op (p k i 1) ≠ 0 := by
  intro h
  have g : p k i 1 = 0 := congrArg unop h
  have w := congrArg (RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (act k), rel k⟩) g
  rw [map_zero] at w
  unfold p πN pathGen at w
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply] at w
  have z := congrArg (fun f : Module.End k (V k) => (f (fun _ => (0,1)) i).1) w
  simp [act] at z

abbrev E (i : Fin 3) := op (p k i 0)

lemma idem (i : Fin 3) : E k i * E k i = E k i := by
  apply unop_injective
  change p k i 0 * p k i 0 = p k i 0
  rw [prod, dif_pos (by simp [Nat.mod_eq_of_lt i.isLt])]
  rfl

lemma diag (i : Fin 3) (x : (N k)ᵐᵒᵖ) : ∃ a : k, E k i * x * E k i = a • E k i := by
  obtain ⟨a,b,h⟩ := expand k i x.unop
  refine ⟨a, unop_injective ?_⟩
  change p k i 0 * (x.unop * p k i 0) = a • p k i 0
  rw [← mul_assoc, h, add_mul, smul_mul_assoc, smul_mul_assoc,
    show p k i 0 * p k i 0 = p k i 0 from congrArg unop (idem k i),
    prod, dif_neg (by fin_cases i <;> decide), smul_zero, add_zero]

lemma rev (x : (N k)ᵐᵒᵖ) : E k 0 * x * E k 1 = 0 := by
  obtain ⟨a,b,h⟩ := expand k 1 x.unop
  apply unop_injective
  change p k 1 0 * (x.unop * p k 0 0) = 0
  rw [← mul_assoc, h, add_mul, smul_mul_assoc, smul_mul_assoc,
    prod, dif_neg (by decide), prod, dif_neg (by decide), smul_zero, smul_zero, add_zero]

lemma differential :
    ∃ d : P (E k 1) ⟶ P (E k 0), d ≠ 0 ∧ ¬ Mono d ∧ ¬ Epi d := by
  apply arrow (nz k 0) (nz k 1) (nz k 2)
  all_goals
    apply unop_injective
    simp only [E, unop_mul, unop_op, MulOpposite.unop_zero]
    rw [prod]
    first | rw [dif_pos (by decide)]; rfl | rw [dif_neg (by decide)]

end

lemma counter (k : Type u) [Field k] :
    let R := (N k)ᵐᵒᵖ
    letI := HasDerivedCategory.standard (ModuleCat.{u} R)
    ∃ X : DerivedCategory (ModuleCat.{u} R), InBoundedFG X ∧ HasScalarEnd k X ∧
      (∀ i : ℤ, i < 0 → ∀ f : X ⟶ X⟦i⟧, f = 0) ∧
      ∀ (M : ModuleCat.{u} R) (n : ℤ),
        (X ≅ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)⟦n⟧) → False := by
  intro R
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  obtain ⟨d, hd, hm, he⟩ := differential k
  have := proj (idem k 1)
  have := proj (idem k 0)
  have hs := scalar d k hm hd (ends k (idem k 1) (diag k 1))
    (ends k (idem k 0) (diag k 0))
  have hn := neg d (backwards (idem k 0) (idem k 1) (rev k))
  exact ⟨_, bounded d, hs, hn, impossible d hm he⟩

end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511777.main) :=
  by
    intro h
    let k := AlgebraicClosure (ULift ℚ)
    obtain ⟨X, hb, hs, hn, hx⟩ := Counter.counter k
    obtain ⟨M, n, _, _, ⟨e⟩⟩ := h k 3 2 (by decide) (by decide) X hb hs hn
    exact hx M n e
