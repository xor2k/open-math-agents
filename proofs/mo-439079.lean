import OMAStatements.S_mo_439079
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

universe u

namespace OMA_Helpers
open OMA.S_mo_439079

variable {X S : Scheme.{u}}

lemma inj_of_conn (f : X ⟶ S) [AlgebraicGeometry.IsFinite f]
    (h : ∀ s : S, ConnectedSpace (f.fiber s)) : Function.Injective f := by
  intro x y he
  let e := f.fiberHomeo (f y)
  have : ConnectedSpace (f.fiber (f y)) := h _
  have : Subsingleton (f.fiber (f y)) := subsingleton_of_preconnected_totallyDisconnected
  exact congrArg Subtype.val (e.symm.injective
    (Subsingleton.elim (e.symm ⟨x, he⟩) (e.symm ⟨y, rfl⟩)))

lemma univ_iff (f : X ⟶ S) : UniversallyInjective f ↔
    ∀ (K : Type u) [Field K], Function.Injective (fun g : Spec (.of K) ⟶ X => g ≫ f) :=
  (tfae_universallyInjective f).out 0 1

lemma univ_of_inj (f : X ⟶ S) [IsSeparated f] (z : S ⟶ X)
    (hz : z ≫ f = 𝟙 S) (hi : Function.Injective f) : UniversallyInjective f := by
  have : Surjective z := ⟨fun x => ⟨f x, hi (by rw [← Scheme.Hom.comp_apply, hz]; rfl)⟩⟩
  rw [univ_iff]
  intro K inst
  have aux (a : Spec (.of K) ⟶ X) : a = (a ≫ f) ≫ z := by
    refine ext_of_isDominant_of_isSeparated f (by simp [hz]) (pullback.fst a z) ?_
    rw [← Category.assoc, ← Category.assoc, pullback.condition, Category.assoc _ z f, hz]
    simp
  intro a b hab
  change a ≫ f = b ≫ f at hab
  exact (aux a).trans (by rw [hab, ← aux b])

lemma one_left (A : CommGrp (Over S)) {Y : Scheme.{u}} (t : Y ⟶ S) :
    (1 : Over.mk t ⟶ A.X).left = t ≫ (unitOver A).left := by
  have : (1 : Over.mk t ⟶ A.X) = Over.homMk t (by simp) ≫ unitOver A :=
    (MonObj.comp_one _).symm
  rw [this]; rfl

lemma mul_eq (A : CommGrp (Over S)) {T : Over S} (x : T ⟶ A.X) (m : ℕ) :
    x ≫ multiplication A m = x ^ m := by
  rw [multiplication, MonObj.comp_pow]; simp

lemma unit_w (A : CommGrp (Over S)) : (unitOver A).left ≫ A.X.hom = 𝟙 S := by
  simpa using Over.w (unitOver A)

variable {p : ℕ} (G : PDivisibleGroup p S)

lemma all_levels (h : UniversallyInjective (G.levels.obj 1).X.hom) (n : ℕ) :
    UniversallyInjective (G.levels.obj n).X.hom := by
  rw [univ_iff]
  intro K inst a b hab
  change a ≫ (G.levels.obj n).X.hom = b ≫ (G.levels.obj n).X.hom at hab
  let t := a ≫ (G.levels.obj n).X.hom
  let A : Over.mk t ⟶ (G.levels.obj n).X := Over.homMk a rfl
  let B : Over.mk t ⟶ (G.levels.obj n).X := Over.homMk b hab.symm
  have key : ∀ x : Over.mk t ⟶ (G.levels.obj n).X, x = 1 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      intro x
      have := G.killed 0
      have h2 := mul_eq _ x (p ^ 0)
      rw [this, MonObj.comp_one] at h2
      simpa using h2.symm
    · have step : ∀ x : Over.mk t ⟶ (G.levels.obj n).X, x ^ p = 1 → x = 1 := by
        intro x hx
        have hk := G.kernel (show 1 ≤ n from hn)
        have e1 : x.left ≫ (multiplication (G.levels.obj n) (p ^ 1)).left
            = t ≫ (unitOver (G.levels.obj n)).left := by
          rw [← Over.comp_left, mul_eq, pow_one, hx, one_left]
        let y := hk.lift x.left t e1
        have hy1 : y ≫ _ = x.left := hk.lift_fst _ _ e1
        have hy2 : y ≫ (G.levels.obj 1).X.hom = t := hk.lift_snd _ _ e1
        have hy : y = t ≫ (unitOver (G.levels.obj 1)).left := by
          apply ((univ_iff _).mp h K)
          change y ≫ _ = (t ≫ _) ≫ _
          rw [hy2, Category.assoc, unit_w, Category.comp_id]
        have h1 : (1 : Over.mk t ⟶ (G.levels.obj 1).X) ≫
            (G.levels.map (homOfLE (show 1 ≤ n from hn))).hom.hom.hom = 1 := MonObj.one_comp _
        apply Over.OverMorphism.ext
        rw [← hy1, hy, ← one_left (G.levels.obj 1) t]
        exact congrArg (fun c => c.left) h1
      intro x
      have ind : ∀ k : ℕ, ∀ x : Over.mk t ⟶ (G.levels.obj n).X, x ^ (p ^ k) = 1 → x = 1 := by
        intro k
        induction k with
        | zero => intro x hx; simpa using hx
        | succ k ih =>
          intro x hx
          rw [pow_succ', pow_mul] at hx
          exact step x (ih _ hx)
      apply ind n
      rw [← mul_eq, G.killed n, MonObj.comp_one]
  have : A = B := (key A).trans (key B).symm
  exact congrArg (fun c : Over.mk t ⟶ (G.levels.obj n).X => c.left) this

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_439079.main := by
  intro p _ S G
  constructor
  · intro h
    have := G.finite 1
    have hc := (h 1).geometrically_connectedSpace
    have hf : ∀ s : S, ConnectedSpace ((G.levels.obj 1).X.hom.fiber s) := fun s =>
      hc _ _ _ (IsPullback.of_hasPullback _ (S.fromSpecResidueField s))
    exact univ_of_inj _ (OMA.S_mo_439079.unitOver (G.levels.obj 1)).left (unit_w _)
      (inj_of_conn _ hf)
  · intro h n
    have hu := all_levels G h n
    constructor
    intro K _ g Z a b hpb
    have hb : UniversallyInjective b := MorphismProperty.of_isPullback hpb hu
    have hne : Nonempty Z := ⟨hpb.lift (g ≫ (OMA.S_mo_439079.unitOver (G.levels.obj n)).left)
      (𝟙 _) (by rw [Category.assoc, unit_w]; simp) default⟩
    have hs : Subsingleton Z := ⟨fun z w => b.injective (Subsingleton.elim _ _)⟩
    exact { toPreconnectedSpace := inferInstance, toNonempty := hne }
