import OMAStatements.S_mo_45362
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.PUnit
import Mathlib.LinearAlgebra.Isomorphisms

namespace OMA.Mo45362Aux

open OMA.S_mo_45362

private theorem asExact {R A B C : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} :
    IsExact f g ↔ Function.Exact f g := by
  rw [LinearMap.exact_iff]
  exact eq_comm

private theorem locExact {R A B C : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (S : Submonoid R)
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) :
    Function.Exact (locMap S f) (locMap S g) := by
  intro x
  induction x using LocalizedModule.induction_on with
  | h b s =>
    constructor
    · intro hz
      change LocalizedModule.mk (g b) s = 0 at hz
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq] at hz
      obtain ⟨u, hu⟩ := hz
      have hv : g ((u * s) • b) = 0 := by
        simpa only [mul_smul, Submonoid.smul_def, map_smul, smul_zero] using hu
      obtain ⟨a, ha⟩ := (h _).mp hv
      refine ⟨LocalizedModule.mk a ((u * s) * s), ?_⟩
      change LocalizedModule.mk (f a) ((u * s) * s) = _
      rw [ha, LocalizedModule.mk_cancel_common_left]
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using LocalizedModule.induction_on with
      | h a t =>
        change LocalizedModule.mk (g (f a)) t = 0
        rw [(h (f a)).mpr ⟨a, rfl⟩, LocalizedModule.zero_mk]

private theorem locInj {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (S : Submonoid R) {f : A →ₗ[R] B} (hf : Function.Injective f) :
    Function.Injective (locMap S f) := by
  intro x y he
  induction x using LocalizedModule.induction_on with
  | h a s =>
    induction y using LocalizedModule.induction_on with
    | h b t =>
      change LocalizedModule.mk (f a) s = LocalizedModule.mk (f b) t at he
      rw [LocalizedModule.mk_eq] at he ⊢
      obtain ⟨u, hu⟩ := he
      refine ⟨u, hf ?_⟩
      simpa only [Submonoid.smul_def, map_smul] using hu

private theorem locSurj {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (S : Submonoid R) {f : A →ₗ[R] B} (hf : Function.Surjective f) :
    Function.Surjective (locMap S f) := by
  intro x
  induction x using LocalizedModule.induction_on with
  | h b s =>
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨LocalizedModule.mk a s, rfl⟩

private noncomputable def locKer {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (S : Submonoid R) (g : A →ₗ[R] B) :
    LocalizedModule S (LinearMap.ker g) ≃ₗ[R] LinearMap.ker (locMap S g) := by
  let K := LinearMap.ker g
  have he : Function.Exact K.subtype g := by
    intro x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  have hl := locExact S he
  let l := (locMap S K.subtype).codRestrict (LinearMap.ker (locMap S g))
    (fun x => (hl _).mpr ⟨x, rfl⟩)
  refine LinearEquiv.ofBijective l ⟨?_, ?_⟩
  · intro x y heq
    exact locInj S Subtype.val_injective (congrArg Subtype.val heq)
  · intro y
    obtain ⟨x, hx⟩ := (hl y.val).mp y.property
    exact ⟨x, Subtype.ext hx⟩

private noncomputable def locQuot {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (S : Submonoid R) (f : A →ₗ[R] B) :
    LocalizedModule S (B ⧸ LinearMap.range f) ≃ₗ[R]
      (LocalizedModule S B ⧸ LinearMap.range (locMap S f)) := by
  let q := (LinearMap.range f).mkQ
  have he : IsExact f q := (Submodule.ker_mkQ _).symm
  have hl := asExact.mpr (locExact S (asExact.mp he))
  change LinearMap.range (locMap S f) = LinearMap.ker (locMap S q) at hl
  exact (((LinearMap.range (locMap S f)).quotEquivOfEq _ hl).trans
    ((locMap S q).quotKerEquivOfSurjective (locSurj S (LinearMap.range f).mkQ_surjective))).symm

private theorem cohomSucc {R A B C : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (S : Submonoid R)
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : ∀ x, g (f x) = 0) :
    Nonempty (LocalizedModule S
        (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[R]
      (LinearMap.ker (locMap S g) ⧸
        (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype)) := by
  let f' := f.codRestrict (LinearMap.ker g) h
  have hr : LinearMap.range f' = (LinearMap.range f).comap (LinearMap.ker g).subtype := by
    ext x
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  rw [← hr]
  let e := locKer S g
  have hc (x : LocalizedModule S A) :
      (e (locMap S f' x)).val = locMap S f x := by
    induction x using LocalizedModule.induction_on with
    | h a s => rfl
  have hm : (LinearMap.range (locMap S f')).map e.toLinearMap =
      (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype := by
    ext x
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, he⟩
      exact ⟨a, (hc a).symm.trans (congrArg Subtype.val he)⟩
    · rintro ⟨a, ha⟩
      exact ⟨locMap S f' a, ⟨a, rfl⟩, Subtype.ext ((hc a).trans ha)⟩
  exact ⟨(locQuot S f').trans (Submodule.Quotient.equiv _ _ e hm)⟩

private theorem zeroExact {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {f : A →ₗ[R] B} (hf : Function.Injective f) :
    Function.Exact (0 : PUnit.{1} →ₗ[R] A) f := by
  intro x
  constructor
  · intro hx
    have he := hf (hx.trans f.map_zero.symm)
    exact ⟨PUnit.unit, he.symm⟩
  · rintro ⟨a, rfl⟩
    exact f.map_zero

private theorem mvUnion {R X : Type} [CommRing R]
    {F G : MVCohomology R X} (φ : MVMorphism F G) (U V : Set X)
    (hu : ∀ i, Function.Bijective (φ.map U i))
    (hv : ∀ i, Function.Bijective (φ.map V i))
    (hi : ∀ i, Function.Bijective (φ.map (U ∩ V) i)) :
    ∀ i, Function.Bijective (φ.map (U ∪ V) i) := by
  let _ : ∀ W j, AddCommGroup (F.H W j) := F.addCommGroup
  let _ : ∀ W j, Module R (F.H W j) := F.module
  let _ : ∀ W j, AddCommGroup (G.H W j) := G.addCommGroup
  let _ : ∀ W j, Module R (G.H W j) := G.module
  let p (j : ℕ) := (φ.map U j).prodMap (φ.map V j)
  have hp (j : ℕ) : Function.Bijective (p j) := (hu j).prodMap (hv j)
  have hr (j : ℕ) : (G.res U V j).comp (φ.map (U ∪ V) j) =
      (p j).comp (F.res U V j) := LinearMap.ext (φ.comm_res U V j)
  have hd (j : ℕ) : (G.diff U V j).comp (p j) =
      (φ.map (U ∩ V) j).comp (F.diff U V j) := LinearMap.ext (φ.comm_diff U V j)
  intro j
  cases j with
  | zero =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (0 : PUnit.{1} →ₗ[R] PUnit.{1}) (0 : PUnit.{1} →ₗ[R] F.H (U ∪ V) 0)
      (F.res U V 0) (F.diff U V 0)
      (0 : PUnit.{1} →ₗ[R] PUnit.{1}) (0 : PUnit.{1} →ₗ[R] G.H (U ∪ V) 0)
      (G.res U V 0) (G.diff U V 0)
      (0 : PUnit.{1} →ₗ[R] PUnit.{1}) (0 : PUnit.{1} →ₗ[R] PUnit.{1})
      (φ.map (U ∪ V) 0) (p 0) (φ.map (U ∩ V) 0)
      (by simp) (by simp) (hr 0) (hd 0)
      (zeroExact fun _ _ _ => Subsingleton.elim _ _) (zeroExact (F.res0_inj U V))
      (asExact.mp (F.exact_res_diff U V 0))
      (zeroExact fun _ _ _ => Subsingleton.elim _ _) (zeroExact (G.res0_inj U V))
      (asExact.mp (G.exact_res_diff U V 0))
      (fun x => ⟨PUnit.unit, Subsingleton.elim _ x⟩)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨PUnit.unit, Subsingleton.elim _ x⟩⟩
      (hp 0) (hi 0).1
  | succ j =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (F.diff U V j) (F.conn U V j) (F.res U V (j + 1)) (F.diff U V (j + 1))
      (G.diff U V j) (G.conn U V j) (G.res U V (j + 1)) (G.diff U V (j + 1))
      (p j) (φ.map (U ∩ V) j) (φ.map (U ∪ V) (j + 1)) (p (j + 1))
      (φ.map (U ∩ V) (j + 1))
      (hd j) (LinearMap.ext (φ.comm_conn U V j)) (hr (j + 1)) (hd (j + 1))
      (asExact.mp (F.exact_diff_conn U V j)) (asExact.mp (F.exact_conn_res U V j))
      (asExact.mp (F.exact_res_diff U V (j + 1)))
      (asExact.mp (G.exact_diff_conn U V j)) (asExact.mp (G.exact_conn_res U V j))
      (asExact.mp (G.exact_res_diff U V (j + 1)))
      (hp j).2 (hi j) (hp (j + 1)) (hi (j + 1)).1

private theorem interList {X : Type} (U : Set X) (L : List (Set X)) :
    unionList (L.map (fun A => U ∩ A)) = U ∩ unionList L := by
  induction L with
  | nil => simp [unionList]
  | cons B L ih =>
    change (U ∩ B) ∪ unionList (L.map (fun A => U ∩ A)) = U ∩ (B ∪ unionList L)
    rw [ih, Set.inter_union_distrib_left]

private theorem appendList {X : Type} (L M : List (Set X)) :
    unionList (L ++ M) = unionList L ∪ unionList M := by
  induction L with
  | nil => simp [unionList]
  | cons B L ih =>
    change B ∪ unionList (L ++ M) = (B ∪ unionList L) ∪ unionList M
    rw [ih, Set.union_assoc]

private theorem mvCover {R X : Type} [CommRing R]
    {F G : MVCohomology R X} (φ : MVMorphism F G) (aff : Set X → Prop)
    (he : aff ∅)
    (hs : ∀ U A B, aff U → aff A → aff B → A ⊆ U → B ⊆ U → aff (A ∩ B))
    (hq : ∀ U V, aff U → aff V →
      ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, aff A)
    (ha : ∀ U, aff U → ∀ i, Function.Bijective (φ.map U i)) :
    ∀ L : List (Set X), (∀ A ∈ L, aff A) →
      ∀ i, Function.Bijective (φ.map (unionList L) i) := by
  let Good (W : Set X) := ∀ i, Function.Bijective (φ.map W i)
  change ∀ L : List (Set X), (∀ A ∈ L, aff A) → Good (unionList L)
  have member_subset (L : List (Set X)) : ∀ A ∈ L, A ⊆ unionList L := by
    induction L with
    | nil => simp
    | cons B L ih =>
      intro A h
      rcases List.mem_cons.mp h with rfl | h
      · exact Set.subset_union_left
      · exact (ih A h).trans Set.subset_union_right
  have within (U : Set X) (hu : aff U) (n : ℕ) (L : List (Set X)) :
      L.length ≤ n → (∀ A ∈ L, aff A ∧ A ⊆ U) → Good (unionList L) := by
    induction n generalizing L with
    | zero =>
      cases L with
      | nil => exact fun _ _ => ha ∅ he
      | cons B L => simp
    | succ n ih =>
      cases L with
      | nil => exact fun _ _ => ha ∅ he
      | cons B L =>
        intro hlen h
        have hL : L.length ≤ n := Nat.le_of_succ_le_succ hlen
        obtain ⟨hb, hbU⟩ := h B List.mem_cons_self
        have ht A (hA : A ∈ L) := h A (List.mem_cons_of_mem _ hA)
        have hi : Good (unionList (L.map (fun A => B ∩ A))) := by
          apply ih _ (by simpa using hL)
          intro A hA
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hA
          exact ⟨hs U B D hu hb (ht D hD).1 hbU (ht D hD).2,
            Set.inter_subset_left.trans hbU⟩
        rw [interList] at hi
        exact mvUnion φ B (unionList L) (ha B hb) (ih L hL ht) hi
  have coverInter (U : Set X) (hu : aff U) (L : List (Set X)) :
      (∀ A ∈ L, aff A) →
      ∃ W : List (Set X), unionList W = U ∩ unionList L ∧ ∀ A ∈ W, aff A := by
    induction L with
    | nil => exact fun _ => ⟨[], by simp [unionList], by simp⟩
    | cons B L ih =>
      intro h
      obtain ⟨W, hw, hwa⟩ := hq U B hu (h B List.mem_cons_self)
      obtain ⟨T, ht, hta⟩ := ih (fun A hA => h A (List.mem_cons_of_mem _ hA))
      refine ⟨W ++ T, ?_, ?_⟩
      · change unionList (W ++ T) = U ∩ (B ∪ unionList L)
        rw [appendList, hw, ht, Set.inter_union_distrib_left]
      · intro A hA
        exact (List.mem_append.mp hA).elim (hwa A) (hta A)
  intro L
  induction L with
  | nil => exact fun _ => ha ∅ he
  | cons B L ih =>
    intro h
    have hb := h B List.mem_cons_self
    have ht A (hA : A ∈ L) := h A (List.mem_cons_of_mem _ hA)
    obtain ⟨W, hw, hwa⟩ := coverInter B hb L ht
    have hi := within B hb W.length W le_rfl (fun A hA =>
      ⟨hwa A hA, (member_subset W A hA).trans (hw ▸ Set.inter_subset_left)⟩)
    rw [hw] at hi
    exact mvUnion φ B (unionList L) (ha B hb) (ih ht) hi

end OMA.Mo45362Aux

open OMA.S_mo_45362 OMA.Mo45362Aux

theorem OMA.solution : type_of% @OMA.S_mo_45362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ S A B C _ _ _ _ _ _ f g h
    exact asExact.mpr (locExact S (asExact.mp h))
  · intro R _ S C
    let _ : ∀ i, AddCommGroup (C.obj i) := C.addCommGroup
    let _ : ∀ i, Module R (C.obj i) := C.module
    exact ⟨⟨locKer S (C.d 0)⟩, fun i => cohomSucc S (C.d i) (C.d (i + 1)) (C.d_sq i)⟩
  · intro R _ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
      hf₁ hf₂ hf₃ hg₁ hg₂ hg₃ hc₁ hc₂ hc₃ hc₄ h₁ h₂ h₄ h₅
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
      (LinearMap.ext hc₁) (LinearMap.ext hc₂) (LinearMap.ext hc₃) (LinearMap.ext hc₄)
      (asExact.mp hf₁) (asExact.mp hf₂) (asExact.mp hf₃)
      (asExact.mp hg₁) (asExact.mp hg₂) (asExact.mp hg₃) h₁ h₂ h₄ h₅
  · intro R _ X F G φ aff he hs hq ha
    exact mvCover φ aff he hs hq ha
