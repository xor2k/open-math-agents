import OMAStatements.S_mo_396373
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_396373

namespace OMA_Helpers

section geom
variable {k : Type} [Field k]

noncomputable def B (S X : Sm k) : Sm k where
  X := pullback X.s S.s
  s := pullback.fst X.s S.s ≫ X.s
  smooth := by have := X.smooth; have := S.smooth; infer_instance
  sep := by have := X.sep; have := S.sep; infer_instance
  qc := by have := X.qc; have := S.qc; infer_instance

noncomputable def pr (S X : Sm k) : B S X ⟶ X := ⟨pullback.fst X.s S.s, rfl⟩
noncomputable def sn (S X : Sm k) : B S X ⟶ S := ⟨pullback.snd X.s S.s, pullback.condition.symm⟩
noncomputable def lft {S X Y : Sm k} (f : Y ⟶ X) (g : Y ⟶ S) : Y ⟶ B S X :=
  ⟨pullback.lift f.1 g.1 (f.2.trans g.2.symm),
    (pullback.lift_fst_assoc f.1 g.1 (f.2.trans g.2.symm) X.s).trans f.2⟩

@[simp] lemma lft_pr {S X Y : Sm k} (f : Y ⟶ X) (g : Y ⟶ S) : lft f g ≫ pr S X = f :=
  Subtype.ext (pullback.lift_fst _ _ _)
@[simp] lemma lft_sn {S X Y : Sm k} (f : Y ⟶ X) (g : Y ⟶ S) : lft f g ≫ sn S X = g :=
  Subtype.ext (pullback.lift_snd _ _ _)
@[simp] lemma lft_pr' {S X Y Z : Sm k} (f : Y ⟶ X) (g : Y ⟶ S) (h : X ⟶ Z) :
    lft f g ≫ pr S X ≫ h = f ≫ h := by rw [← Category.assoc, lft_pr]
@[simp] lemma lft_sn' {S X Y Z : Sm k} (f : Y ⟶ X) (g : Y ⟶ S) (h : S ⟶ Z) :
    lft f g ≫ sn S X ≫ h = g ≫ h := by rw [← Category.assoc, lft_sn]

lemma B_ext {S X Y : Sm k} {f g : Y ⟶ B S X} (h1 : f ≫ pr S X = g ≫ pr S X)
    (h2 : f ≫ sn S X = g ≫ sn S X) : f = g :=
  Subtype.ext (pullback.hom_ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))

lemma sq (S X : Sm k) : IsPullback (pr S X).1 (sn S X).1 X.s S.s := IsPullback.of_hasPullback _ _

noncomputable def bm (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) : B S X ⟶ B S Y := lft (pr S X ≫ f) (sn S X)
/-- twist -/
noncomputable def tw {S : Sm k} (t : S ⟶ S) (X : Sm k) : B S X ⟶ B S X := lft (pr S X) (sn S X ≫ t)

lemma bm_id (S X : Sm k) : bm S (𝟙 X) = 𝟙 _ := by
  apply B_ext <;> simp [bm]

lemma bm_comp (S : Sm k) {X Y Z : Sm k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    bm S (f ≫ g) = bm S f ≫ bm S g := by
  apply B_ext <;> simp [bm]

lemma bm_sq (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) :
    IsPullback (bm S f).1 (pr S X).1 (pr S Y).1 f.1 := by
  have e1 : (bm S f).1 ≫ (pr S Y).1 = (pr S X).1 ≫ f.1 := congrArg Subtype.val (lft_pr (pr S X ≫ f) (sn S X))
  have e2 : (bm S f).1 ≫ (sn S Y).1 = (sn S X).1 := congrArg Subtype.val (lft_sn (pr S X ≫ f) (sn S X))
  refine IsPullback.of_right (h₁₂ := (sn S Y).1) (h₂₂ := Y.s) (v₁₃ := S.s) ?_ e1 (sq S Y).flip
  rw [e2, f.2]
  exact (sq S X).flip

lemma bm_cart (S : Sm k) {A B' C D : Sm k} {f : A ⟶ B'} {q : A ⟶ C} {p : B' ⟶ D} {g : C ⟶ D}
    (h : Cart f q p g) : Cart (bm S f) (bm S q) (bm S p) (bm S g) := by
  have h0 : f ≫ p = q ≫ g := Subtype.ext h.w
  have e : bm S f ≫ bm S p = bm S q ≫ bm S g := by rw [← bm_comp, ← bm_comp, h0]
  have e' : (bm S f).1 ≫ (bm S p).1 = (bm S q).1 ≫ (bm S g).1 := congrArg Subtype.val e
  refine IsPullback.of_bot (v₂₁ := (pr S C).1) (v₂₂ := (pr S D).1) (h₃₁ := g.1) ?_ e' (bm_sq S g)
  rw [(bm_sq S q).w, (bm_sq S p).w]
  exact (bm_sq S f).paste_vert h

lemma bm_line (S : Sm k) {X Y : Sm k} {p : Y ⟶ X} (h : IsAffineLine p) : IsAffineLine (bm S p) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨(pr S Y).1 ≫ t, (bm_sq S p).paste_vert ht⟩

lemma range_sq {P X Y Z : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) : Set.range a = f ⁻¹' Set.range g := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨b p, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h.w]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    refine ⟨h.isoPullback.inv w, ?_⟩
    rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, hw]

lemma bm_range (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) :
    Set.range (bm S f).1 = (pr S Y).1 ⁻¹' Set.range f.1 := range_sq (bm_sq S f)
lemma bm_open (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) (h : IsOpenImmersion f.1) : IsOpenImmersion (bm S f).1 :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (bm_sq S f).flip h
lemma bm_closed (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) (h : IsClosedImmersion f.1) : IsClosedImmersion (bm S f).1 :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (bm_sq S f).flip h
lemma bm_finite (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) (h : IsFinite f.1) : IsFinite (bm S f).1 :=
  MorphismProperty.of_isPullback (P := @IsFinite) (bm_sq S f).flip h
lemma bm_flat (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) (h : Flat f.1) : Flat (bm S f).1 :=
  MorphismProperty.of_isPullback (P := @Flat) (bm_sq S f).flip h
lemma bm_etale (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) (h : Etale f.1) : Etale (bm S f).1 :=
  MorphismProperty.of_isPullback (P := @Etale) (bm_sq S f).flip h

lemma bm_pair (S : Sm k) (hS : Etale S.s) {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) :
    IsPair c (bm S z) (bm S u) where
  closed := bm_closed S z h.closed
  opn := bm_open S u h.opn
  compl := by rw [bm_range, bm_range, h.compl, Set.preimage_compl]
  dims := by
    obtain ⟨d, h1, h2⟩ := h.dims
    have key : ∀ (n : ℕ) (Y : Sm k), SmoothOfRelativeDimension n Y.s →
        SmoothOfRelativeDimension n (B S Y).s := by
      intro n Y hY
      have : Etale (pr S Y).1 := MorphismProperty.of_isPullback (P := @Etale) (sq S Y).flip hS
      have := smoothOfRelativeDimension_comp 0 n (pr S Y).1 Y.s
      rwa [zero_add, (pr S Y).2] at this
    exact ⟨d, key _ _ h1, key _ _ h2⟩

lemma bm_finrank (S : Sm k) {X Y : Sm k} (f : X ⟶ Y) (h1 : IsFinite f.1) (h2 : Flat f.1) (d : ℕ)
    (h : ∀ x, f.1.finrank x = d) (x) : (bm S f).1.finrank x = d :=
  (Scheme.Hom.finrank_of_isPullback _ _ _ _ (bm_sq S f).flip x).trans (h _)

lemma tw_tw {S : Sm k} (t : S ⟶ S) (ht : t ≫ t = 𝟙 S) (X : Sm k) : tw t X ≫ tw t X = 𝟙 _ := by
  apply B_ext <;> simp [tw, ht]

lemma tw_nat {S : Sm k} (t : S ⟶ S) {X Y : Sm k} (f : X ⟶ Y) : bm S f ≫ tw t Y = tw t X ≫ bm S f := by
  apply B_ext <;> simp [tw, bm]

lemma tw_iso {S : Sm k} (t : S ⟶ S) (ht : t ≫ t = 𝟙 S) (X : Sm k) : IsIso (tw t X).1 :=
  ⟨(tw t X).1, congrArg Subtype.val (tw_tw t ht X), congrArg Subtype.val (tw_tw t ht X)⟩

lemma tw_cart {S : Sm k} (t : S ⟶ S) (ht : t ≫ t = 𝟙 S) {X Y : Sm k} (f : X ⟶ Y) :
    Cart (bm S f) (tw t X) (tw t Y) (bm S f) := by
  have := tw_iso t ht X
  have := tw_iso t ht Y
  exact IsPullback.of_vert_isIso ⟨congrArg Subtype.val (tw_nat t f)⟩

lemma pt_ext {X : Sm k} (f g : X ⟶ pt k) : f = g :=
  Subtype.ext ((Category.comp_id f.1).symm.trans ((f.2.trans g.2.symm).trans (Category.comp_id g.1)))

lemma ex_cart {X Y Z : Sm k} (f : X ⟶ Z) (g : Y ⟶ Z) (h1 : IsOpenImmersion g.1) (h2 : IsClosedImmersion g.1) :
    ∃ (E : Sm k) (a : E ⟶ X) (b : E ⟶ Y), Cart a b f g ∧ IsOpenImmersion a.1 ∧ IsClosedImmersion a.1 := by
  have := X.smooth
  have := X.sep
  have := X.qc
  have o : IsOpenImmersion (pullback.fst f.1 g.1) := inferInstance
  have c : IsClosedImmersion (pullback.fst f.1 g.1) := inferInstance
  have hb : pullback.snd f.1 g.1 ≫ Y.s = pullback.fst f.1 g.1 ≫ X.s :=
    (congrArg (pullback.snd f.1 g.1 ≫ ·) g.2).symm.trans
      ((pullback.condition_assoc Z.s).symm.trans (congrArg (pullback.fst f.1 g.1 ≫ ·) f.2))
  exact ⟨⟨pullback f.1 g.1, pullback.fst f.1 g.1 ≫ X.s, inferInstance, inferInstance, inferInstance⟩,
    ⟨pullback.fst f.1 g.1, rfl⟩, ⟨pullback.snd f.1 g.1, hb⟩, IsPullback.of_hasPullback _ _, o, c⟩

lemma diag (S : Sm k) (hS : Etale S.s) :
    IsOpenImmersion (lft (𝟙 S) (𝟙 S)).1 ∧ IsClosedImmersion (lft (𝟙 S) (𝟙 S)).1 := by
  have := S.sep
  have o : IsOpenImmersion (pullback.diagonal S.s) := inferInstance
  have c : IsClosedImmersion (pullback.diagonal S.s) := inferInstance
  exact ⟨o, c⟩

end geom

instance ig {k : Type} [Field k] (T : Theory k) (i j X) : AddCommGroup (T.H i j X) := T.grp i j X
instance im {k : Type} [Field k] (T : Theory k) (i j X) : Module ℚ (T.H i j X) := T.mod i j X

noncomputable def pull {k : Type} [Field k] (T : Theory k) (S : Sm k) (hS : Etale S.s) : Theory k where
  H i j X := T.H i j (B S X)
  grp i j X := T.grp i j _
  mod i j X := T.mod i j _
  res i j _ _ f := T.res i j (bm S f)
  res_id i j X x := by rw [bm_id, T.res_id]
  res_comp i j _ _ _ f g x := by rw [bm_comp, T.res_comp]
  empty i j X h := T.empty i j _ ⟨fun x => h.false ((pr S X).1 x)⟩
  additive i j _ _ _ a b ha hb h := T.additive i j _ _ (bm_open S a ha) (bm_open S b hb) (by
    rw [bm_range, bm_range, ← h.compl_eq, Set.preimage_compl]
    exact isCompl_compl)
  homotopy i j _ _ p hp := T.homotopy i j _ (bm_line S hp)
  gys i j _ _ _ _ _ _ h := T.gys i j (bm_pair S hS h)
  bd i j _ _ _ _ _ _ h := T.bd i j (bm_pair S hS h)
  exact_X i j _ _ _ _ _ _ h x := T.exact_X i j (bm_pair S hS h) x
  exact_U i j _ _ _ _ _ _ h x := T.exact_U i j (bm_pair S hS h) x
  exact_Z i j _ _ _ _ _ _ h x := T.exact_Z i j (bm_pair S hS h) x
  gys_nat i j _ _ _ _ _ _ _ _ _ _ _ h h' f fZ hf hc a :=
    T.gys_nat i j (bm_pair S hS h) (bm_pair S hS h') _ _ (bm_etale S f hf) (bm_cart S hc) a
  bd_nat i j _ _ _ _ _ _ _ _ _ _ _ h h' f fZ fU hf hc hc' a :=
    T.bd_nat i j (bm_pair S hS h) (bm_pair S hS h') _ _ _ (bm_etale S f hf) (bm_cart S hc) (bm_cart S hc') a
  tr i j _ _ f h1 h2 := T.tr i j (bm S f) (bm_finite S f h1) (bm_flat S f h2)
  tr_id i j X h h' x := by
    have : ∀ (g : B S X ⟶ B S X) (hg : g = 𝟙 _) (h : IsFinite g.1) (h' : Flat g.1), T.tr i j g h h' x = x := by
      rintro g rfl h h'; exact T.tr_id i j _ h h' x
    exact this _ (bm_id S X) _ _
  tr_comp i j X Y Z f g h1 h2 h3 h4 h5 h6 x := by
    have : ∀ (e : B S Z ⟶ B S X) (he : e = bm S f ≫ bm S g) (h : IsFinite e.1) (h' : Flat e.1),
        T.tr i j e h h' x = T.tr i j _ (bm_finite S g h3) (bm_flat S g h4) (T.tr i j _ (bm_finite S f h1) (bm_flat S f h2) x) := by
      rintro g rfl h h'; exact T.tr_comp i j _ _ _ _ _ _ h h' x
    exact this _ (bm_comp S f g) _ _
  tr_base i j _ _ _ _ _ _ _ _ hc h1 h2 h3 h4 x := T.tr_base i j _ _ _ _ (bm_cart S hc) _ _ _ _ x
  tr_degree i j _ _ f h1 h2 d hd x := T.tr_degree i j _ _ _ d (bm_finrank S f h1 h2 d hd) x

structure Inv {k : Type} [Field k] (T : Theory k) where
  σ : ∀ i j X, T.H i j X →ₗ[ℚ] T.H i j X
  inv : ∀ i j X x, σ i j X (σ i j X x) = x
  res : ∀ i j {X Y : Sm k} (f : X ⟶ Y) x, σ _ _ _ (T.res i j f x) = T.res i j f (σ _ _ _ x)
  gys : ∀ i j {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) x,
    σ _ _ _ (T.gys i j h x) = T.gys i j h (σ _ _ _ x)
  bd : ∀ i j {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) x,
    σ _ _ _ (T.bd i j h x) = T.bd i j h (σ _ _ _ x)
  tr : ∀ i j {X Y : Sm k} (f : Y ⟶ X) (h1 : IsFinite f.1) (h2 : Flat f.1) x,
    σ _ _ _ (T.tr i j f h1 h2 x) = T.tr i j f h1 h2 (σ _ _ _ x)

lemma lift_anti {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (s : V →ₗ[ℚ] V) (r : W →ₗ[ℚ] W) (hs : ∀ x, s (s x) = x)
    (hf : ∀ x, r (f x) = f (s x)) (y : W) (hy : r y = -y) (x : V) (hx : f x = y) :
    ∃ a, s a = -a ∧ f a = y := by
  refine ⟨(1 / 2 : ℚ) • (x - s x), ?_, ?_⟩
  · rw [map_smul, map_sub, hs, ← smul_neg, neg_sub]
  · rw [map_smul, map_sub, ← hf, hx, hy]
    module

section
variable {k : Type} [Field k] {T : Theory k} (I : Inv T)

def N (i j : ℤ) (X : Sm k) : Submodule ℚ (T.H i j X) where
  carrier := {x | I.σ i j X x = -x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_setOf_eq] at *
    rw [map_smul, hx, smul_neg]

noncomputable def anti : Theory k where
  H i j X := N I i j X
  grp i j X := inferInstance
  mod i j X := inferInstance
  res i j _ _ f := (T.res i j f).restrict (p := N I _ _ _) (q := N I _ _ _)
    (fun x hx => (I.res i j f x).trans ((congrArg _ hx).trans (map_neg _ _)))
  res_id i j X x := Subtype.ext (T.res_id i j X x.1)
  res_comp i j _ _ _ f g x := Subtype.ext (T.res_comp i j f g x.1)
  empty i j X h := by
    have := T.empty i j X h
    exact ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  additive i j A B X a b ha hb h := by
    obtain ⟨h1, h2⟩ := T.additive i j a b ha hb h
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply h1
      have e1 := congrArg (fun z => z.1.1) hxy
      have e2 := congrArg (fun z => z.2.1) hxy
      exact Prod.ext e1 e2
    · rintro ⟨x, y⟩
      obtain ⟨w, hw⟩ := h2 (x.1, y.1)
      have e1 : T.res i j a w = x.1 := congrArg Prod.fst hw
      have e2 : T.res i j b w = y.1 := congrArg Prod.snd hw
      refine ⟨⟨w, ?_⟩, Prod.ext (Subtype.ext e1) (Subtype.ext e2)⟩
      apply h1
      refine Prod.ext ?_ ?_
      · change T.res i j a (I.σ _ _ _ w) = T.res i j a (-w)
        rw [← I.res, map_neg, e1]; exact x.2
      · change T.res i j b (I.σ _ _ _ w) = T.res i j b (-w)
        rw [← I.res, map_neg, e2]; exact y.2
  homotopy i j X Y p hp := by
    obtain ⟨h1, h2⟩ := T.homotopy i j p hp
    constructor
    · intro x y hxy
      exact Subtype.ext (h1 (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x, hx⟩ := h2 y.1
      obtain ⟨a, ha, h⟩ := lift_anti _ _ _ (I.inv i j X) (I.res i j p) y.1 y.2 x hx
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  gys i j _ _ _ _ _ _ h := (T.gys i j h).restrict (p := N I _ _ _) (q := N I _ _ _)
    (fun x hx => (I.gys i j h x).trans ((congrArg _ hx).trans (map_neg _ _)))
  bd i j _ _ _ _ _ _ h := (T.bd i j h).restrict (p := N I _ _ _) (q := N I _ _ _)
    (fun x hx => (I.bd i j h x).trans ((congrArg _ hx).trans (map_neg _ _)))
  exact_X i j _ _ _ _ _ _ h x := by
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (T.exact_X i j h x.1).1 (congrArg Subtype.val hx)
      obtain ⟨a, ha, h⟩ := lift_anti _ _ _ (I.inv _ _ _) (I.gys i j h) x.1 x.2 a ha
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
    · rintro ⟨a, ha⟩
      exact Subtype.ext ((T.exact_X i j h x.1).2 ⟨a.1, congrArg Subtype.val ha⟩)
  exact_U i j _ _ _ _ _ _ h x := by
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (T.exact_U i j h x.1).1 (congrArg Subtype.val hx)
      obtain ⟨a, ha, h⟩ := lift_anti _ _ _ (I.inv _ _ _) (I.res _ _ _) x.1 x.2 a ha
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
    · rintro ⟨a, ha⟩
      exact Subtype.ext ((T.exact_U i j h x.1).2 ⟨a.1, congrArg Subtype.val ha⟩)
  exact_Z i j _ _ _ _ _ _ h x := by
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (T.exact_Z i j h x.1).1 (congrArg Subtype.val hx)
      obtain ⟨a, ha, h⟩ := lift_anti _ _ _ (I.inv _ _ _) (I.bd i j h) x.1 x.2 a ha
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
    · rintro ⟨a, ha⟩
      exact Subtype.ext ((T.exact_Z i j h x.1).2 ⟨a.1, congrArg Subtype.val ha⟩)
  gys_nat i j _ _ _ _ _ _ _ _ _ _ _ h h' f fZ hf hc a := Subtype.ext (T.gys_nat i j h h' f fZ hf hc a.1)
  bd_nat i j _ _ _ _ _ _ _ _ _ _ _ h h' f fZ fU hf hc hc' a :=
    Subtype.ext (T.bd_nat i j h h' f fZ fU hf hc hc' a.1)
  tr i j _ _ f h1 h2 := (T.tr i j f h1 h2).restrict (p := N I _ _ _) (q := N I _ _ _)
    (fun x hx => (I.tr i j f h1 h2 x).trans ((congrArg _ hx).trans (map_neg _ _)))
  tr_id i j X h h' x := Subtype.ext (T.tr_id i j X h h' x.1)
  tr_comp i j _ _ _ f g h1 h2 h3 h4 h5 h6 x := Subtype.ext (T.tr_comp i j f g h1 h2 h3 h4 h5 h6 x.1)
  tr_base i j _ _ _ _ f' q p f hc h1 h2 h3 h4 x := Subtype.ext (T.tr_base i j f' q p f hc h1 h2 h3 h4 x.1)
  tr_degree i j _ _ f h1 h2 d hd x := Subtype.ext (T.tr_degree i j f h1 h2 d hd x.1)

end

section
variable {k : Type} [Field k]

noncomputable def twInv (T : Theory k) (S : Sm k) (hS : Etale S.s) (t : S ⟶ S) (ht : t ≫ t = 𝟙 S) :
    Inv (pull T S hS) where
  σ i j X := T.res i j (tw t X)
  inv i j X x := (T.res_comp i j (tw t X) (tw t X) x).symm.trans (by rw [tw_tw t ht]; exact T.res_id _ _ _ x)
  res i j X Y f x := ((T.res_comp i j (tw t X) (bm S f) x).symm.trans (by rw [← tw_nat])).trans
    (T.res_comp i j (bm S f) (tw t Y) x)
  gys i j _ Z X U z u h x := by
    have := tw_iso t ht X
    exact T.gys_nat i j (bm_pair S hS h) (bm_pair S hS h) (tw t X) (tw t Z) inferInstance (tw_cart t ht z) x
  bd i j _ Z X U z u h x := by
    have := tw_iso t ht X
    exact T.bd_nat i j (bm_pair S hS h) (bm_pair S hS h) (tw t X) (tw t Z) (tw t U) inferInstance
      (tw_cart t ht z) (tw_cart t ht u) x
  tr i j X Y f h1 h2 x := T.tr_base i j (bm S f) (tw t Y) (tw t X) (bm S f) (tw_cart t ht f) _ _ _ _ x

lemma pt_fix (T : Theory k) (S : Sm k) (t : S ⟶ S) (i j) (h : ∀ x, T.res i j t x = x)
    (x : T.H i j (B S (pt k))) : T.res i j (tw t (pt k)) x = x := by
  let c : S ⟶ pt k := ⟨S.s, Category.comp_id _⟩
  have h1 : sn S (pt k) ≫ lft c (𝟙 S) = 𝟙 _ := B_ext (pt_ext _ _) (by simp)
  have h2 : tw t (pt k) = sn S (pt k) ≫ t ≫ lft c (𝟙 S) := B_ext (pt_ext _ _) (by simp [tw])
  rw [h2, T.res_comp, T.res_comp, h, ← T.res_comp, h1, T.res_id]

lemma nonzero (T : Theory k) (S : Sm k) (hS : Etale S.s) (t : S ⟶ S)
    (hd : ∀ (E : Sm k) (a : E ⟶ S), a ≫ t = a → IsEmpty E.X) (i j) (x : T.H i j S) :
    ∃ (D : S ⟶ B S S) (y : T.H i j (B S S)), T.res i j D y = x ∧ T.res i j D (T.res i j (tw t S) y) = 0 := by
  obtain ⟨o, c⟩ := diag S hS
  have f1 : IsFinite (lft (𝟙 S) (𝟙 S)).1 := inferInstance
  have f2 : Flat (lft (𝟙 S) (𝟙 S)).1 := inferInstance
  have i1 : IsFinite (𝟙 S : S ⟶ S).1 := inferInstanceAs (IsFinite (𝟙 S.X))
  have i2 : Flat (𝟙 S : S ⟶ S).1 := inferInstanceAs (Flat (𝟙 S.X))
  refine ⟨lft (𝟙 S) (𝟙 S), T.tr i j _ f1 f2 x, ?_, ?_⟩
  · have hc : Cart (𝟙 S) (𝟙 S) (lft (𝟙 S) (𝟙 S)) (lft (𝟙 S) (𝟙 S)) := IsKernelPair.id_of_mono _
    rw [T.tr_base i j _ _ _ _ hc f1 f2 i1 i2, T.tr_id, T.res_id]
  · rw [← T.res_comp]
    obtain ⟨E, a, b, hc, oa, ca⟩ := ex_cart (lft (𝟙 S) (𝟙 S) ≫ tw t S) (lft (𝟙 S) (𝟙 S)) o c
    have w : a ≫ lft (𝟙 S) (𝟙 S) ≫ tw t S = b ≫ lft (𝟙 S) (𝟙 S) := Subtype.ext hc.w
    have w1 : a = b := by simpa [tw] using congrArg (· ≫ pr S S) w
    have w2 : a ≫ t = b := by simpa [tw] using congrArg (· ≫ sn S S) w
    have g1 : IsFinite a.1 := inferInstance
    have g2 : Flat a.1 := inferInstance
    have := T.empty i j E (hd _ a (w2.trans w1.symm))
    rw [T.tr_base i j _ _ _ _ hc f1 f2 g1 g2, Subsingleton.elim (T.res i j b x) 0, map_zero]

end

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_396373.main := by
  intro k L _ _ _ _ _ t ht1 ht H hfix ⟨i, j, x, hx⟩
  have hS : Etale (specL k L).s := by
    have h1 : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
    have h2 : Algebra.Etale k L := { finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance }
    exact HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 h2)
  have hτ : specAut t ≫ specAut t = 𝟙 (specL k L) := by
    apply Subtype.ext
    refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_id _))
    ext y
    exact DFunLike.congr_fun ht y
  have hd : ∀ (E : Sm k) (a : E ⟶ specL k L), a ≫ specAut t = a → IsEmpty E.X := by
    intro E a ha
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨e⟩ := hne
    apply ht1
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (E.X.fromSpecResidueField e ≫ a.1)
    have ha' : a.1 ≫ Spec.map (CommRingCat.ofHom (t : L →+* L)) = a.1 := congrArg Subtype.val ha
    have h1 : Spec.map (CommRingCat.ofHom (t : L →+* L) ≫ φ) = Spec.map φ := by
      refine (Spec.map_comp _ _).trans ?_
      rw [hφ]
      exact (Category.assoc _ _ _).trans (congrArg _ ha')
    have h2 := Spec.map_injective h1
    ext y
    have h3 : φ.hom (t y) = φ.hom y := congrArg (fun f => f.hom y) h2
    exact φ.hom.injective h3
  let I := twInv H (specL k L) hS (specAut t) hτ
  refine ⟨anti I, ?_, i, j, specL k L, ?_⟩
  · intro i j
    have key : ∀ z : N I i j (pt k), z = 0 := by
      intro z
      apply Subtype.ext
      have h1 : H.res i j (tw (specAut t) (pt k)) z.1 = -z.1 := z.2
      have h2 := pt_fix H (specL k L) (specAut t) i j (hfix i j) z.1
      have h3 : (z.1 : H.H i j (B (specL k L) (pt k))) = -z.1 := h2.symm.trans h1
      have h4 : (2 : ℚ) • (z.1 : H.H i j (B (specL k L) (pt k))) = 0 := by
        rw [two_smul]; nth_rewrite 1 [h3]; exact neg_add_cancel _
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  · obtain ⟨D, y, h1, h2⟩ := nonzero H (specL k L) hS (specAut t) hd i j x
    have h3 : H.res i j (tw (specAut t) (specL k L)) (H.res i j (tw (specAut t) (specL k L)) y) = y :=
      I.inv i j (specL k L) y
    refine ⟨⟨y - H.res i j (tw (specAut t) (specL k L)) y, ?_⟩, ?_⟩
    · change H.res i j (tw (specAut t) (specL k L)) (y - H.res i j (tw (specAut t) (specL k L)) y) = -(y - H.res i j (tw (specAut t) (specL k L)) y)
      rw [map_sub, h3, neg_sub]
    · intro h0
      apply hx
      have h4 : y - H.res i j (tw (specAut t) (specL k L)) y = 0 := congrArg Subtype.val h0
      have h5 := congrArg (H.res i j D) h4
      rw [map_sub, h1, h2, sub_zero, map_zero] at h5
      exact h5
