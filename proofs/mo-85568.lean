import OMAStatements.S_mo_85568

namespace OMA.P85568

open OMA.S_mo_85568 CategoryTheory Limits Pretriangulated

section modules
variable {R : Type} [Ring R]

lemma tf_free (hR : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r = 0 → r = 0) {M : Type} [AddCommGroup M]
    [Module R M] (hM : Module.Free R M) {n : ℤ} (hn : n ≠ 0) {x : M} (h : n • x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis R M
  apply b.repr.injective
  rw [map_zero]
  ext i
  have h1 := congrArg (fun y => b.repr y i) h
  simp only [map_zsmul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply] at h1
  exact hR n _ hn h1

lemma split_of {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hP : Module.Free R P)
    (h1 : Function.Injective f) (h2 : Function.Exact f g) (h3 : Function.Surjective g) :
    Nonempty (N ≃ₗ[R] M × P) := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id h3
  exact ⟨(h2.splitSurjectiveEquiv h1 ⟨l, hl⟩).1⟩

end modules

section cat
variable {C : Type} [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {R : Type} [Ring R] {E : C ⥤ ModuleCat.{0} R} [E.Additive] [E.IsHomological]

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [E.Additive] [E.IsHomological] [HasShift C ℤ] in
lemma free_iso {X Y : C} (e : X ≅ Y) (h : Module.Free R (E.obj X)) : Module.Free R (E.obj Y) :=
  Module.Free.of_equiv (E.mapIso e).toLinearEquiv

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [E.Additive] [E.IsHomological] [Preadditive C] in
lemma free2 {X : C} (h : EFree E X) (k l : ℤ) : Module.Free R (E.obj ((X⟦k⟧)⟦l⟧)) :=
  free_iso ((shiftFunctorAdd C k l).app X) (h (k + l))

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [E.IsHomological] [HasShift C ℤ] in
lemma map_tors (hR : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r = 0 → r = 0) {X Y : C} {f : X ⟶ Y}
    (hf : Torsion f) (hY : Module.Free R (E.obj Y)) (x : E.obj X) : E.map f x = 0 := by
  obtain ⟨n, hn, h⟩ := hf
  apply tf_free hR hY hn
  have h1 : n • E.map f = 0 := by rw [← E.map_zsmul, h, E.map_zero]
  have h2 := congrArg (fun g : E.obj X ⟶ E.obj Y => g x) h1
  simpa using h2

omit [E.Additive] in
lemma exact_at {T : Triangle C} (hT : T ∈ distTriang C) (y : E.obj T.obj₂)
    (h : E.map T.mor₂ y = 0) : ∃ x, E.map T.mor₁ x = y :=
  (ShortComplex.moduleCat_exact_iff _).1 (E.map_distinguished_exact T hT) y h

omit [E.Additive] [E.IsHomological] [Pretriangulated C] [HasZeroObject C] in
lemma tors_shift {X Y : C} {f : X ⟶ Y} (hf : Torsion f) (k : ℤ) : Torsion (f⟦k⟧') := by
  obtain ⟨n, hn, h⟩ := hf
  exact ⟨n, hn, by rw [← Functor.map_zsmul, h, Functor.map_zero]⟩

lemma step0 (hR : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r = 0 → r = 0) {T : Triangle C}
    (hT : T ∈ distTriang C) (hf : Torsion T.mor₁) (h2 : Module.Free R (E.obj T.obj₂))
    (h2' : Module.Free R (E.obj (T.obj₂⟦(1 : ℤ)⟧))) :
    (∀ x, E.map T.mor₂ x = 0 → x = 0) ∧
    (∀ y, E.map T.mor₃ y = 0 ↔ ∃ x, E.map T.mor₂ x = y) ∧
    ∀ z, ∃ y, E.map T.mor₃ y = z := by
  have r1 := rot_of_distTriang T hT
  have r2 := rot_of_distTriang _ r1
  refine ⟨fun x hx => ?_, fun y => ⟨fun hy => exact_at r1 y hy, ?_⟩, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := exact_at hT x hx
    exact map_tors hR hf h2 w
  · rintro ⟨x, rfl⟩
    have h : E.map T.mor₂ ≫ E.map T.mor₃ = 0 := by
      rw [← E.map_comp, comp_distTriang_mor_zero₂₃ T hT, E.map_zero]
    have := congrArg (fun g : E.obj T.obj₂ ⟶ _ => g x) h
    simpa using this
  · refine exact_at r2 z ?_
    refine map_tors hR ?_ h2' z
    obtain ⟨n, hn, h⟩ := tors_shift hf 1
    refine ⟨n, hn, ?_⟩
    show n • (-(T.mor₁⟦(1 : ℤ)⟧')) = 0
    rw [smul_neg, h, neg_zero]

lemma stepk (hR : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r = 0 → r = 0) {T : Triangle C}
    (hT : T ∈ distTriang C) (hf : Torsion T.mor₁) (h2 : EFree E T.obj₂) (k : ℤ) :
    Function.Injective (E.map (T.mor₂⟦k⟧')) ∧
          Function.Exact (E.map (T.mor₂⟦k⟧')) (E.map (T.mor₃⟦k⟧')) ∧
          Function.Surjective (E.map (T.mor₃⟦k⟧')) := by
  have hT' := Triangle.shift_distinguished T hT k
  have hf' : Torsion ((Triangle.shiftFunctor C k).obj T).mor₁ := by
    obtain ⟨n, hn, h⟩ := tors_shift hf k
    refine ⟨n, hn, ?_⟩
    show n • (k.negOnePow • T.mor₁⟦k⟧') = 0
    rw [smul_comm, h, smul_zero]
  obtain ⟨a, b, c⟩ := step0 hR hT' hf' (h2 k) (free2 h2 k 1)
  have e2 : ∀ x, E.map ((Triangle.shiftFunctor C k).obj T).mor₂ x =
      (k.negOnePow : ℤ) • E.map (T.mor₂⟦k⟧') x := by
    intro x
    have : E.map ((Triangle.shiftFunctor C k).obj T).mor₂ =
        (k.negOnePow : ℤ) • E.map (T.mor₂⟦k⟧') := by
      rw [← E.map_zsmul]; rfl
    rw [this]; rfl
  let u := E.mapIso ((shiftFunctorComm C (1 : ℤ) k).app T.obj₁)
  have e3 : ∀ x, E.map ((Triangle.shiftFunctor C k).obj T).mor₃ x =
      (k.negOnePow : ℤ) • u.hom (E.map (T.mor₃⟦k⟧') x) := by
    intro x
    have : E.map ((Triangle.shiftFunctor C k).obj T).mor₃ =
        (k.negOnePow : ℤ) • (E.map (T.mor₃⟦k⟧') ≫ u.hom) := by
      have h0 : E.map ((k.negOnePow : ℤ) • (T.mor₃⟦k⟧' ≫
          ((shiftFunctorComm C (1 : ℤ) k).app T.obj₁).hom)) =
          (k.negOnePow : ℤ) • (E.map (T.mor₃⟦k⟧') ≫ u.hom) := by
        rw [E.map_zsmul, E.map_comp]; rfl
      exact h0
    rw [this]; rfl
  have uinj : ∀ x, u.hom x = 0 → x = 0 := fun x hx => by
    apply u.toLinearEquiv.injective
    rw [map_zero]; exact hx
  have usur : ∀ y, ∃ x, u.hom x = y := fun y => u.toLinearEquiv.surjective y
  have hs : (k.negOnePow : ℤ) = 1 ∨ (k.negOnePow : ℤ) = -1 := by
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]
  replace a : ∀ x : E.obj (T.obj₂⟦k⟧), (k.negOnePow : ℤ) • E.map (T.mor₂⟦k⟧') x = 0 → x = 0 :=
    fun x hx => a x ((e2 x).trans hx)
  replace b : ∀ y : E.obj (T.obj₃⟦k⟧), (k.negOnePow : ℤ) • u.hom (E.map (T.mor₃⟦k⟧') y) = 0 ↔
      ∃ x : E.obj (T.obj₂⟦k⟧), (k.negOnePow : ℤ) • E.map (T.mor₂⟦k⟧') x = y := by
    intro y
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (b y).1 ((e3 y).trans h)
      exact ⟨x, (e2 x).symm.trans hx⟩
    · rintro ⟨x, hx⟩
      exact (e3 y).symm.trans ((b y).2 ⟨x, (e2 x).trans hx⟩)
  replace c : ∀ z : E.obj ((T.obj₁⟦k⟧)⟦(1 : ℤ)⟧), ∃ y : E.obj (T.obj₃⟦k⟧),
      (k.negOnePow : ℤ) • u.hom (E.map (T.mor₃⟦k⟧') y) = z := by
    intro z
    obtain ⟨y, hy⟩ := c z
    exact ⟨y, (e3 y).symm.trans hy⟩
  rcases hs with hs | hs <;> simp only [hs, one_smul, neg_smul, neg_eq_zero] at a b c
  · refine ⟨(injective_iff_map_eq_zero _).2 a, fun y => ?_, fun z => ?_⟩
    · refine Iff.trans ⟨fun h => by rw [h, map_zero], uinj _⟩ (b y)
    · obtain ⟨y, hy⟩ := c (u.hom z)
      exact ⟨y, u.toLinearEquiv.injective hy⟩
  · refine ⟨(injective_iff_map_eq_zero _).2 a, fun y => ?_, fun z => ?_⟩
    · refine Iff.trans ⟨fun h => by rw [h, map_zero], uinj _⟩ ((b y).trans ?_)
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨-x, by rw [map_neg]⟩
      · rintro ⟨x, rfl⟩; exact ⟨-x, by rw [map_neg, neg_neg]⟩
    · obtain ⟨y, hy⟩ := c (u.hom (-z))
      refine ⟨y, u.toLinearEquiv.injective ?_⟩
      have h1 : u.hom (-z) = -u.hom z := map_neg _ _
      rw [h1, neg_inj] at hy
      exact hy

lemma part1 (hR : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r = 0 → r = 0) (T : Triangle C)
    (hT : T ∈ distTriang C) (hf : Torsion T.mor₁) (h1 : EFree E T.obj₁) (h2 : EFree E T.obj₂) :
    EFree E T.obj₃ ∧
        (∀ k : ℤ, Function.Injective (E.map (T.mor₂⟦k⟧')) ∧
          Function.Exact (E.map (T.mor₂⟦k⟧')) (E.map (T.mor₃⟦k⟧')) ∧
          Function.Surjective (E.map (T.mor₃⟦k⟧'))) ∧
        Nonempty (E.obj T.obj₃ ≃ₗ[R] E.obj T.obj₂ × E.obj (T.obj₁⟦(1 : ℤ)⟧)) := by
  refine ⟨fun k => ?_, stepk hR hT hf h2, ?_⟩
  · obtain ⟨a, b, c⟩ := stepk hR hT hf h2 k
    have f1 := free2 h1 1 k
    have f2 := h2 k
    obtain ⟨e⟩ := split_of (f := (E.map (T.mor₂⟦k⟧')).hom) (g := (E.map (T.mor₃⟦k⟧')).hom) f1 a b c
    exact Module.Free.of_equiv e.symm
  · have f2 : Module.Free R (E.obj T.obj₂) := free_iso ((shiftFunctorZero C ℤ).app T.obj₂) (h2 0)
    obtain ⟨a, b, c⟩ := step0 hR hT hf f2 (h2 1)
    exact split_of (f := (E.map T.mor₂).hom) (g := (E.map T.mor₃).hom) (h1 1)
      ((injective_iff_map_eq_zero _).2 a) b c

lemma part2 (T : Triangle C) (hT : T ∈ distTriang C) :
    (∃ r : T.obj₃ ⟶ T.obj₂, T.mor₂ ≫ r = 𝟙 _) ↔ T.mor₁ = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    rw [← Category.comp_id T.mor₁, ← hr, ← Category.assoc, comp_distTriang_mor_zero₁₂ T hT,
      zero_comp]
  · intro h
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (𝟙 T.obj₂) (by rw [h, zero_comp])
    exact ⟨g, hg.symm⟩

lemma indec3 (T : Triangle C) (hT : T ∈ distTriang C) (hf : T.mor₁ ≠ 0) (i1 : Indec T.obj₁)
    (i2 : Indec T.obj₂) (v0 : ∀ g : T.obj₂ ⟶ T.obj₁, g = 0)
    (v1 : ∀ g : T.obj₂ ⟶ T.obj₁⟦(1 : ℤ)⟧, g = 0) : Indec T.obj₃ := by
  intro e he
  have z23 := comp_distTriang_mor_zero₂₃ T hT
  have r1 := rot_of_distTriang T hT
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₃ T hT (T.mor₂ ≫ e) (v1 _)
  obtain ⟨c, hc1, hc2⟩ := complete_distinguished_triangle_morphism _ _ r1 r1 a e ha
  change T.mor₃ ≫ c = e ≫ T.mor₃ at hc1
  change (-(T.mor₁⟦(1 : ℤ)⟧')) ≫ a⟦(1 : ℤ)⟧' = c ≫ (-(T.mor₁⟦(1 : ℤ)⟧')) at hc2
  obtain ⟨s, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective c
  have hc3 : (-(T.mor₁⟦(1 : ℤ)⟧')) ≫ a⟦(1 : ℤ)⟧' = s⟦(1 : ℤ)⟧' ≫ (-(T.mor₁⟦(1 : ℤ)⟧')) := hc2
  rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_inj, ← Functor.map_comp,
    ← Functor.map_comp] at hc3
  have hs := (shiftFunctor C (1 : ℤ)).map_injective hc3
  have hd : T.mor₃ ≫ s⟦(1 : ℤ)⟧' = e ≫ T.mor₃ := hc1
  clear hc1 hc2 hc3
  have ia : a ≫ a = a := by
    have h : (a ≫ a - a) ≫ T.mor₂ = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← ha, ← Category.assoc, ← ha, Category.assoc, he,
        sub_self]
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT _ h
    rw [v0 g, zero_comp] at hg
    exact sub_eq_zero.1 hg
  have is : s ≫ s = s := by
    have h : T.mor₃ ≫ ((s ≫ s - s)⟦(1 : ℤ)⟧') = 0 := by
      rw [Functor.map_sub, Functor.map_comp, Preadditive.comp_sub, ← Category.assoc, hd,
        Category.assoc, hd, ← Category.assoc, he, sub_self]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ T.rotate r1 ((s ≫ s - s)⟦(1 : ℤ)⟧') h
    change T.obj₂⟦(1 : ℤ)⟧ ⟶ T.obj₁⟦(1 : ℤ)⟧ at g
    obtain ⟨g', rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g
    have hg' : (s ≫ s - s)⟦(1 : ℤ)⟧' = (-(T.mor₁⟦(1 : ℤ)⟧')) ≫ g'⟦(1 : ℤ)⟧' := hg
    rw [v0 g', Functor.map_zero, comp_zero] at hg'
    have h2 : s ≫ s - s = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by rw [hg', Functor.map_zero])
    exact sub_eq_zero.1 h2
  -- an idempotent that vanishes on both ends is zero
  have key : ∀ e : T.obj₃ ⟶ T.obj₃, e ≫ e = e → T.mor₂ ≫ e = 0 → e ≫ T.mor₃ = 0 → e = 0 := by
    intro e he h1 h2
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ T hT e h1
    rw [← he]
    conv_lhs => rw [hg]
    rw [← hg]
    conv_lhs => arg 2; rw [hg]
    rw [← Category.assoc, h2, zero_comp]
  rcases i2 a ia with a0 | a1 <;> rcases i1 s is with s0 | s1
  · left
    refine key e he (by rw [ha, a0, zero_comp]) (by rw [← hd, s0, Functor.map_zero, comp_zero])
  · exfalso; apply hf
    rw [a0, s1, comp_zero, Category.id_comp] at hs
    exact hs.symm
  · exfalso; apply hf
    rw [a1, s0, zero_comp, Category.comp_id] at hs
    exact hs
  · right
    have := key (𝟙 _ - e) (by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, he]; simp)
      (by rw [Preadditive.comp_sub, ha, a1]; simp)
      (by rw [Preadditive.sub_comp, ← hd, s1, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
        sub_self])
    exact (sub_eq_zero.1 this).symm

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
lemma summand {Y Z W : C} (hW : Indec W) (b : BinaryBicone Y Z) (φ : b.pt ≅ W) :
    IsZero Y ∨ IsZero Z := by
  have h := hW (φ.inv ≫ b.fst ≫ b.inl ≫ φ.hom) (by simp)
  have e : b.fst ≫ b.inl = φ.hom ≫ (φ.inv ≫ b.fst ≫ b.inl ≫ φ.hom) ≫ φ.inv := by simp
  rcases h with h | h
  · left
    rw [h, zero_comp, comp_zero] at e
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 Y = b.inl ≫ (b.fst ≫ b.inl) ≫ b.fst := by simp
    rw [this, e, zero_comp, comp_zero]
  · right
    rw [h, Category.id_comp, Iso.hom_inv_id] at e
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 Z = b.inr ≫ (𝟙 b.pt) ≫ b.snd := by simp
    rw [this, ← e]; simp

end cat

end OMA.P85568

open OMA.P85568 OMA.S_mo_85568 CategoryTheory Limits Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_85568.main := by
  intro C _ _ _ _ _ _ R _ E _ _ hR
  refine ⟨part1 hR, part2, ?_, ?_⟩
  · intro T hT hf i1 i2 v0 v1
    have h := indec3 T hT hf i1 i2 v0 v1
    exact ⟨h, fun Y Z b _ ⟨φ⟩ => summand h b φ⟩
  · intro X A f i p hT hf hA v h0 h0' n
    induction n with
    | zero => exact ⟨h0, h0'⟩
    | succ n ih =>
      exact ⟨(part1 hR _ (hT n) (hf n).2 (hA n).1 ih.1).1,
        indec3 _ (hT n) (hf n).1 (hA n).2 ih.2 (v n).1 (v n).2⟩
