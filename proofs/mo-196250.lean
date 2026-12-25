import OMAStatements.S_mo_196250
import Mathlib

namespace OMA_Helpers
open Cardinal OMA.S_mo_196250
universe u

theorem inj_card {P : Type u} [Preorder P] {α : Type u} {κ : Cardinal.{u}}
    (h : HasChainCondition P κ) (f : α → P)
    (hf : ∀ i j, i ≠ j → ¬ Compatible (f i) (f j)) : #α < κ := by
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact hf a b hne ⟨f a, le_refl _, hab ▸ le_refl _⟩
  rw [← Cardinal.mk_range_eq f hinj]
  apply h
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  exact hf a b (fun e => hne (e ▸ rfl))

theorem compat {X : Type u} (I : ProperIdeal X) (S T : IdealForcing I) :
    @Compatible _ (idealForcingPreorder I) S T ↔ S.1 ∩ T.1 ∉ I.mem := by
  constructor
  · rintro ⟨r, h1, h2⟩ h
    refine r.2 (I.subset_mem ?_ (I.union_mem (I.union_mem h1 h2) h))
    intro x hx
    by_cases a : x ∈ S.1
    · by_cases b : x ∈ T.1
      · exact Or.inr ⟨a, b⟩
      · exact Or.inl (Or.inr ⟨hx, b⟩)
    · exact Or.inl (Or.inl ⟨hx, a⟩)
  · intro h
    refine ⟨⟨_, h⟩, ?_, ?_⟩
    · exact I.subset_mem (fun x hx => (hx.2 hx.1.1).elim) I.empty_mem
    · exact I.subset_mem (fun x hx => (hx.2 hx.1.2).elim) I.empty_mem

theorem sat {X : Type u} (I : ProperIdeal X) (κ : Cardinal.{u}) :
    @HasChainCondition (IdealForcing I) (idealForcingPreorder I) κ ↔ IsSaturated I κ := by
  letI := idealForcingPreorder I
  constructor
  · intro h A hA hp
    refine inj_card h (fun a : A => (⟨a.1, hA a.1 a.2⟩ : IdealForcing I)) ?_
    intro a b hne hc
    exact (compat I _ _).1 hc (hp a.2 b.2 (fun e => hne (Subtype.ext e)))
  · intro h A hA
    have hi : Function.Injective (fun S : IdealForcing I => S.1) := fun _ _ e => Subtype.ext e
    rw [← Cardinal.mk_image_eq (s := A) hi]
    apply h
    · rintro _ ⟨S, _, rfl⟩
      exact S.2
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
      by_contra hc
      exact hA hS hT (fun e => hne (e ▸ rfl)) ((compat I S T).2 hc)

theorem dense {P : Type u} [Preorder P] (D : Set P) (κ : Cardinal.{u}) (hD : IsDense D) :
    HasChainCondition D κ ↔ HasChainCondition P κ := by
  constructor
  · intro h A hA
    choose d hd hle using hD
    refine inj_card h (fun a : A => (⟨d a.1, hd a.1⟩ : D)) ?_
    rintro a b hne ⟨r, h1, h2⟩
    exact hA a.2 b.2 (fun e => hne (Subtype.ext e))
      ⟨r.1, le_trans h1 (hle _), le_trans h2 (hle _)⟩
  · intro h A hA
    refine inj_card h (fun a : A => a.1.1) ?_
    rintro a b hne ⟨r, h1, h2⟩
    obtain ⟨q, hq, hqr⟩ := hD r
    have e1 : q ≤ a.1.1 := le_trans hqr h1
    have e2 : q ≤ b.1.1 := le_trans hqr h2
    exact hA a.2 b.2 (fun e => hne (Subtype.ext e)) ⟨⟨q, hq⟩, e1, e2⟩

theorem poss {P Y : Type u} [Preorder P] {κ : Cardinal.{u}} (R : P → Y → Prop) (p₀ : P)
    (h : HasChainCondition P κ) (hR : IsFunctionalForcingRel R) :
    #(PossibleValues R p₀) < κ := by
  have hc : ∀ y : PossibleValues R p₀, ∃ q : P, q ≤ p₀ ∧ R q y.1 := fun y => y.2
  choose q _ hq using hc
  refine inj_card h q ?_
  rintro a b hne ⟨r, h1, h2⟩
  exact hne (Subtype.ext (hR.2 (hR.1 h1 (hq a)) (hR.1 h2 (hq b))))

theorem surj {M I : Type u} {T : I → Type u} {μ : Cardinal.{u}}
    (h0 : Cardinal.aleph0 ≤ μ) (hM : μ ≤ #M) (i : I) (y : T i) (p : LevyCollapse M I T μ) :
    ∃ (q : LevyCollapse M I T μ) (m : M),
      (levyCollapsePreorder (M := M) (I := I) (T := T) (μ := μ)).le q p ∧
        q.fn i m = some y := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, p.fn i m = none := by
    by_contra hn
    push Not at hn
    refine absurd (hM.trans ?_) (not_le.2 p.small_supp)
    refine Cardinal.mk_le_of_injective
      (f := fun m : M => (⟨(i, m), Option.isSome_iff_ne_none.2 (hn m)⟩ :
        { x : I × M | (p.fn x.1 x.2).isSome })) ?_
    intro a b hab
    exact congrArg (fun z => z.1.2) hab
  refine ⟨⟨Function.update p.fn i (Function.update (p.fn i) m (some y)), ?_⟩, m, ?_, by simp⟩
  · refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset
      (t := insert (i, m) { x : I × M | (p.fn x.1 x.2).isSome }) ?_)
      (lt_of_le_of_lt Cardinal.mk_insert_le
        (Cardinal.add_lt_of_lt h0 p.small_supp (Cardinal.one_lt_aleph0.trans_le h0)))
    rintro ⟨a, b⟩ hx
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = m
      · subst hb; exact Or.inl rfl
      · right; simpa [hb] using hx
    · right; simpa [ha] using hx
  · intro a b z hz
    by_cases ha : a = i
    · subst ha
      have hb : b ≠ m := by rintro rfl; simp [hm] at hz
      simpa [hb] using hz
    · simpa [ha] using hz

theorem closed {M I J : Type u} {T : I → Type u} {μ : Cardinal.{u}} [LinearOrder J]
    (hμ : μ.IsRegular) (hJ : #J < μ) (c : J → LevyCollapse M I T μ)
    (hc : ∀ j₁ j₂ : J, j₁ ≤ j₂ →
      (levyCollapsePreorder (M := M) (I := I) (T := T) (μ := μ)).le (c j₂) (c j₁)) :
    ∃ v : LevyCollapse M I T μ, ∀ j : J,
      (levyCollapsePreorder (M := M) (I := I) (T := T) (μ := μ)).le v (c j) := by
  classical
  refine ⟨⟨fun i m => if h : ∃ y, ∃ j, (c j).fn i m = some y then some h.choose else none, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset
      (t := ⋃ j, { x : I × M | ((c j).fn x.1 x.2).isSome }) ?_)
      ((Cardinal.card_iUnion_lt_iff_forall_of_isRegular hμ hJ).2 fun j => (c j).small_supp)
    rintro ⟨a, b⟩ hx
    by_cases h : ∃ y, ∃ j, (c j).fn a b = some y
    · obtain ⟨y, j, hj⟩ := h
      exact Set.mem_iUnion.2 ⟨j, by simp [hj]⟩
    · simp [h] at hx
  · intro j i m y hy
    have h : ∃ y, ∃ j, (c j).fn i m = some y := ⟨y, j, hy⟩
    change (if h : ∃ y, ∃ j, (c j).fn i m = some y then some h.choose else none) = some y
    rw [dif_pos h]
    obtain ⟨k, hk⟩ := h.choose_spec
    rcases le_total j k with hjk | hjk
    · exact hk.symm.trans (hc j k hjk i m y hy)
    · exact (hc k j hjk i m _ hk).symm.trans hy

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_196250.main := by
  refine ⟨fun I κ => ⟨compat I, sat I κ⟩, fun D κ h => dense D κ h,
    fun f hf h => lt_irrefl _ (inj_card h f hf), ?_, fun R p₀ h hR => poss R p₀ h hR, ?_,
    fun h0 hM i y p => surj h0 hM i y p, fun hμ hJ c hc => closed hμ hJ c hc⟩
  · intro X α I S hS hd h
    letI := OMA.S_mo_196250.idealForcingPreorder I
    refine lt_irrefl _ (inj_card h (fun a => (⟨S a, hS a⟩ : OMA.S_mo_196250.IdealForcing I)) ?_)
    intro a b hne hc
    refine (compat I _ _).1 hc ?_
    change S a ∩ S b ∈ I.mem
    rw [Set.disjoint_iff_inter_eq_empty.1 (hd a b hne)]
    exact I.empty_mem
  · intro P Y I _ κ lam R p₀ h hle hreg hI hR
    exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hI).2
      fun i => (poss (R i) p₀ h (hR i)).trans_le hle
