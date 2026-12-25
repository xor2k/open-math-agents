import OMAStatements.S_mo_514115
import Mathlib

namespace OMA_Helpers
open Cardinal OMA.S_mo_514115
universe u

lemma supp_lt {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    (hc : ChainCondition κ B) {I J : Type u} {f : I → J → B} (hf : IsName f) (i : I) :
    #({j | f i j ≠ ⊥} : Set J) < κ := by
  have hinj : Set.InjOn (f i) {j | f i j ≠ ⊥} := by
    intro j hj k hk hjk
    by_contra hne
    have h := hf.1 i j k hne
    rw [← hjk, inf_idem] at h
    exact hj h
  rw [← Cardinal.mk_image_eq_of_injOn _ _ hinj]
  apply hc
  · rintro _ ⟨j, hj, rfl⟩
    exact hj
  · rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ hne
    exact disjoint_iff.2 (hf.1 i j k (fun h => hne (by rw [h])))

lemma covers_iff (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] :
    Covers κ B ↔ ChainCondition κ B := by
  constructor
  · intro h A hA hd
    let f : PUnit.{u+1} → Option A → B := fun _ o => o.elim (sSup A)ᶜ (fun a => a.1)
    have hf : IsName f := by
      constructor
      · rintro _ (_ | a) (_ | b) hne
        · exact absurd rfl hne
        · exact disjoint_iff.1 (disjoint_compl_left.mono_right (le_sSup b.2))
        · exact disjoint_iff.1 (disjoint_compl_right.mono_left (le_sSup a.2))
        · exact disjoint_iff.1 (hd a.2 b.2 (fun h => hne (by rw [Subtype.ext h])))
      · intro _
        rw [iSup_option]
        change (sSup A)ᶜ ⊔ ⨆ a : A, a.1 = ⊤
        rw [← sSup_eq_iSup', compl_sup_eq_top]
    obtain ⟨g, hg, hs⟩ := h _ _ f hf
    refine lt_of_le_of_lt ?_ (hg PUnit.unit)
    have hs' := iInf_eq_top.1 hs PUnit.unit
    have key : ∀ a : A, some a ∈ g PUnit.unit := by
      intro a
      by_contra hn
      apply hA a.1 a.2
      have h1 : a.1 ⊓ (⨆ j ∈ g PUnit.unit, f PUnit.unit j) = ⊥ := by
        rw [inf_iSup₂_eq]
        simp only [iSup_eq_bot]
        intro j hj
        exact hf.1 PUnit.unit (some a) j (fun h => hn (h ▸ hj))
      rwa [hs', inf_top_eq] at h1
    exact Cardinal.mk_le_of_injective (f := fun a : A => (⟨some a, key a⟩ : g PUnit.unit))
      (fun a b hab => Option.some_injective _ (congrArg Subtype.val hab))
  · intro hc I J f hf
    refine ⟨fun i => {j | f i j ≠ ⊥}, supp_lt hc hf, iInf_eq_top.2 fun i => ?_⟩
    rw [← top_le_iff, ← hf.2 i]
    refine iSup_le fun j => ?_
    by_cases hj : f i j = ⊥
    · rw [hj]; exact bot_le
    · exact le_iSup₂_of_le j hj le_rfl

lemma cc_set (κ : Cardinal.{u}) (J : Type u) : ChainCondition κ (Set J) ↔ #J < κ := by
  constructor
  · intro h
    have := h (Set.range fun j : J => ({j} : Set J))
      (by rintro _ ⟨j, rfl⟩; exact Set.singleton_ne_empty j)
      (by
        rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
        exact Set.disjoint_singleton.2 (fun h => hne (by rw [h])))
    rwa [Cardinal.mk_range_eq _ Set.singleton_injective] at this
  · intro h A hA hd
    refine lt_of_le_of_lt ?_ h
    have hne : ∀ a : A, ∃ x, x ∈ a.1 := fun a => Set.nonempty_iff_ne_empty.2 (hA a.1 a.2)
    choose c hc using hne
    refine Cardinal.mk_le_of_injective (f := c) fun a b hab => ?_
    by_contra hn
    exact Set.disjoint_left.1 (hd a.2 b.2 (fun h => hn (Subtype.ext h))) (hc a) (hab ▸ hc b)

end OMA_Helpers

open Cardinal OMA.S_mo_514115 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_514115.main := by
  refine ⟨covers_iff, ?_, ?_, ?_, ?_⟩
  · intro B _
    rw [covers_iff]
    intro A _ _
    exact Order.lt_succ_of_le (Cardinal.mk_set_le A)
  · intro κ J
    rw [covers_iff, cc_set]
  · intro κ A B _ _ h hi
    rw [covers_iff, covers_iff]
    intro hc S hS hd
    rw [← Cardinal.mk_image_eq (s := S) hi]
    apply hc
    · rintro _ ⟨a, ha, rfl⟩ h0
      exact hS a ha (hi (h0.trans (map_bot h).symm))
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have h1 : a ⊓ b = ⊥ := disjoint_iff.1 (hd ha hb (fun e => hne (by rw [e])))
      refine disjoint_iff.2 ?_
      change h a ⊓ h b = ⊥
      rw [← map_inf, h1, map_bot]
  · intro κ B _ _ hκ hcov I J f hf hI hJ hsurj
    rw [covers_iff] at hcov
    have hU : (⋃ i, {j | f i j ≠ ⊥}) = (Set.univ : Set J) := by
      refine Set.eq_univ_of_forall fun j => ?_
      by_contra hn
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hn
      have := hsurj j
      simp only [hn, iSup_bot] at this
      exact bot_ne_top this
    have h1 : #J ≤ Cardinal.sum fun i => #({j | f i j ≠ ⊥} : Set J) := by
      rw [← Cardinal.mk_univ, ← hU]
      exact Cardinal.mk_iUnion_le_sum_mk
    exact absurd (hJ.trans h1) (not_le.2
      (Cardinal.sum_lt_of_isRegular hκ hI (fun i => supp_lt hcov hf i)))
