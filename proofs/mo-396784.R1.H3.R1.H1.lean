import OMAReductions.R_mo_396784_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_396784_R1_H3_R1_H1
open OMA.S_mo_396784 OMA.R_mo_396784_R1 OMA.R_mo_396784_R1_H3_R1 Set Cardinal
open scoped Classical

private lemma union_mem_of_iUnion {α : Type} {I : Set (Set α)}
    (hiUnion : ∀ f : ℕ → Set α, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I)
    {s t : Set α} (hs : s ∈ I) (ht : t ∈ I) : s ∪ t ∈ I := by
  have h : s ∪ t = ⋃ n : ℕ, if n = 0 then s else t := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · left; simpa [h0] using hn
      · right; simpa [h0] using hn
  rw [h]
  exact hiUnion _ fun n => by split_ifs <;> assumption

private lemma countable_iUnion_mem {α ι : Type} [Countable ι] {I : Set (Set α)}
    (hempty : ∅ ∈ I)
    (hiUnion : ∀ f : ℕ → Set α, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I)
    (f : ι → Set α) (hf : ∀ i, f i ∈ I) : (⋃ i, f i) ∈ I := by
  by_cases hne : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    have h : (⋃ i, f i) = ⋃ n : ℕ, f (e n) := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨n, rfl⟩ := he i
        exact ⟨n, hi⟩
      · rintro ⟨n, hn⟩
        exact ⟨e n, hn⟩
    rw [h]
    exact hiUnion _ fun n => hf (e n)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simpa [iUnion_of_empty] using hempty

private lemma countable_biUnion_mem {α β : Type} {I : Set (Set α)}
    (hempty : ∅ ∈ I)
    (hiUnion : ∀ f : ℕ → Set α, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I)
    {s : Set β} (hs : s.Countable) (f : β → Set α) (hf : ∀ b ∈ s, f b ∈ I) :
    (⋃ b ∈ s, f b) ∈ I := by
  have : Countable s := hs.to_subtype
  have h : (⋃ b ∈ s, f b) = ⋃ b : s, f b.1 := by
    ext x; simp
  rw [h]
  exact countable_iUnion_mem hempty hiUnion (fun b : s => f b.1) (fun b => hf b.1 b.2)

private lemma mk_Iio_ord_toType_lt {κ : Cardinal.{0}} (y : κ.ord.ToType) :
    Cardinal.mk (Set.Iio y) < κ := by
  have h1 : (Cardinal.mk κ.ord.ToType).ord = Ordinal.type (fun a b : κ.ord.ToType => a < b) := by
    rw [Cardinal.mk_ord_toType, Ordinal.type_toType]
  simpa [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt y h1

private lemma card_cantor : Cardinal.mk CantorSpace = Cardinal.continuum := by
  change Cardinal.mk (ℕ → Bool) = Cardinal.continuum
  simp [Cardinal.two_power_aleph0]

private lemma ideal_ccc_of_dense {α : Type} {I : Set (Set α)}
    (hmono : ∀ s t : Set α, s ⊆ t → t ∈ I → s ∈ I)
    (hI_union : ∀ s t : Set α, s ∈ I → t ∈ I → s ∪ t ∈ I)
    {A : ℕ → Set α} (hA_not : ∀ n, A n ∉ I)
    (hA_dense : ∀ s : Set α, s ∉ I → ∃ n, A n \ s ∈ I)
    (𝒜 : Set (Set α)) (hdisj : 𝒜.PairwiseDisjoint id)
    (hpos : ∀ S ∈ 𝒜, S ∉ I) : 𝒜.Countable := by
  have hex : ∀ S : 𝒜, ∃ n : ℕ, A n \ S.1 ∈ I := fun S => hA_dense S.1 (hpos S.1 S.2)
  choose φ hφ using hex
  have hinj : Function.Injective φ := by
    intro S₁ S₂ hEq
    by_contra hne
    have hdisjS : Disjoint S₁.1 S₂.1 := hdisj S₁.2 S₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hsub : A (φ S₁) ⊆ (A (φ S₁) \ S₁.1) ∪ (A (φ S₁) \ S₂.1) := by
      intro x hx
      by_cases hx1 : x ∈ S₁.1
      · right; exact ⟨hx, Set.disjoint_left.mp hdisjS hx1⟩
      · left; exact ⟨hx, hx1⟩
    have h2 := hφ S₂
    rw [← hEq] at h2
    exact hA_not (φ S₁) (hmono _ _ hsub (hI_union _ _ (hφ S₁) h2))
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

private lemma pullback_ccc {α β : Type} {I : Set (Set β)} {D : α → Set β}
    (hmono : ∀ s t : Set β, s ⊆ t → t ∈ I → s ∈ I)
    (hI_union : ∀ s t : Set β, s ∈ I → t ∈ I → s ∪ t ∈ I)
    {A : ℕ → Set β} (hA_not : ∀ n, A n ∉ I)
    (hA_dense : ∀ s : Set β, s ∉ I → ∃ n, A n \ s ∈ I)
    (hD_disj : Pairwise (Function.onFun Disjoint D))
    (𝒜 : Set (Set α)) (hdisj : 𝒜.PairwiseDisjoint id)
    (hpos : ∀ S ∈ 𝒜, (⋃ o ∈ S, D o) ∉ I) : 𝒜.Countable := by
  have hex : ∀ S : 𝒜, ∃ n : ℕ, A n \ (⋃ o ∈ S.1, D o) ∈ I := fun S =>
    hA_dense _ (hpos S.1 S.2)
  choose φ hφ using hex
  have hinj : Function.Injective φ := by
    intro S₁ S₂ hEq
    by_contra hne
    have hdisjS : Disjoint S₁.1 S₂.1 := hdisj S₁.2 S₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hdisjU : Disjoint (⋃ o ∈ S₁.1, D o) (⋃ o ∈ S₂.1, D o) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [mem_iUnion] at hx1 hx2
      obtain ⟨o₁, ho₁, hxD1⟩ := hx1
      obtain ⟨o₂, ho₂, hxD2⟩ := hx2
      have ho_ne : o₁ ≠ o₂ := fun heq => by
        subst heq
        exact Set.disjoint_left.mp hdisjS ho₁ ho₂
      exact Set.disjoint_left.mp (hD_disj ho_ne) hxD1 hxD2
    have hsub : A (φ S₁) ⊆ (A (φ S₁) \ ⋃ o ∈ S₁.1, D o) ∪ (A (φ S₁) \ ⋃ o ∈ S₂.1, D o) := by
      intro x hx
      by_cases hx1 : x ∈ ⋃ o ∈ S₁.1, D o
      · right; exact ⟨hx, Set.disjoint_left.mp hdisjU hx1⟩
      · left; exact ⟨hx, hx1⟩
    have h2 := hφ S₂
    rw [← hEq] at h2
    exact hA_not (φ S₁) (hmono _ _ hsub (hI_union _ _ (hφ S₁) h2))
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

private lemma pullback_dense {α β : Type} {I : Set (Set β)} {D : α → Set β}
    (hmono : ∀ s t : Set β, s ⊆ t → t ∈ I → s ∈ I)
    (hI_empty : ∅ ∈ I)
    (hiUnion : ∀ f : ℕ → Set β, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I)
    {A : ℕ → Set β} (hA_not : ∀ n, A n ∉ I)
    (hA_dense : ∀ s : Set β, s ∉ I → ∃ n, A n \ s ∈ I)
    (hD_disj : Pairwise (Function.onFun Disjoint D))
    (hD_not : (⋃ o, D o) ∉ I) :
    let K : Set (Set α) := {S | (⋃ o ∈ S, D o) ∈ I}
    ∃ B : ℕ → Set α, (∀ n, B n ∉ K) ∧ ∀ S : Set α, S ∉ K → ∃ n, B n \ S ∈ K := by
  intro K
  have hI_union : ∀ s t : Set β, s ∈ I → t ∈ I → s ∪ t ∈ I := fun s t hs ht =>
    union_mem_of_iUnion hiUnion hs ht
  have hK_univ : Set.univ ∉ K := by
    intro h
    apply hD_not
    simpa [K] using h
  have hK_empty : (∅ : Set α) ∈ K := by
    show (⋃ o ∈ (∅ : Set α), D o) ∈ I
    simpa using hI_empty
  have hK_ccc : ∀ 𝒜 : Set (Set α), 𝒜.PairwiseDisjoint id → (∀ S ∈ 𝒜, S ∉ K) → 𝒜.Countable :=
    fun 𝒜 hdisj hpos => pullback_ccc hmono hI_union hA_not hA_dense hD_disj 𝒜 hdisj hpos
  have hexC : ∀ n : ℕ, ∃ C : Set α,
      ((⋃ o ∈ Cᶜ, D o) ∩ A n ∈ I) ∧
      (∀ R : Set α, R ⊆ C → (⋃ o ∈ R, D o) ∩ A n ∈ I → R ∈ K) := by
    intro n
    let Pfam : Set (Set (Set α)) :=
      {𝒜 | 𝒜.PairwiseDisjoint id ∧ ∀ T ∈ 𝒜, T ∉ K ∧ (⋃ o ∈ T, D o) ∩ A n ∈ I}
    have hzorn : ∃ 𝒜, Maximal (fun x => x ∈ Pfam) 𝒜 := by
      refine zorn_subset Pfam ?_
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun 𝒜 h𝒜 => subset_sUnion_of_mem h𝒜⟩
      · intro T₁ hT₁ T₂ hT₂ hne
        obtain ⟨𝒜₁, h𝒜₁, hT₁'⟩ := hT₁
        obtain ⟨𝒜₂, h𝒜₂, hT₂'⟩ := hT₂
        rcases hchain.total h𝒜₁ h𝒜₂ with h12 | h21
        · exact (hc h𝒜₂).1 (h12 hT₁') hT₂' hne
        · exact (hc h𝒜₁).1 hT₁' (h21 hT₂') hne
      · intro T hT
        obtain ⟨𝒜, h𝒜, hT'⟩ := hT
        exact (hc h𝒜).2 T hT'
    obtain ⟨𝒜, h𝒜max⟩ := hzorn
    have h𝒜 : 𝒜 ∈ Pfam := h𝒜max.prop
    have h𝒜cnt : 𝒜.Countable := hK_ccc 𝒜 h𝒜.1 fun T hT => (h𝒜.2 T hT).1
    let Tstar : Set α := ⋃₀ 𝒜
    refine ⟨Tstarᶜ, ?_, ?_⟩
    · rw [compl_compl]
      have heq : (⋃ o ∈ Tstar, D o) ∩ A n = ⋃ T ∈ 𝒜, ((⋃ o ∈ T, D o) ∩ A n) := by
        ext x
        simp only [mem_inter_iff, mem_iUnion, mem_sUnion, Tstar]
        constructor
        · rintro ⟨⟨o, ⟨T, hT, hoT⟩, hxD⟩, hxA⟩
          exact ⟨T, hT, ⟨o, hoT, hxD⟩, hxA⟩
        · rintro ⟨T, hT, ⟨o, hoT, hxD⟩, hxA⟩
          exact ⟨⟨o, ⟨T, hT, hoT⟩, hxD⟩, hxA⟩
      rw [heq]
      exact countable_biUnion_mem hI_empty hiUnion h𝒜cnt _ fun T hT => (h𝒜.2 T hT).2
    · intro R hRsub hRI
      by_contra hRnot
      have hRdisj : ∀ T ∈ 𝒜, Disjoint R T := by
        intro T hT
        rw [Set.disjoint_left]
        intro o hoR hoT
        exact hRsub hoR (mem_sUnion.mpr ⟨T, hT, hoT⟩)
      have hRnotmem : R ∉ 𝒜 := by
        intro hRmem
        have hne : R.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hRnot
          exact hRnot hK_empty
        obtain ⟨o, ho⟩ := hne
        exact Set.disjoint_left.mp (hRdisj R hRmem) ho ho
      have hmemP : insert R 𝒜 ∈ Pfam := by
        refine ⟨?_, ?_⟩
        · intro T₁ hT₁ T₂ hT₂ hne
          rcases mem_insert_iff.mp hT₁ with rfl | h1 <;>
          rcases mem_insert_iff.mp hT₂ with rfl | h2
          · exact absurd rfl hne
          · exact hRdisj T₂ h2
          · exact (hRdisj T₁ h1).symm
          · exact h𝒜.1 h1 h2 hne
        · intro T hT
          rcases mem_insert_iff.mp hT with rfl | hT'
          · exact ⟨hRnot, hRI⟩
          · exact h𝒜.2 T hT'
      have heq : 𝒜 = insert R 𝒜 := h𝒜max.eq_of_le hmemP (subset_insert R 𝒜)
      exact hRnotmem (heq.symm ▸ mem_insert R 𝒜)
  choose C hC1 hC2 using hexC
  let B : ℕ → Set α := fun n => if C n ∈ K then Set.univ else C n
  refine ⟨B, ?_, ?_⟩
  · intro n
    dsimp only [B]
    split_ifs with h
    · exact hK_univ
    · exact h
  · intro S hS
    obtain ⟨n, hn⟩ := hA_dense _ hS
    have hCnS : C n \ S ∈ K := by
      apply hC2 n (C n \ S) sdiff_subset
      refine hmono _ _ ?_ hn
      intro x ⟨hxU, hxA⟩
      refine ⟨hxA, ?_⟩
      intro hxS
      simp only [mem_iUnion] at hxU hxS
      obtain ⟨o₁, ⟨_, ho₁S⟩, hxD1⟩ := hxU
      obtain ⟨o₂, ho₂S, hxD2⟩ := hxS
      have hne : o₁ ≠ o₂ := fun heq => ho₁S (heq ▸ ho₂S)
      exact Set.disjoint_left.mp (hD_disj hne) hxD1 hxD2
    have hCn_not : C n ∉ K := by
      intro hCnK
      have hsub : A n ⊆ (A n \ ⋃ o ∈ S, D o) ∪ ((⋃ o ∈ (C n)ᶜ, D o) ∩ A n) ∪
          (⋃ o ∈ C n, D o) := by
        intro x hxA
        by_cases hxS : x ∈ ⋃ o ∈ S, D o
        · simp only [mem_iUnion] at hxS
          obtain ⟨o, _, hxDo⟩ := hxS
          by_cases hoC : o ∈ C n
          · exact Or.inr (mem_iUnion.mpr ⟨o, mem_iUnion.mpr ⟨hoC, hxDo⟩⟩)
          · exact Or.inl (Or.inr ⟨mem_iUnion.mpr ⟨o, mem_iUnion.mpr ⟨hoC, hxDo⟩⟩, hxA⟩)
        · exact Or.inl (Or.inl ⟨hxA, hxS⟩)
      exact hA_not n (hmono _ _ hsub (hI_union _ _ (hI_union _ _ hn (hC1 n)) hCnK))
    refine ⟨n, ?_⟩
    dsimp only [B]
    rw [if_neg hCn_not]
    exact hCnS

private lemma ideal_atomless_of_emb {α : Type} {K : Set (Set α)}
    (hmono : ∀ s t : Set α, s ⊆ t → t ∈ K → s ∈ K)
    (hempty : ∅ ∈ K)
    (hsingle : ∀ a : α, ({a} : Set α) ∈ K)
    (hiUnion : ∀ f : ℕ → Set α, (∀ n, f n ∈ K) → (⋃ n, f n) ∈ K)
    (emb : α ↪ CantorSpace) :
    ∀ S : Set α, S ∉ K → ∃ T ⊆ S, T ∉ K ∧ S \ T ∉ K := by
  have hunion : ∀ s t : Set α, s ∈ K → t ∈ K → s ∪ t ∈ K := fun s t hs ht =>
    union_mem_of_iUnion hiUnion hs ht
  intro S hS
  by_contra hnot
  push Not at hnot
  have hdec : ∀ T ⊆ S, T ∈ K ∨ S \ T ∈ K := by
    intro T hT
    by_cases hT' : T ∈ K
    · exact Or.inl hT'
    · exact Or.inr (hnot T hT hT')
  have hbit : ∀ n : ℕ, ∃ b : Bool, {o ∈ S | emb o n ≠ b} ∈ K := by
    intro n
    rcases hdec {o ∈ S | emb o n = true} (fun o ho => ho.1) with h0 | h1
    · refine ⟨false, hmono _ _ ?_ h0⟩
      intro o ⟨hoS, hne⟩
      refine ⟨hoS, ?_⟩
      cases h : emb o n <;> simp_all
    · refine ⟨true, hmono _ _ ?_ h1⟩
      intro o ⟨hoS, hne⟩
      exact ⟨hoS, fun h => hne h.2⟩
  choose b hb using hbit
  have hdiff : {o ∈ S | emb o ≠ b} ∈ K := by
    have hsub : {o ∈ S | emb o ≠ b} ⊆ ⋃ n : ℕ, {o ∈ S | emb o n ≠ b n} := by
      intro o ⟨hoS, hne⟩
      have : ∃ n, emb o n ≠ b n := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨n, hn⟩ := this
      exact mem_iUnion.mpr ⟨n, hoS, hn⟩
    exact hmono _ _ hsub (hiUnion _ hb)
  have heqS : {o ∈ S | emb o = b} ∈ K := by
    by_cases hne : ({o ∈ S | emb o = b}).Nonempty
    · obtain ⟨o0, ho0⟩ := hne
      have hsub : {o ∈ S | emb o = b} ⊆ {o0} := by
        intro o ho
        exact emb.injective (ho.2.trans ho0.2.symm)
      exact hmono _ _ hsub (hsingle o0)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact hempty
  have hSunion : S = {o ∈ S | emb o ≠ b} ∪ {o ∈ S | emb o = b} := by
    ext o; simp only [mem_union, mem_ofPred_eq]; tauto
  rw [hSunion] at hS
  exact hS (hunion _ _ hdiff heqS)

private lemma exists_gt_in_ord {κ : Cardinal.{0}} (hκ_gt : Cardinal.aleph0 < κ)
    (γ : κ.ord.ToType) : ∃ δ : κ.ord.ToType, γ < δ := by
  by_contra hnot
  push Not at hnot
  let S : Set κ.ord.ToType := Set.Iio γ ∪ {γ}
  have heq : (Set.univ : Set κ.ord.ToType) = S := by
    ext x
    simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, true_iff, S]
    exact lt_or_eq_of_le (hnot x)
  have hlt : Cardinal.mk S < κ := by
    calc Cardinal.mk S
        ≤ Cardinal.mk (Set.Iio γ) + Cardinal.mk ({γ} : Set κ.ord.ToType) := Cardinal.mk_union_le _ _
      _ = Cardinal.mk (Set.Iio γ) + 1 := by simp
      _ < κ := Cardinal.add_lt_of_lt hκ_gt.le (mk_Iio_ord_toType_lt γ)
          (lt_trans Cardinal.one_lt_aleph0 hκ_gt)
  rw [← heq, Cardinal.mk_univ, Cardinal.mk_ord_toType] at hlt
  exact lt_irrefl κ hlt

private lemma solovay_normal {κ : Cardinal.{0}}
    (hκ_gt : Cardinal.aleph0 < κ)
    (hκ_le_cont : κ ≤ Cardinal.continuum)
    {J : Set (Set κ.ord.ToType)}
    (huniv : Set.univ ∉ J)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ J → s ∈ J)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ J) → (⋃ i, f i) ∈ J)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ J → ∃ t ⊆ s, t ∉ J ∧ s \ t ∉ J)
    (A : ℕ → Set κ.ord.ToType) (hA_not : ∀ n, A n ∉ J)
    (hA_dense : ∀ s : Set κ.ord.ToType, s ∉ J → ∃ n, A n \ s ∈ J) :
    ∃ K : Set (Set κ.ord.ToType),
      Set.univ ∉ K ∧
      (∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K) ∧
      (∀ (ι : Type), Cardinal.mk ι < κ →
        ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K) ∧
      (∀ s : Set κ.ord.ToType, s ∉ K →
        ∀ f : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, f x < x) →
          ∃ δ : κ.ord.ToType, {x ∈ s | f x = δ} ∉ K) ∧
      (∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K) ∧
      (∃ B : ℕ → Set κ.ord.ToType, (∀ n, B n ∉ K) ∧
        ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K) := by
  have hiUnion : ∀ f : ℕ → Set κ.ord.ToType, (∀ n, f n ∈ J) → (⋃ n, f n) ∈ J :=
    fun f hf => hcomp ℕ (by simpa using hκ_gt) f hf
  have hJ_empty : (∅ : Set κ.ord.ToType) ∈ J := by
    obtain ⟨n, hn⟩ := hA_dense Set.univ huniv
    simpa using hn
  have hJ_union : ∀ s t : Set κ.ord.ToType, s ∈ J → t ∈ J → s ∪ t ∈ J := fun s t hs ht =>
    union_mem_of_iUnion hiUnion hs ht
  have hJ_single : ∀ x : κ.ord.ToType, ({x} : Set κ.ord.ToType) ∈ J := by
    intro x
    by_contra hx
    obtain ⟨t, htsub, htnot, hdiffnot⟩ := hatom {x} hx
    by_cases hxt : x ∈ t
    · have hsub : {x} \ t = ∅ := by
        ext y; simp only [mem_sdiff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and,
          not_not]
        rintro rfl; exact hxt
      rw [hsub] at hdiffnot
      exact hdiffnot hJ_empty
    · have hteq : t = ∅ := by
        ext y; simp only [mem_empty_iff_false, iff_false]
        intro hyt
        have hyx : y = x := htsub hyt
        subst hyx; exact hxt hyt
      rw [hteq] at htnot
      exact htnot hJ_empty
  have hJ_ccc : ∀ 𝒜 : Set (Set κ.ord.ToType),
      𝒜.PairwiseDisjoint id → (∀ S ∈ 𝒜, S ∉ J) → 𝒜.Countable :=
    fun 𝒜 hdisj hpos => ideal_ccc_of_dense hmono hJ_union hA_not hA_dense 𝒜 hdisj hpos
  let Unb : Set (κ.ord.ToType → κ.ord.ToType) :=
    {f | ∀ γ : κ.ord.ToType, {x | f x < γ} ∈ J}
  have hid_unb : (id : κ.ord.ToType → κ.ord.ToType) ∈ Unb := by
    intro γ
    have heq : {x : κ.ord.ToType | x < γ} = ⋃ y : Set.Iio γ, ({y.1} : Set κ.ord.ToType) := by
      ext x; simp
    dsimp only [id]
    rw [heq]
    exact hcomp (Set.Iio γ) (mk_Iio_ord_toType_lt γ) (fun y => {y.1}) (fun y => hJ_single y.1)
  have hex_min : ∃ f0 ∈ Unb, ∀ g ∈ Unb, {x | f0 x ≤ g x} ∉ J := by
    by_contra hnot
    push Not at hnot
    have hstep : ∀ f : Unb, ∃ g : Unb, {x | f.1 x ≤ g.1 x} ∈ J := by
      rintro ⟨f, hf⟩
      obtain ⟨g, hg, hlt⟩ := hnot f hf
      exact ⟨⟨g, hg⟩, hlt⟩
    choose step hstep using hstep
    let seq : ℕ → Unb := Nat.rec ⟨id, hid_unb⟩ (fun _ cur => step cur)
    have hE : (⋃ n : ℕ, {x | (seq n).1 x ≤ (seq (n + 1)).1 x}) ∈ J :=
      hiUnion _ fun n => hstep (seq n)
    have hex_x : ∃ x : κ.ord.ToType, x ∉ ⋃ n : ℕ, {x | (seq n).1 x ≤ (seq (n + 1)).1 x} := by
      by_contra hall
      push Not at hall
      have heq : (⋃ n : ℕ, {x | (seq n).1 x ≤ (seq (n + 1)).1 x}) = Set.univ :=
        Set.eq_univ_of_forall hall
      rw [heq] at hE
      exact huniv hE
    obtain ⟨x, hx⟩ := hex_x
    have hdec : ∀ n : ℕ, (seq (n + 1)).1 x < (seq n).1 x := by
      intro n
      have hnotle : ¬ (seq n).1 x ≤ (seq (n + 1)).1 x := fun hle =>
        hx (mem_iUnion.mpr ⟨n, hle⟩)
      exact lt_of_not_ge hnotle
    have hwf : WellFounded (fun a b : κ.ord.ToType => a < b) := IsWellFounded.wf
    let vals : Set κ.ord.ToType := Set.range fun n : ℕ => (seq n).1 x
    have hne : vals.Nonempty := ⟨(seq 0).1 x, 0, rfl⟩
    obtain ⟨n, hn⟩ := hwf.min_mem vals hne
    have hmem_succ : (seq (n + 1)).1 x ∈ vals := ⟨n + 1, rfl⟩
    have hlt_min : (seq (n + 1)).1 x < hwf.min vals hne := hn ▸ hdec n
    exact hwf.not_lt_min vals hmem_succ hlt_min
  obtain ⟨f0, hf0_unb, hf0_min⟩ := hex_min
  have hex_A0 : ∃ A0 : Set κ.ord.ToType, A0 ∉ J ∧
      ∀ B ⊆ A0, B ∉ J → ∀ h : κ.ord.ToType → κ.ord.ToType,
        (∀ x ∈ B, h x < f0 x) → ∃ γ : κ.ord.ToType, {x ∈ B | h x < γ} ∉ J := by
    by_contra hnot
    push Not at hnot
    let Pfam : Set (Set (Set κ.ord.ToType)) :=
      {𝒜 | 𝒜.PairwiseDisjoint id ∧
        ∀ B ∈ 𝒜, B ∉ J ∧ ∃ h : κ.ord.ToType → κ.ord.ToType,
          (∀ x ∈ B, h x < f0 x) ∧ ∀ γ : κ.ord.ToType, {x ∈ B | h x < γ} ∈ J}
    have hzorn : ∃ 𝒜, Maximal (fun x => x ∈ Pfam) 𝒜 := by
      refine zorn_subset Pfam ?_
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun 𝒜 h𝒜 => subset_sUnion_of_mem h𝒜⟩
      · intro T₁ hT₁ T₂ hT₂ hne
        obtain ⟨𝒜₁, h𝒜₁, hT₁'⟩ := hT₁
        obtain ⟨𝒜₂, h𝒜₂, hT₂'⟩ := hT₂
        rcases hchain.total h𝒜₁ h𝒜₂ with h12 | h21
        · exact (hc h𝒜₂).1 (h12 hT₁') hT₂' hne
        · exact (hc h𝒜₁).1 hT₁' (h21 hT₂') hne
      · intro T hT
        obtain ⟨𝒜, h𝒜, hT'⟩ := hT
        exact (hc h𝒜).2 T hT'
    obtain ⟨𝒜, h𝒜max⟩ := hzorn
    have h𝒜 : 𝒜 ∈ Pfam := h𝒜max.prop
    have h𝒜cnt : 𝒜.Countable := hJ_ccc 𝒜 h𝒜.1 fun B hB => (h𝒜.2 B hB).1
    let U : Set κ.ord.ToType := ⋃₀ 𝒜
    have hUc_in : Uᶜ ∈ J := by
      by_contra hUc_not
      obtain ⟨B, hBsub, hBnot, h, hlt, hbd⟩ := hnot Uᶜ hUc_not
      have hBdisj : ∀ T ∈ 𝒜, Disjoint B T := by
        intro T hT
        rw [Set.disjoint_left]
        intro x hxB hxT
        exact hBsub hxB (mem_sUnion.mpr ⟨T, hT, hxT⟩)
      have hBnotmem : B ∉ 𝒜 := by
        intro hBmem
        have hne : B.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hBnot
          exact hBnot hJ_empty
        obtain ⟨x, hx⟩ := hne
        exact Set.disjoint_left.mp (hBdisj B hBmem) hx hx
      have hmemP : insert B 𝒜 ∈ Pfam := by
        refine ⟨?_, ?_⟩
        · intro T₁ hT₁ T₂ hT₂ hne
          rcases mem_insert_iff.mp hT₁ with rfl | h1 <;>
          rcases mem_insert_iff.mp hT₂ with rfl | h2
          · exact absurd rfl hne
          · exact hBdisj T₂ h2
          · exact (hBdisj T₁ h1).symm
          · exact h𝒜.1 h1 h2 hne
        · intro T hT
          rcases mem_insert_iff.mp hT with rfl | hT'
          · exact ⟨hBnot, h, hlt, hbd⟩
          · exact h𝒜.2 T hT'
      have heq : 𝒜 = insert B 𝒜 := h𝒜max.eq_of_le hmemP (subset_insert B 𝒜)
      exact hBnotmem (heq.symm ▸ mem_insert B 𝒜)
    choose hB hB_lt hB_bd using fun B : 𝒜 => (h𝒜.2 B.1 B.2).2
    let g : κ.ord.ToType → κ.ord.ToType := fun x =>
      if hx : ∃ B : 𝒜, x ∈ B.1 then hB (Classical.choose hx) x else f0 x
    have hg_unb : g ∈ Unb := by
      intro γ
      have hsub : {x | g x < γ} ⊆ Uᶜ ∪ ⋃ B ∈ 𝒜, {x ∈ B | ∀ hB' : B ∈ 𝒜, hB ⟨B, hB'⟩ x < γ} := by
        intro x hx
        by_cases hxU : x ∈ U
        · right
          obtain ⟨B, hBmem, hxB⟩ := hxU
          have hex : ∃ B' : 𝒜, x ∈ B'.1 := ⟨⟨B, hBmem⟩, hxB⟩
          have hch_mem : x ∈ (Classical.choose hex).1 := Classical.choose_spec hex
          have hch_eq : Classical.choose hex = ⟨B, hBmem⟩ := by
            by_contra hne
            have hdisj := h𝒜.1 (Classical.choose hex).2 hBmem (Subtype.coe_ne_coe.mpr hne)
            exact Set.disjoint_left.mp hdisj hch_mem hxB
          have hgx : g x = hB ⟨B, hBmem⟩ x := by
            dsimp only [g]
            rw [dif_pos hex, hch_eq]
          have hx' : g x < γ := hx
          rw [hgx] at hx'
          exact mem_iUnion.mpr ⟨B, mem_iUnion.mpr ⟨hBmem, hxB, fun _ => hx'⟩⟩
        · exact Or.inl hxU
      refine hmono _ _ hsub (hJ_union _ _ hUc_in ?_)
      refine countable_biUnion_mem hJ_empty hiUnion h𝒜cnt _ fun B hBmem => ?_
      refine hmono _ _ ?_ (hB_bd ⟨B, hBmem⟩ γ)
      intro x ⟨hxB, hlt⟩
      exact ⟨hxB, hlt hBmem⟩
    have hg_lt : {x | f0 x ≤ g x} ∈ J := by
      refine hmono _ _ ?_ hUc_in
      intro x hle hxU
      obtain ⟨B, hBmem, hxB⟩ := hxU
      have hex : ∃ B' : 𝒜, x ∈ B'.1 := ⟨⟨B, hBmem⟩, hxB⟩
      have hch_mem : x ∈ (Classical.choose hex).1 := Classical.choose_spec hex
      have hgx : g x = hB (Classical.choose hex) x := by
        dsimp only [g]; rw [dif_pos hex]
      have hle' : f0 x ≤ g x := hle
      rw [hgx] at hle'
      exact not_lt_of_ge hle' (hB_lt (Classical.choose hex) x hch_mem)
    exact hf0_min g hg_unb hg_lt
  obtain ⟨A0, hA0_not, hA0_min⟩ := hex_A0
  let D' : κ.ord.ToType → Set κ.ord.ToType := fun α => A0 ∩ f0 ⁻¹' {α}
  have hD'_disj : Pairwise (Function.onFun Disjoint D') := by
    intro α₁ α₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hD'_union : (⋃ α, D' α) = A0 := by
    ext x
    simp only [mem_iUnion, D', mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨_, hxA0, _⟩; exact hxA0
    · intro hxA0; exact ⟨f0 x, hxA0, rfl⟩
  let K : Set (Set κ.ord.ToType) := {S | (⋃ α ∈ S, D' α) ∈ J}
  have hK_iff : ∀ S : Set κ.ord.ToType, S ∈ K ↔ A0 ∩ f0 ⁻¹' S ∈ J := by
    intro S
    have heq : (⋃ α ∈ S, D' α) = A0 ∩ f0 ⁻¹' S := by
      ext x
      simp only [mem_iUnion, D', mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨α, hαS, hxA0, hfx⟩
        exact ⟨hxA0, hfx.symm ▸ hαS⟩
      · rintro ⟨hxA0, hfxS⟩
        exact ⟨f0 x, hfxS, hxA0, rfl⟩
    show (⋃ α ∈ S, D' α) ∈ J ↔ A0 ∩ f0 ⁻¹' S ∈ J
    rw [heq]
  have hK_univ : Set.univ ∉ K := by
    rw [hK_iff]
    simpa using hA0_not
  have hK_mono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K := by
    intro s t hst ht
    rw [hK_iff] at ht ⊢
    exact hmono _ _ (inter_subset_inter_right A0 (preimage_mono hst)) ht
  have hK_comp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K := by
    intro ι hι f hf
    rw [hK_iff]
    have heq : A0 ∩ f0 ⁻¹' (⋃ i, f i) = ⋃ i, (A0 ∩ f0 ⁻¹' (f i)) := by
      ext x; simp
    rw [heq]
    exact hcomp ι hι _ fun i => (hK_iff (f i)).mp (hf i)
  have hK_empty : (∅ : Set κ.ord.ToType) ∈ K := by
    rw [hK_iff]; simpa using hJ_empty
  have hK_single : ∀ γ : κ.ord.ToType, ({γ} : Set κ.ord.ToType) ∈ K := by
    intro γ
    rw [hK_iff]
    obtain ⟨δ, hγδ⟩ := exists_gt_in_ord hκ_gt γ
    refine hmono _ _ ?_ (hf0_unb δ)
    intro x ⟨_, hfx⟩
    change f0 x < δ
    have hfx' : f0 x = γ := hfx
    rw [hfx']
    exact hγδ
  have hK_normal : ∀ s : Set κ.ord.ToType, s ∉ K →
      ∀ r : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, r x < x) →
        ∃ δ : κ.ord.ToType, {x ∈ s | r x = δ} ∉ K := by
    intro s hs r hr
    let B : Set κ.ord.ToType := A0 ∩ f0 ⁻¹' s
    have hB_sub : B ⊆ A0 := inter_subset_left
    have hB_not : B ∉ J := fun h => hs ((hK_iff s).mpr h)
    have hlt : ∀ x ∈ B, r (f0 x) < f0 x := fun x hx => hr (f0 x) hx.2
    obtain ⟨γ, hγ⟩ := hA0_min B hB_sub hB_not (fun x => r (f0 x)) hlt
    have hex_δ : ∃ δ : Set.Iio γ, {x ∈ B | r (f0 x) = δ.1} ∉ J := by
      by_contra hall
      push Not at hall
      have heq : {x ∈ B | r (f0 x) < γ} = ⋃ δ : Set.Iio γ, {x ∈ B | r (f0 x) = δ.1} := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, mem_Iio]
        constructor
        · rintro ⟨hxB, hlt⟩; exact ⟨r (f0 x), hlt, hxB, rfl⟩
        · rintro ⟨δ, hδγ, hxB, heq⟩; exact ⟨hxB, heq ▸ hδγ⟩
      rw [heq] at hγ
      exact hγ (hcomp (Set.Iio γ) (mk_Iio_ord_toType_lt γ) _ hall)
    obtain ⟨⟨δ, _⟩, hδ⟩ := hex_δ
    refine ⟨δ, ?_⟩
    rw [hK_iff]
    have heq : A0 ∩ f0 ⁻¹' {x ∈ s | r x = δ} = {x ∈ B | r (f0 x) = δ} := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, B]; tauto
    rw [heq]
    exact hδ
  have hinj_ex : Nonempty (κ.ord.ToType ↪ CantorSpace) :=
    (Cardinal.le_def κ.ord.ToType CantorSpace).mp
      (by rw [Cardinal.mk_ord_toType, card_cantor]; exact hκ_le_cont)
  obtain ⟨emb⟩ := hinj_ex
  have hK_atom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K :=
    ideal_atomless_of_emb hK_mono hK_empty hK_single
      (fun f hf => hK_comp ℕ (by simpa using hκ_gt) f hf) emb
  have hK_dense : ∃ B : ℕ → Set κ.ord.ToType, (∀ n, B n ∉ K) ∧
      ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K :=
    pullback_dense hmono hJ_empty hiUnion hA_not hA_dense hD'_disj (hD'_union.symm ▸ hA0_not)
  exact ⟨K, hK_univ, hK_mono, hK_comp, hK_normal, hK_atom, hK_dense⟩

theorem main : OMA.R_mo_396784_R1_H3_R1.H1 := by
  intro κ J hgt _ _ hle huniv hmono hcomp hatom hdense
  obtain ⟨A, hA_not, hA_dense⟩ := hdense
  have heq : Nonempty (κ.out ≃ κ.ord.ToType) :=
    Cardinal.eq.mp (by rw [Cardinal.mk_out, Cardinal.mk_ord_toType])
  obtain ⟨e⟩ := heq
  let J' : Set (Set κ.ord.ToType) := {S | e.symm '' S ∈ J}
  have hJ'_univ : Set.univ ∉ J' := by
    show e.symm '' Set.univ ∉ J
    rw [Set.image_univ, e.symm.range_eq_univ]
    exact huniv
  have hJ'_mono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ J' → s ∈ J' :=
    fun s t hst ht => hmono _ _ (Set.image_mono hst) ht
  have hJ'_comp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ J') → (⋃ i, f i) ∈ J' := by
    intro ι hι f hf
    show e.symm '' (⋃ i, f i) ∈ J
    rw [Set.image_iUnion]
    exact hcomp ι hι (fun i => e.symm '' f i) hf
  have hJ'_atom : ∀ s : Set κ.ord.ToType, s ∉ J' → ∃ t ⊆ s, t ∉ J' ∧ s \ t ∉ J' := by
    intro s hs
    obtain ⟨t', ht'sub, ht'not, hdiffnot⟩ := hatom (e.symm '' s) hs
    refine ⟨e '' t', ?_, ?_, ?_⟩
    · rintro x ⟨y, hyt', rfl⟩
      obtain ⟨z, hzs, hzy⟩ := ht'sub hyt'
      have : z = e y := by simpa using congrArg e hzy
      exact this ▸ hzs
    · show e.symm '' (e '' t') ∉ J
      rwa [Set.image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
        Set.image_id]
    · show e.symm '' (s \ e '' t') ∉ J
      have heq' : e.symm '' (s \ e '' t') = (e.symm '' s) \ t' := by
        rw [Set.image_sdiff e.symm.injective, Set.image_image,
          show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply, Set.image_id]
      rwa [heq']
  have hA'_not : ∀ n, e '' A n ∉ J' := by
    intro n
    show e.symm '' (e '' A n) ∉ J
    rw [Set.image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
      Set.image_id]
    exact hA_not n
  have hA'_dense : ∀ s : Set κ.ord.ToType, s ∉ J' → ∃ n, (e '' A n) \ s ∈ J' := by
    intro s hs
    obtain ⟨n, hn⟩ := hA_dense (e.symm '' s) hs
    refine ⟨n, ?_⟩
    show e.symm '' (e '' A n \ s) ∈ J
    have heq' : e.symm '' (e '' A n \ s) = A n \ e.symm '' s := by
      rw [Set.image_sdiff e.symm.injective, Set.image_image,
        show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply, Set.image_id]
    rwa [heq']
  exact solovay_normal hgt hle hJ'_univ hJ'_mono hJ'_comp hJ'_atom (fun n => e '' A n) hA'_not hA'_dense

end OMA.P_mo_396784_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_396784_R1_H3_R1.H1 := OMA.P_mo_396784_R1_H3_R1_H1.main
