import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
The nonempty membership profiles are the points of the finite ground set.
Adjoining the empty set preserves the incidence count of each point. Closure under intersection
and members with one or two points admit direct counting arguments.
-/

open scoped Classical

namespace FranklAtomQuotient

-- Adapted from wp-frankl-conjecture.R1.H2.R1.H1.
private theorem frequent_of_inter_closed {α : Type} (G : Finset (Set α))
    (hU : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (hne : ∃ A ∈ G, A.Nonempty) (hI : ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) :
    ∃ a : α, G.card ≤ 2 * (G.filter (fun A => a ∈ A)).card := by
  let N := G.filter Set.Nonempty
  have hN : N.Nonempty := by
    obtain ⟨A, hA, hAne⟩ := hne
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, hAne⟩⟩
  obtain ⟨M, hmin⟩ := Finset.exists_minimal hN
  obtain ⟨hM, a, ha⟩ := Finset.mem_filter.mp hmin.prop
  have hdisj (A : Set α) (hA : A ∈ G) (haA : a ∉ A) : A ∩ M = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hAM : A ∩ M ∈ N := Finset.mem_filter.mpr ⟨hI A hA M hM, ⟨x, hx⟩⟩
    exact haA ((hmin.le_of_le hAM Set.inter_subset_right ha).1)
  have hinj : (G.filter (fun A => a ∉ A)).card ≤ (G.filter (fun A => a ∈ A)).card := by
    refine Finset.card_le_card_of_injOn (· ∪ M) ?_ ?_
    · intro A hA
      obtain ⟨hAG, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      exact Finset.mem_filter.mpr ⟨hU A hAG M hM, Or.inr ha⟩
    · intro A hA B hB hEq
      obtain ⟨hAG, haA⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      obtain ⟨hBG, haB⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB)
      have h := congrArg (fun S : Set α => S \ M) hEq
      rwa [Set.union_sdiff_cancel_right (le_of_eq (hdisj A hAG haA)),
        Set.union_sdiff_cancel_right (le_of_eq (hdisj B hBG haB))] at h
  have hsum := Finset.card_filter_add_card_filter_not (s := G) (fun A => a ∈ A)
  exact ⟨a, by omega⟩

-- The counting argument of wp-frankl-conjecture.R1.H1 also applies to finsets.
private theorem frequent_of_pair {β : Type} [DecidableEq β] (K : Finset (Finset β))
    (hU : ∀ A ∈ K, ∀ B ∈ K, A ∪ B ∈ K) {x y : β} (hPair : {x, y} ∈ K) :
    ∃ i : β, K.card ≤ 2 * (K.filter (fun A => i ∈ A)).card := by
  let X := K.filter (fun A => x ∈ A)
  let Y := K.filter (fun A => y ∈ A)
  let Z := K.filter (fun A => ¬ (x ∈ A ∨ y ∈ A))
  have hcount : (X ∪ Y).card + Z.card = K.card := by
    simpa only [X, Y, Z, Finset.filter_or] using
      Finset.card_filter_add_card_filter_not (s := K) (fun A => x ∈ A ∨ y ∈ A)
  have hinj : Z.card ≤ (X ∩ Y).card := by
    refine Finset.card_le_card_of_injOn (· ∪ {x, y}) ?_ ?_
    · intro A hA
      have hAK := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1
      have hUnion := hU A hAK _ hPair
      simp only [Finset.mem_coe, Finset.mem_inter, X, Y, Finset.mem_filter, Finset.mem_union]
      exact ⟨⟨hUnion, Or.inr (by simp)⟩, hUnion, Or.inr (by simp)⟩
    · refine (Finset.disjoint_injOn_union_left {x, y}).mono ?_
      intro A hA
      have havoid := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      simpa [Finset.disjoint_left] using havoid
  have hsum := Finset.card_union_add_card_inter X Y
  rcases le_total X.card Y.card with h | h
  · exact ⟨y, show K.card ≤ 2 * Y.card by omega⟩
  · exact ⟨x, show K.card ≤ 2 * X.card by omega⟩

private theorem frequent_of_finite_quotient
    (hFin : OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1.H2)
    {α : Type} (G : Finset (Set α)) (hG0 : ∅ ∈ G)
    (hGU : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (hGne : ∃ A ∈ G, A.Nonempty) (hGI : ∃ A ∈ G, ∃ B ∈ G, A ∩ B ∉ G) :
    ∃ a : α, G.card ≤ 2 * (G.filter (fun A => a ∈ A)).card := by
  let profile (a : α) := G.filter (fun A => a ∈ A)
  let P := G.powerset.filter (fun p => p.Nonempty ∧ ∃ a : α, profile a = p)
  let e := P.equivFin
  have realized (i : Fin P.card) :
      (e.symm i).val.Nonempty ∧ ∃ a : α, profile a = (e.symm i).val :=
    (Finset.mem_filter.mp (e.symm i).property).2
  let rep (i : Fin P.card) : α := (realized i).2.choose
  have rep_profile (i : Fin P.card) : profile (rep i) = (e.symm i).val :=
    (realized i).2.choose_spec
  let index (a : α) (ha : (profile a).Nonempty) : Fin P.card :=
    e ⟨profile a, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ha, a, rfl⟩⟩
  let encode (A : Set α) : Finset (Fin P.card) :=
    Finset.univ.filter (fun i => rep i ∈ A)
  have mem_encode (i : Fin P.card) (A : Set α) : i ∈ encode A ↔ rep i ∈ A := by
    simp [encode]
  have index_mem_encode (a : α) (ha : (profile a).Nonempty) {A : Set α} (hA : A ∈ G) :
      index a ha ∈ encode A ↔ a ∈ A := by
    have heq : profile (rep (index a ha)) = profile a := by
      rw [rep_profile]
      simp [index]
    rw [mem_encode]
    simpa only [profile, Finset.mem_filter, hA, true_and] using Finset.ext_iff.mp heq A
  have nonempty_profile {a : α} {A : Set α} (hA : A ∈ G) (ha : a ∈ A) :
      (profile a).Nonempty :=
    ⟨A, Finset.mem_filter.mpr ⟨hA, ha⟩⟩
  let decode (S : Finset (Fin P.card)) : Set α :=
    {a | ∃ ha : (profile a).Nonempty, index a ha ∈ S}
  have decode_encode (A : Set α) (hA : A ∈ G) : decode (encode A) = A := by
    ext a
    change (∃ ha : (profile a).Nonempty, index a ha ∈ encode A) ↔ a ∈ A
    constructor
    · rintro ⟨ha, hi⟩
      exact (index_mem_encode a ha hA).mp hi
    · intro ha
      have haP := nonempty_profile hA ha
      exact ⟨haP, (index_mem_encode a haP hA).mpr ha⟩
  have decode_inter (S T : Finset (Fin P.card)) : decode (S ∩ T) = decode S ∩ decode T := by
    ext a
    simp only [decode, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_inter]
    exact ⟨fun ⟨ha, hS, hT⟩ => ⟨⟨ha, hS⟩, ⟨ha, hT⟩⟩,
      fun ⟨⟨ha, hS⟩, ⟨_, hT⟩⟩ => ⟨ha, hS, hT⟩⟩
  have hinj : Set.InjOn encode G := by
    intro A hA B hB h
    simpa only [decode_encode A hA, decode_encode B hB] using congrArg decode h

  let K := G.image encode
  have hK0 : ∅ ∈ K := by
    have h : encode ∅ = ∅ := by ext i; simp [mem_encode]
    rw [← h]
    exact Finset.mem_image_of_mem _ hG0
  have hKU : ∀ S ∈ K, ∀ T ∈ K, S ∪ T ∈ K := by
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
    refine Finset.mem_image.mpr ⟨A ∪ B, hGU A hA B hB, ?_⟩
    ext i
    simp [mem_encode]
  have hKne : ∃ S ∈ K, S.Nonempty := by
    obtain ⟨A, hA, a, ha⟩ := hGne
    let haP := nonempty_profile hA ha
    exact ⟨encode A, Finset.mem_image_of_mem _ hA,
      index a haP, (index_mem_encode a haP hA).mpr ha⟩
  have hCover (i : Fin P.card) : ∃ S ∈ K, i ∈ S := by
    obtain ⟨A, hA⟩ := (realized i).1
    rw [← rep_profile i] at hA
    obtain ⟨hAG, hi⟩ := Finset.mem_filter.mp hA
    exact ⟨encode A, Finset.mem_image_of_mem _ hAG, (mem_encode i A).mpr hi⟩
  have hSep (i j : Fin P.card) (hij : i ≠ j) :
      ∃ S ∈ K, (i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S) := by
    have hprofiles : profile (rep i) ≠ profile (rep j) := by
      intro h
      apply hij
      apply e.symm.injective
      exact Subtype.ext ((rep_profile i).symm.trans (h.trans (rep_profile j)))
    have hdiff : ¬ ∀ A, A ∈ profile (rep i) ↔ A ∈ profile (rep j) :=
      fun h => hprofiles (Finset.ext h)
    push Not at hdiff
    obtain ⟨A, hA⟩ := hdiff
    simp only [profile, Finset.mem_filter] at hA
    have hAG : A ∈ G := by tauto
    refine ⟨encode A, Finset.mem_image_of_mem _ hAG, ?_⟩
    simp only [mem_encode]
    tauto
  have hKI : ∃ S ∈ K, ∃ T ∈ K, S ∩ T ∉ K := by
    obtain ⟨A, hA, B, hB, hAB⟩ := hGI
    refine ⟨encode A, Finset.mem_image_of_mem _ hA, encode B, Finset.mem_image_of_mem _ hB, ?_⟩
    intro h
    obtain ⟨C, hC, heq⟩ := Finset.mem_image.mp h
    have heq' := congrArg decode heq
    rw [decode_inter, decode_encode C hC, decode_encode A hA, decode_encode B hB] at heq'
    exact hAB (heq' ▸ hC)

  have hKfreq : ∃ i : Fin P.card, K.card ≤ 2 * (K.filter (fun S => i ∈ S)).card := by
    by_cases hsmall : ∃ S ∈ K, S ≠ ∅ ∧ S.card < 3
    · obtain ⟨S, hS, hS0, hScard⟩ := hsmall
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
      have h12 : S.card = 1 ∨ S.card = 2 := by omega
      rcases h12 with h1 | h2
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        exact frequent_of_pair K hKU (x := x) (y := x) (by simpa using hS)
      · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
        exact frequent_of_pair K hKU hS
    · apply hFin P.card K hK0 hKU hKne hCover hSep ?_ hKI
      intro S hS
      by_cases h0 : S = ∅
      · exact Or.inl h0
      · exact Or.inr (Nat.le_of_not_gt (fun h => hsmall ⟨S, hS, h0, h⟩))
  obtain ⟨i, hi⟩ := hKfreq
  refine ⟨rep i, ?_⟩
  change (G.image encode).card ≤ 2 * ((G.image encode).filter (fun S => i ∈ S)).card at hi
  have hinj' : Set.InjOn encode (G.filter (fun A => i ∈ encode A)) :=
    hinj.mono (by intro A hA; exact (Finset.mem_filter.mp hA).1)
  rw [Finset.card_image_of_injOn hinj, Finset.filter_image, Finset.card_image_of_injOn hinj'] at hi
  simpa only [mem_encode] using hi

end FranklAtomQuotient

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro hFin α F hU hne _ _
  let G := insert (∅ : Set α) F
  have hG0 : (∅ : Set α) ∈ G := Finset.mem_insert_self _ _
  have hF : F ⊆ G := Finset.subset_insert _ _
  have hGU : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hA
    · simpa using hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · simpa using (hF hA)
    exact hF (hU A hA B hB)
  have hGne : ∃ A ∈ G, A.Nonempty := by
    obtain ⟨A, hA, ha⟩ := hne
    exact ⟨A, hF hA, ha⟩
  have hGfreq : ∃ a : α, G.card ≤ 2 * (G.filter (fun A => a ∈ A)).card := by
    by_cases hI : ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G
    · exact FranklAtomQuotient.frequent_of_inter_closed G hGU hGne hI
    · push Not at hI
      exact FranklAtomQuotient.frequent_of_finite_quotient hFin G hG0 hGU hGne hI
  obtain ⟨a, ha⟩ := hGfreq
  refine ⟨a, (Finset.card_le_card hF).trans ?_⟩
  simpa [G, Finset.filter_insert] using ha
