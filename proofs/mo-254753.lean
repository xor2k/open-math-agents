import OMAStatements.S_mo_254753

open OMA.S_mo_254753
open Finset

noncomputable def moMatches {n : ℕ} (H : Graph n) (j : ℕ) (F : Graph n)
    (ws : List (Graph n)) : Finset (Graph n) := by
  classical
  exact (H \ F).powerset.filter fun G =>
    G.card = j ∧ ∀ W ∈ ws, ¬ G ⊆ H \ W

lemma mo_mem_matches {n : ℕ} {H F G : Graph n} {j : ℕ} {ws : List (Graph n)} :
    G ∈ moMatches H j F ws ↔
      G ⊆ H \ F ∧ G.card = j ∧ ∀ W ∈ ws, ¬ G ⊆ H \ W := by
  classical
  simp [moMatches]

lemma mo_subset_sdiff_union {n : ℕ} {H F W G : Graph n} :
    G ⊆ H \ (F ∪ W) ↔ G ⊆ H \ F ∧ G ⊆ H \ W := by
  constructor
  · intro h
    constructor
    · intro e he
      have hh := h he
      simp only [mem_sdiff, mem_union, not_or] at hh
      exact mem_sdiff.mpr ⟨hh.1, hh.2.1⟩
    · intro e he
      have hh := h he
      simp only [mem_sdiff, mem_union, not_or] at hh
      exact mem_sdiff.mpr ⟨hh.1, hh.2.2⟩
  · rintro ⟨hF, hW⟩ e he
    have hhF := mem_sdiff.mp (hF he)
    have hhW := mem_sdiff.mp (hW he)
    exact mem_sdiff.mpr ⟨hhF.1, fun h => (mem_union.mp h).elim hhF.2 hhW.2⟩

lemma mo_card_sdiff_int {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    ((s \ t).card : ℤ) = (s.card : ℤ) - (t.card : ℤ) := by
  have hc : (s \ t).card + t.card = s.card := card_sdiff_add_card_eq_card h
  apply eq_sub_of_add_eq
  exact_mod_cast hc

lemma mo_avoid_card {n : ℕ} (H : Graph n) (j : ℕ) (ws : List (Graph n))
    (F : Graph n) : avoid H j F ws = ((moMatches H j F ws).card : ℤ) := by
  induction ws generalizing F with
  | nil =>
    classical
    have h : moMatches H j F [] = (H \ F).powersetCard j := by
      ext G
      simp [mo_mem_matches, mem_powersetCard]
    rw [h, card_powersetCard]
    rfl
  | cons W ws ih =>
    rw [avoid, ih, ih]
    have hsub : moMatches H j (F ∪ W) ws ⊆ moMatches H j F ws := by
      intro G hG
      rcases mo_mem_matches.mp hG with ⟨h, hj, hw⟩
      exact mo_mem_matches.mpr ⟨(mo_subset_sdiff_union.mp h).1, hj, hw⟩
    have heq : moMatches H j F (W :: ws) =
        moMatches H j F ws \ moMatches H j (F ∪ W) ws := by
      ext G
      simp only [mo_mem_matches, mem_sdiff, mo_subset_sdiff_union, List.mem_cons]
      aesop
    rw [heq, mo_card_sdiff_int hsub]

lemma mo_cut_mono {n : ℕ} {G H : Graph n} (h : G ⊆ H) (A : Finset (Fin n)) :
    cut G A ⊆ cut H A := by
  intro e he
  rw [cut, mem_filter] at he ⊢
  exact ⟨h he.1, he.2⟩

lemma mo_atLeast_iff {n : ℕ} {H G : Graph n} (hGH : G ⊆ H) (k : ℕ) :
    atLeast G k ↔ ∀ W ∈ (forbidden H k).toList, ¬ G ⊆ H \ W := by
  classical
  simp only [mem_toList]
  constructor
  · intro hk W hW hmiss
    unfold forbidden at hW
    obtain ⟨A, hA, hW⟩ := mem_biUnion.mp hW
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hW
    have hsmall := (mem_filter.mp hB).2
    have hsub : cut G A ⊆ B := by
      intro e he
      have heH := mo_cut_mono hGH A he
      have heG : e ∈ G := (mem_filter.mp he).1
      by_contra hb
      exact (mem_sdiff.mp (hmiss heG)).2 (mem_sdiff.mpr ⟨heH, hb⟩)
    exact (not_lt_of_ge ((hk A hA).trans (card_le_card hsub))) hsmall
  · intro h A hA
    by_contra hn
    have hW : cut H A \ cut G A ∈ forbidden H k := by
      apply mem_biUnion.mpr
      refine ⟨A, hA, mem_image.mpr ⟨cut G A, ?_, rfl⟩⟩
      exact mem_filter.mpr ⟨mem_powerset.mpr (mo_cut_mono hGH A), Nat.lt_of_not_ge hn⟩
    apply h _ hW
    intro e he
    refine mem_sdiff.mpr ⟨hGH he, ?_⟩
    intro heW
    obtain ⟨heH, heNot⟩ := mem_sdiff.mp heW
    exact heNot (mem_filter.mpr ⟨he, (mem_filter.mp heH).2⟩)

lemma mo_mem_forbidden_matches {n : ℕ} {H G : Graph n} {k j : ℕ} :
    G ∈ moMatches H j ∅ (forbidden H k).toList ↔
      G ⊆ H ∧ G.card = j ∧ atLeast G k := by
  rw [mo_mem_matches, sdiff_empty]
  constructor
  · rintro ⟨h, hj, hw⟩
    exact ⟨h, hj, (mo_atLeast_iff h k).mpr hw⟩
  · rintro ⟨h, hj, hk⟩
    exact ⟨h, hj, (mo_atLeast_iff h k).mp hk⟩

lemma mo_count_eq {n : ℕ} (H : Graph n) (k j : ℕ) :
    countAt H k j = (((levelGraphs H k).filter fun G => G.card = j).card : ℤ) := by
  classical
  unfold countAt
  rw [mo_avoid_card, mo_avoid_card]
  have hsub : moMatches H j ∅ (forbidden H (k + 1)).toList ⊆
      moMatches H j ∅ (forbidden H k).toList := by
    intro G hG
    obtain ⟨h, hj, hk⟩ := mo_mem_forbidden_matches.mp hG
    exact mo_mem_forbidden_matches.mpr ⟨h, hj, fun A hA => (Nat.le_succ k).trans (hk A hA)⟩
  rw [← mo_card_sdiff_int hsub]
  congr 2
  ext G
  simp only [mem_sdiff, mo_mem_forbidden_matches, levelGraphs, mem_filter, mem_powerset]
  aesop

lemma mo_group {n : ℕ} (H : Graph n) (k : ℕ) (f : ℕ → ℝ) :
    (∑ G ∈ levelGraphs H k, f G.card) =
      ∑ j ∈ range (H.card + 1),
        (((levelGraphs H k).filter fun G => G.card = j).card : ℝ) * f j := by
  classical
  have hmap : ∀ G ∈ levelGraphs H k, G.card ∈ range (H.card + 1) := by
    intro G hG
    have hsub : G ⊆ H := mem_powerset.mp (mem_filter.mp hG).1
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card hsub))
  have hg :
      (∑ G ∈ levelGraphs H k, f G.card) =
        ∑ j ∈ range (H.card + 1),
          ∑ G ∈ (levelGraphs H k).filter (fun G => G.card = j), f G.card := by
    symm
    exact Finset.sum_fiberwise_of_maps_to hmap _
  rw [hg]
  apply sum_congr rfl
  intro j hj
  calc
    (∑ G ∈ (levelGraphs H k).filter (fun G => G.card = j), f G.card) =
        ∑ _G ∈ (levelGraphs H k).filter (fun G => G.card = j), f j := by
      apply sum_congr rfl
      intro G hG
      rw [(mem_filter.mp hG).2]
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_254753.main := by
  intro n hn H k
  refine ⟨mo_count_eq H k, ?_⟩
  intro p hp0 hp1 hpos
  have hc (j : ℕ) :
      (countAt H k j : ℝ) =
        (((levelGraphs H k).filter fun G => G.card = j).card : ℝ) := by
    rw [mo_count_eq]
    simp
  have hden :
      (∑ G ∈ levelGraphs H k, weight H G p) =
        ∑ j ∈ range (H.card + 1), massAt H k j p := by
    unfold weight
    rw [mo_group H k (fun j => p ^ j * (1 - p) ^ (H.card - j))]
    apply sum_congr rfl
    intro j hj
    rw [massAt, hc, mul_assoc]
  have hnum :
      (∑ G ∈ levelGraphs H k, (G.card : ℝ) * weight H G p) =
        ∑ j ∈ range (H.card + 1), (j : ℝ) * massAt H k j p := by
    unfold weight
    rw [mo_group H k (fun j => (j : ℝ) * (p ^ j * (1 - p) ^ (H.card - j)))]
    apply sum_congr rfl
    intro j hj
    rw [massAt, hc]
    ring
  rw [hnum, hden]
