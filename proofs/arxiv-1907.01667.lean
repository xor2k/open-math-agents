import OMAStatements.S_arxiv_1907_01667
import Mathlib

open OMA.S_arxiv_1907_01667

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01667.main := by
  intro V _ K hK hcard hT3' _ hedge hchi
  obtain ⟨T, hT, hT3⟩ := hT3'
  set S : Finset V := K.biUnion id with hSdef
  have hS : ∀ v, v ∈ S ↔ {v} ∈ K := by
    intro v
    constructor
    · intro h
      obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp h
      exact hK.2 s hs {v} (by simpa using hv) (by simp)
    · intro h
      exact Finset.mem_biUnion.mpr ⟨{v}, h, by simp⟩
  have hn : numSimplices K 0 = S.card := by
    unfold numSimplices
    have : K.filter (fun s => s.card = 0+1) = S.image (fun v => ({v} : Finset V)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h2
        exact ⟨v, (hS v).2 h1, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(hS v).1 hv, by simp⟩
    rw [this, Finset.card_image_of_injective _ Finset.singleton_injective]
  have he : numSimplices K 1 ≤ S.card.choose 2 := by
    unfold numSimplices
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro s hs
    simp only [Finset.mem_filter] at hs
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hs.2⟩
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨s, hs.1, hv⟩
  have ht : 2 * numSimplices K 1 ≤ 3 * numSimplices K 2 := by
    unfold numSimplices
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := K.filter (fun s => s.card = 1+1)) (t := K.filter (fun s => s.card = 2+1))
      (fun a b => a ⊆ b)
    have h1 : ∀ a ∈ K.filter (fun s => s.card = 1+1),
        2 ≤ ((K.filter (fun s => s.card = 2+1)).bipartiteAbove (fun a b => a ⊆ b) a).card := by
      intro a ha
      simp only [Finset.mem_filter] at ha
      have := hedge a ha.1 ha.2
      have heq : (K.filter (fun s => s.card = 2+1)).bipartiteAbove (fun a b => a ⊆ b) a
          = K.filter (fun t => t.card = 3 ∧ a ⊆ t) := by
        ext x
        simp only [Finset.bipartiteAbove, Finset.mem_filter]
        tauto
      rw [heq]; exact this
    have h2 : ∀ b ∈ K.filter (fun s => s.card = 2+1),
        ((K.filter (fun s => s.card = 1+1)).bipartiteBelow (fun a b => a ⊆ b) b).card = 3 := by
      intro b hb
      simp only [Finset.mem_filter] at hb
      have heq : (K.filter (fun s => s.card = 1+1)).bipartiteBelow (fun a b => a ⊆ b) b
          = Finset.powersetCard 2 b := by
        ext x
        simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
        · rintro ⟨h', h⟩
          refine ⟨⟨hK.2 b hb.1 x h' ?_, h⟩, h'⟩
          rw [← Finset.card_pos]; omega
      rw [heq, Finset.card_powersetCard, hb.2]; rfl
    have s1 := Finset.sum_le_sum h1
    rw [Finset.sum_const_nat h2] at key
    simp only [smul_eq_mul, Finset.sum_const] at s1
    rw [key] at s1
    omega
  have h4 : 4 ≤ S.card := by
    obtain ⟨e, heT, he2⟩ := Finset.exists_subset_card_eq (s := T) (n := 2) (by omega)
    have heK : e ∈ K := hK.2 T hT e heT (by rw [← Finset.card_pos]; omega)
    have := hedge e heK he2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (K.filter (fun t => t.card = 3 ∧ e ⊆ t)).card)
    simp only [Finset.mem_filter] at ha hb
    have : ∃ T', T' ∈ K ∧ T'.card = 3 ∧ T' ≠ T := by
      by_cases h : a = T
      · exact ⟨b, hb.1, hb.2.1, fun h' => hab (h.trans h'.symm)⟩
      · exact ⟨a, ha.1, ha.2.1, h⟩
    obtain ⟨T', hT', hT'3, hne⟩ := this
    have hsub : T ∪ T' ⊆ S := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_biUnion.mpr ⟨T, hT, h⟩
      · exact Finset.mem_biUnion.mpr ⟨T', hT', h⟩
    have : 3 < (T ∪ T').card := by
      by_contra hc
      apply hne
      have h1 : T = T ∪ T' := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have h2 : T' = T ∪ T' := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      rw [h2, ← h1]
    have := Finset.card_le_card hsub
    omega
  have he' : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have hchiE : chi K = (numSimplices K 0 : ℤ) - numSimplices K 1 + numSimplices K 2 := rfl
  rw [hn] at hchiE
  rw [hn] at *
  have hc : 2 * numSimplices K 1 ≤ S.card * (S.card - 1) := by omega
  have hcz : ((2 * numSimplices K 1 : ℕ) : ℤ) ≤ ((S.card * (S.card - 1) : ℕ) : ℤ) := by exact_mod_cast hc
  have hs1 : ((S.card - 1 : ℕ) : ℤ) = (S.card : ℤ) - 1 := by omega
  push_cast [hs1] at hcz
  have htz : 2 * (numSimplices K 1 : ℤ) ≤ 3 * (numSimplices K 2 : ℤ) := by exact_mod_cast ht
  have h4z : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h4
  constructor
  · have hr : (rho (chi K) : ℤ) ≤ (S.card : ℤ) := by
      unfold rho
      have : ⌈(7 + Real.sqrt (49 - 24 * ((chi K : ℤ) : ℝ))) / 2⌉₊ ≤ S.card := by
        rw [Nat.ceil_le]
        have : Real.sqrt (49 - 24 * ((chi K : ℤ) : ℝ)) ≤ 2 * (S.card : ℝ) - 7 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by linarith, ?_⟩
          have hcr : ((2 * (numSimplices K 1 : ℤ) : ℤ) : ℝ) ≤ (((S.card : ℤ) * ((S.card : ℤ) - 1) : ℤ) : ℝ) := by exact_mod_cast hcz
          have htr : ((2 * (numSimplices K 1 : ℤ) : ℤ) : ℝ) ≤ ((3 * (numSimplices K 2 : ℤ) : ℤ) : ℝ) := by exact_mod_cast htz
          have hchr : ((chi K : ℤ) : ℝ) = (S.card : ℝ) - (numSimplices K 1 : ℝ) + (numSimplices K 2 : ℝ) := by
            rw [hchiE]; push_cast; ring
          push_cast at hcr htr
          rw [hchr]
          nlinarith
        linarith
      exact_mod_cast this
    exact hr
  · rw [hchiE]
    linarith
