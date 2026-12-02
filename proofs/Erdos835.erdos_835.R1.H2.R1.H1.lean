import OMAReductions.R_Erdos835_erdos_835_R1_H2_R1
import Mathlib

/-! Each colour class covers each 14-subset once, and inclusion–exclusion rules out disjoint
blocks of the same colour. -/

open Finset

-- adapted from `OMA.Helpers.double_count` in Erdos835.erdos_835.variants.johnson.R2.H3.lean
private theorem countExtensions {α : Type*} [DecidableEq α]
    (U J : Finset α) (F : Finset (Finset α)) (hF : F ⊆ U.powersetCard 15)
    (hJ : J.card < 15) (r : ℕ)
    (hr : ∀ T ∈ U.powersetCard 14, (F.filter (T ⊆ ·)).card = r) :
    (15 - J.card) * (F.filter (J ⊆ ·)).card =
      r * ((U.powersetCard 14).filter (J ⊆ ·)).card := by
  let S := F.filter (J ⊆ ·)
  let P := (U.powersetCard 14).filter (J ⊆ ·)
  have hS : ∀ C ∈ S, (P.bipartiteAbove (fun C T => T ⊆ C) C).card = 15 - J.card := by
    intro C hC
    obtain ⟨hCU, hC15⟩ := mem_powersetCard.mp (hF (mem_filter.mp hC).1)
    have hJC := (mem_filter.mp hC).2
    have heq : P.bipartiteAbove (fun C T => T ⊆ C) C =
        (C.powersetCard 14).filter (J ⊆ ·) := by
      ext T
      simp only [P, mem_bipartiteAbove, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨⟨_, hT14⟩, hJT⟩, hTC⟩ => ⟨⟨hTC, hT14⟩, hJT⟩,
        fun ⟨⟨hTC, hT14⟩, hJT⟩ => ⟨⟨⟨hTC.trans hCU, hT14⟩, hJT⟩, hTC⟩⟩
    rw [heq, card_filter_powersetCard_subset J C 14 hJC (by omega), hC15]
    have hsucc : 15 - J.card = (14 - J.card) + 1 := by omega
    rw [hsucc, Nat.choose_succ_self_right]
  have hP : ∀ T ∈ P, (S.bipartiteBelow (fun C T => T ⊆ C) T).card = r := by
    intro T hT
    obtain ⟨hTU, hJT⟩ := mem_filter.mp hT
    have heq : S.bipartiteBelow (fun C T => T ⊆ C) T = F.filter (T ⊆ ·) := by
      ext C
      simp only [S, mem_bipartiteBelow, mem_filter]
      exact ⟨fun ⟨⟨hCF, _⟩, hTC⟩ => ⟨hCF, hTC⟩,
        fun ⟨hCF, hTC⟩ => ⟨⟨hCF, hJT.trans hTC⟩, hTC⟩⟩
    rw [heq, hr T hTU]
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := P) (r := fun C T => T ⊆ C)
  rw [sum_congr rfl hS, sum_congr rfl hP, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  simpa only [S, P, mul_comm] using h

-- adapted from `OMA.Helpers.incl_excl` in Erdos835.erdos_835.variants.johnson.R2.H3.lean
private theorem incl_excl {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (A : Finset α) :
    (#(F.filter (fun C => Disjoint A C)) : ℤ) =
      ∑ J ∈ A.powerset, (-1 : ℤ) ^ #J * #(F.filter (fun C => J ⊆ C)) := by
  have h1 : ∀ C : Finset α, (∑ J ∈ A.powerset, if J ⊆ C then (-1 : ℤ) ^ #J else 0) =
      if Disjoint A C then 1 else 0 := by
    intro C
    rw [← sum_filter]
    have hpow : A.powerset.filter (fun J => J ⊆ C) = (A ∩ C).powerset := by
      ext J
      rw [mem_filter, mem_powerset, mem_powerset, subset_inter_iff]
    rw [hpow, sum_powerset_neg_one_pow_card]
    by_cases hd : Disjoint A C
    · rw [if_pos (disjoint_iff_inter_eq_empty.mp hd), if_pos hd]
    · rw [if_neg (fun h => hd (disjoint_iff_inter_eq_empty.mpr h)), if_neg hd]
  calc (#(F.filter (fun C => Disjoint A C)) : ℤ)
        = ∑ C ∈ F, (if Disjoint A C then (1 : ℤ) else 0) := by
          rw [sum_boole]
    _ = ∑ C ∈ F, ∑ J ∈ A.powerset, if J ⊆ C then (-1 : ℤ) ^ #J else 0 := by
          apply sum_congr rfl
          intro C _
          rw [h1]
    _ = ∑ J ∈ A.powerset, ∑ C ∈ F, if J ⊆ C then (-1 : ℤ) ^ #J else 0 := sum_comm
    _ = _ := by
          apply sum_congr rfl
          intro J _
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

-- adapted from `OMA.solution` in Erdos835.erdos_835.variants.johnson.R2.H3.lean
theorem OMA.solution : OMA.R_Erdos835_erdos_835_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos835_erdos_835_R1_H2_R1.H1
  dsimp only
  set U := (Finset.univ : Finset (Fin 32)).erase 31
  intro c hproper A hA B hB hAB hc
  let K := U.powersetCard 15
  let F := K.filter (fun C => c C = c A)
  have hFK : F ⊆ K := filter_subset _ _
  have hAF : A ∈ F := mem_filter.mpr ⟨hA, rfl⟩
  have hBF : B ∈ F := mem_filter.mpr ⟨hB, hc.symm⟩
  obtain ⟨hAU, hA15⟩ := mem_powersetCard.mp hA
  have hU : U.card = 31 := by
    change ((univ : Finset (Fin 32)).erase 31).card = 31
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hall : ∀ T ∈ U.powersetCard 14, (K.filter (T ⊆ ·)).card = 17 := by
    intro T hT
    obtain ⟨hTU, hT14⟩ := mem_powersetCard.mp hT
    dsimp only [K]
    rw [card_filter_powersetCard_subset T U 15 hTU (by omega), hU, hT14]
    decide
  have hone : ∀ T ∈ U.powersetCard 14, (F.filter (T ⊆ ·)).card = 1 := by
    intro T hT
    let E := K.filter (T ⊆ ·)
    have hinj : Set.InjOn c ↑E := by
      intro C hC D hD hCD
      obtain ⟨hCK, hTC⟩ := mem_filter.mp (show C ∈ E from hC)
      obtain ⟨hDK, hTD⟩ := mem_filter.mp (show D ∈ E from hD)
      have hC15 := (mem_powersetCard.mp hCK).2
      have hD15 := (mem_powersetCard.mp hDK).2
      have hT14 := (mem_powersetCard.mp hT).2
      by_contra hne
      have hlower := card_le_card (subset_inter_iff.mpr ⟨hTC, hTD⟩)
      have hupper : (C ∩ D).card < 15 := by
        by_contra! h
        exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (by omega)))
      exact hproper C hCK D hDK hne (by omega) hCD
    have himage : E.image c = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn hinj, hall T hT, card_univ, Fintype.card_fin]
    obtain ⟨C, hCE, hcC⟩ := mem_image.mp (show c A ∈ E.image c by rw [himage]; exact mem_univ _)
    have hC := mem_filter.mp hCE
    have heq : F.filter (T ⊆ ·) = {C} := by
      ext D
      simp only [F, mem_filter, mem_singleton]
      refine ⟨fun ⟨⟨hDK, hcD⟩, hTD⟩ => hinj (mem_filter.mpr ⟨hDK, hTD⟩) hCE
        (hcD.trans hcC.symm), ?_⟩
      rintro rfl
      exact ⟨⟨hC.1, hcC⟩, hC.2⟩
    rw [heq, card_singleton]
  -- The numbers of extensions of a proper subset of A differ by a factor of 17.
  have hcmp : ∀ J ∈ A.powerset.erase A,
      (K.filter (J ⊆ ·)).card = 17 * (F.filter (J ⊆ ·)).card := by
    intro J hJ
    obtain ⟨hne, hJA⟩ := mem_erase.mp hJ
    have hlt := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hJA) hne)
    have hJ15 : J.card < 15 := by omega
    have dF := countExtensions U J F hFK hJ15 1 hone
    have dK := countExtensions U J K Subset.rfl hJ15 17 hall
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 15 - J.card by omega)
    rw [dK, mul_left_comm, dF, one_mul]
  have hblock (G : Finset (Finset (Fin 32))) (hGK : G ⊆ K) (hAG : A ∈ G) :
      (G.filter (A ⊆ ·)).card = 1 := by
    suffices G.filter (A ⊆ ·) = {A} by rw [this, card_singleton]
    ext C
    simp only [mem_filter, mem_singleton]
    refine ⟨fun ⟨hCG, hAC⟩ => (eq_of_subset_of_card_le hAC ?_).symm, ?_⟩
    · rw [(mem_powersetCard.mp (hGK hCG)).2, hA15]
    · rintro rfl
      exact ⟨hAG, Subset.rfl⟩
  have hdisj : (K.filter (Disjoint A)).card = 16 := by
    have heq : K.filter (Disjoint A) = (U \ A).powersetCard 15 := by
      ext C
      simp only [K, mem_filter, mem_powersetCard, subset_sdiff]
      exact ⟨fun ⟨⟨hCU, hC15⟩, hd⟩ => ⟨⟨hCU, hd.symm⟩, hC15⟩,
        fun ⟨⟨hCU, hd⟩, hC15⟩ => ⟨⟨hCU, hC15⟩, hd.symm⟩⟩
    rw [heq, card_powersetCard, card_sdiff_of_subset hAU, hU, hA15]
    decide
  have ieF := incl_excl F A
  have ieK := incl_excl K A
  rw [← add_sum_erase _ _ (mem_powerset_self A), hblock F hFK hAF, hA15] at ieF
  rw [← add_sum_erase _ _ (mem_powerset_self A), hblock K Subset.rfl hA, hA15, hdisj] at ieK
  have hsum : ∑ J ∈ A.powerset.erase A, (-1 : ℤ) ^ J.card * ((K.filter (J ⊆ ·)).card : ℤ) =
      17 * ∑ J ∈ A.powerset.erase A, (-1 : ℤ) ^ J.card * ((F.filter (J ⊆ ·)).card : ℤ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro J hJ
    rw [hcmp J hJ]
    push_cast
    ring
  have hodd : (-1 : ℤ) ^ 15 * ((1 : ℕ) : ℤ) = -1 := by decide
  rw [hodd] at ieK ieF
  have hzero : ((F.filter (Disjoint A)).card : ℤ) = 0 := by
    apply mul_left_cancel₀ (show (17 : ℤ) ≠ 0 by decide)
    linear_combination (17 : ℤ) * ieF - ieK - hsum
  have hpos : 0 < (F.filter (Disjoint A)).card :=
    card_pos.mpr ⟨B, mem_filter.mpr ⟨hBF, hAB⟩⟩
  omega
