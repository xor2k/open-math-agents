import OMAStatements.S_mo_118664

open Finset
open OMA.S_mo_118664

namespace OMA.Mo118664

private lemma cycleCoord_eq {r : ℕ} (σ : Equiv.Perm (Fin r))
    (T : Finset (Fin (r - 1))) : cyclePowerSumCoord σ T = fixedWords σ T := by
  classical
  unfold cyclePowerSumCoord fixedWords
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨fun i => (h i (σ i) ⟨1, by simp⟩).symm, hc⟩
  · rintro ⟨h, hc⟩
    refine ⟨?_, hc⟩
    rintro i j ⟨n, hn⟩
    rw [← hn]
    symm
    refine zpow_induction_left (g := σ) (P := fun τ => w (τ i) = w i) ?_ ?_ ?_ n
    · rfl
    · intro τ hτ
      exact (h (τ i)).trans hτ
    · intro τ hτ
      exact (show w (σ⁻¹ (τ i)) = w (τ i) by simpa using (h (σ⁻¹ (τ i))).symm).trans hτ

private lemma interval_sign {α : Type} [DecidableEq α] {U T : Finset α}
    (h : U ⊆ T) :
    (∑ D ∈ Icc U T, (-1 : ℂ) ^ (D \ U).card) = if U = T then 1 else 0 := by
  classical
  calc
    _ = ∑ V ∈ (T \ U).powerset, (-1 : ℂ) ^ V.card := by
      refine sum_bij' (fun D _ => D \ U) (fun V _ => V ∪ U) ?_ ?_ ?_ ?_ ?_
      · intro D hD
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_Icc.mp hD).2 Subset.rfl)
      · intro V hV
        exact mem_Icc.mpr ⟨subset_union_right, union_subset ((mem_powerset.mp hV).trans sdiff_subset) h⟩
      · intro D hD
        exact sdiff_union_of_subset (mem_Icc.mp hD).1
      · intro V hV
        apply union_sdiff_cancel_right
        exact disjoint_of_subset_left (mem_powerset.mp hV) disjoint_sdiff_self_left
      · intros
        rfl
    _ = _ := by
      have he : T \ U = ∅ ↔ U = T := by
        rw [sdiff_eq_empty_iff_subset]
        exact ⟨fun h' => Subset.antisymm h h', fun e => e ▸ Subset.rfl⟩
      have hs := congrArg (fun z : ℤ => (z : ℂ))
        (sum_powerset_neg_one_pow_card (x := T \ U))
      by_cases hh : U = T
      · simp [hh]
      · simpa [he, hh] using hs

private lemma expand {α : Type} [DecidableEq α] (f : Finset α → ℂ) (T : Finset α) :
    (∑ D ∈ T.powerset, ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * f U) = f T := by
  classical
  calc
    _ = ∑ U ∈ T.powerset, ∑ D ∈ Icc U T, (-1 : ℂ) ^ (D \ U).card * f U := by
      apply sum_comm'
      intro D U
      simp only [mem_powerset, mem_Icc]
      exact ⟨fun ⟨hd, hu⟩ => ⟨⟨hu, hd⟩, hu.trans hd⟩, fun ⟨⟨hu, hd⟩, _⟩ => ⟨hd, hu⟩⟩
    _ = f T := by
      rw [sum_eq_single T]
      · rw [← sum_mul, interval_sign (Subset.rfl : T ⊆ T)]
        simp
      · intro U hU hne
        rw [← sum_mul, interval_sign (mem_powerset.mp hU)]
        simp [hne]
      · simp

private lemma fundamental_sum {α : Type} [Fintype α] [DecidableEq α]
    (c : Finset α → ℂ) (T : Finset α) :
    (∑ D, c D * fundamental D T) = ∑ D ∈ T.powerset, c D := by
  classical
  simp only [fundamental, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext D
  simp

private lemma powerset_sum_injective {α : Type} [DecidableEq α] {c d : Finset α → ℂ}
    (h : ∀ T : Finset α, (∑ U ∈ T.powerset, c U) = ∑ U ∈ T.powerset, d U) : c = d := by
  classical
  funext T
  induction T using (measure (fun S : Finset α => S.card)).wf.induction with
  | h T ih =>
    have hT : T ∈ T.powerset := mem_powerset.mpr Subset.rfl
    have hc := sum_erase_add _ c hT
    have hd := sum_erase_add _ d hT
    have he : (∑ U ∈ T.powerset.erase T, c U) = ∑ U ∈ T.powerset.erase T, d U := by
      apply sum_congr rfl
      intro U hU
      obtain ⟨hne, hsub⟩ := mem_erase.mp hU
      exact ih U (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub, hne⟩))
    have ht := h T
    rw [← hc, ← hd, he] at ht
    exact add_left_cancel ht

private lemma coefficient_eq {r : ℕ} (χ ψ : Equiv.Perm (Fin r) → ℂ)
    (D : Finset (Fin (r - 1))) :
    coefficient χ ψ D =
      ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * characteristic (χ * ψ) U := by
  classical
  simp only [coefficient, characteristic, cycleCoord_eq, Pi.mul_apply]
  simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro U _
  ring

private lemma degree_zero :
    characteristic (r := 0) ((fun _ => 1) * (fun _ => 1)) ∅ = 1 ∧
    coefficient (r := 0) (fun _ => 1) (fun _ => 1) ∅ = 1 := by
  classical
  have hw (w : Fin 0 → Fin 0) : multiplicity w = multiplicity (cutWord ∅) :=
    congrArg multiplicity (Subsingleton.elim _ _)
  simp [characteristic, coefficient, cycleCoord_eq, fixedWords, hw]

end OMA.Mo118664

open OMA.Mo118664 in
theorem OMA.solution : type_of% @OMA.S_mo_118664.main := by
  classical
  refine ⟨?_, degree_zero⟩
  intro r χ ψ
  have hexp (T : Finset (Fin (r - 1))) :
      characteristic (χ * ψ) T = ∑ D, coefficient χ ψ D * fundamental D T := by
    rw [fundamental_sum]
    simp_rw [coefficient_eq]
    exact (expand _ T).symm
  refine ⟨hexp, ?_⟩
  intro c hc
  apply powerset_sum_injective
  intro T
  simpa only [fundamental_sum] using (hc T).symm.trans (hexp T)
