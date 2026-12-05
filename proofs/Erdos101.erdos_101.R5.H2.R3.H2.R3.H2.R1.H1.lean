import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1.H1 := by
  classical
  unfold H1
  intro α V F η hV hF hη
  let S := V.product V
  let firstPair (f : Fin 4 → α) : α × α := (f 0, f 1)
  let lastPair (f : Fin 4 → α) : α × α := (f 2, f 3)
  let fiber (p : α × α) := F.filter (fun f => lastPair f = p)
  have hmaps : Set.MapsTo lastPair (F : Set (Fin 4 → α)) (S : Set (α × α)) := by
    intro f hf
    change f ∈ F at hf
    change (f 2, f 3) ∈ V.product V
    exact Finset.mem_product.mpr ⟨hF f hf 2, hF f hf 3⟩
  have hsumNat : F.card = ∑ p ∈ S, (fiber p).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsum : (F.card : ℝ) = ∑ p ∈ S, ((fiber p).card : ℝ) := by
    simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℝ)) hsumNat
  have hSCard : S.card = V.card * V.card := Finset.card_product V V
  have hVNonempty : V.Nonempty := Finset.card_pos.mp hV
  have hS : S.Nonempty := hVNonempty.product hVNonempty
  have haverage :
      (∑ _p ∈ S, η * (V.card : ℝ) ^ 2) ≤ ∑ p ∈ S, ((fiber p).card : ℝ) := by
    calc
      (∑ _p ∈ S, η * (V.card : ℝ) ^ 2) = η * (V.card : ℝ) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul', hSCard, Nat.cast_mul]
        ring
      _ ≤ (F.card : ℝ) := hη
      _ = ∑ p ∈ S, ((fiber p).card : ℝ) := hsum
  obtain ⟨p, hp, hpDense⟩ := Finset.exists_le_of_sum_le hS haverage
  change p ∈ V.product V at hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  let P := (fiber p).image firstPair
  have hP : P.card = (fiber p).card := by
    change ((fiber p).image firstPair).card = (fiber p).card
    apply Finset.card_image_of_injOn
    intro f hf g hg hfg
    change f ∈ F.filter (fun q => lastPair q = p) at hf
    change g ∈ F.filter (fun q => lastPair q = p) at hg
    have hfLast := (Finset.mem_filter.mp hf).2
    have hgLast := (Finset.mem_filter.mp hg).2
    have hLast : lastPair f = lastPair g := hfLast.trans hgLast.symm
    funext i
    fin_cases i
    · exact congrArg Prod.fst hfg
    · exact congrArg Prod.snd hfg
    · exact congrArg Prod.fst hLast
    · exact congrArg Prod.snd hLast
  refine ⟨p.1, ha, p.2, hb, P, ?_, ?_⟩
  · simpa only [hP] using hpDense
  · intro e he
    change e ∈ (fiber p).image firstPair at he
    obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp he
    change f ∈ F.filter (fun q => lastPair q = p) at hf
    obtain ⟨hfF, hfLast⟩ := Finset.mem_filter.mp hf
    exact ⟨f, hfF, congrArg Prod.fst hfLast, congrArg Prod.snd hfLast,
      congrArg Prod.fst heq, congrArg Prod.snd heq⟩
