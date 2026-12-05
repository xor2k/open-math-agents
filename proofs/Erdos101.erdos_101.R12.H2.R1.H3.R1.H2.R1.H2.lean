import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro α β k c B Q hQ hB
  obtain ⟨p₀, hp₀⟩ := hQ
  have hcolors (p : β) (hp : p ∈ Q) : ((B p).image c).card = 4 :=
    (Finset.card_image_of_injOn (hB p hp).2).trans (hB p hp).1
  let tuple (p : β) (hp : p ∈ Q) : Fin 4 ↪o Fin k :=
    ((B p).image c).orderEmbOfFin (hcolors p hp)
  let label (p : β) : Fin 4 → Fin k :=
    if hp : p ∈ Q then ⇑(tuple p hp) else ⇑(tuple p₀ hp₀)
  have label_on (p : β) (hp : p ∈ Q) : label p = ⇑(tuple p hp) := by
    simp only [label, dif_pos hp]
  let S := Q.image label
  let fiber (s : Fin 4 → Fin k) := Q.filter (fun p => label p = s)
  have hS : S.Nonempty := ⟨label p₀, Finset.mem_image_of_mem label hp₀⟩
  obtain ⟨s, hs, hmax⟩ :=
    Finset.exists_max_image S (fun t => (fiber t).card) hS
  have hS_card : S.card ≤ k ^ 4 := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ S
  have hbound : Q.card ≤ k ^ 4 * (fiber s).card := calc
    Q.card = S.sum (fun t => (fiber t).card) :=
      Finset.card_eq_sum_card_image label Q
    _ ≤ S.sum (fun _ => (fiber s).card) := Finset.sum_le_sum hmax
    _ = S.card * (fiber s).card := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ k ^ 4 * (fiber s).card := Nat.mul_le_mul_right _ hS_card
  refine ⟨s, fiber s, ?_, Finset.filter_subset (fun p => label p = s) Q, ?_, ?_⟩
  · change s ∈ Q.image label at hs
    obtain ⟨p, hp, hps⟩ := Finset.mem_image.mp hs
    rw [← hps, label_on p hp]
    exact (tuple p hp).strictMono
  · exact_mod_cast hbound
  · intro p hp i
    change p ∈ Q.filter (fun q => label q = s) at hp
    obtain ⟨hpQ, hps⟩ := Finset.mem_filter.mp hp
    have hm : s i ∈ (B p).image c := by
      rw [← hps, label_on p hpQ]
      exact Finset.orderEmbOfFin_mem ((B p).image c) (hcolors p hpQ) i
    exact Finset.mem_image.mp hm
