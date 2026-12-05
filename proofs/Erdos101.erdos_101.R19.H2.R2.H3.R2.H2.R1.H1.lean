import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1.H1 := by
  classical
  intro T L hL
  have existsPair (l : {l : ℝ × ℝ // l ∈ L}) :
      ∃ e : (ℝ × ℝ) × (ℝ × ℝ),
        e ∈ T ×ˢ T ∧
        e.1.1 < e.2.1 ∧
        (T.filter (fun r => r.1 = e.1.1)).card = 3 ∧
        (T.filter (fun r => r.1 = e.2.1)).card = 3 ∧
        e.1.2 = l.val.1 * e.1.1 + l.val.2 ∧
        e.2.2 = l.val.1 * e.2.1 + l.val.2 := by
    obtain ⟨p, hp, q, hq, hpq⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_succ_le (hL l.val l.property).2)
    obtain ⟨hpT, hpLine, hpCol⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqT, hqLine, hqCol⟩ := Finset.mem_filter.mp hq
    have hne : p.1 ≠ q.1 := by
      intro hx
      apply hpq
      apply Prod.ext hx
      rw [hpLine, hqLine, hx]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(p, q), Finset.mem_product.mpr ⟨hpT, hqT⟩, hlt,
        hpCol, hqCol, hpLine, hqLine⟩
    · exact ⟨(q, p), Finset.mem_product.mpr ⟨hqT, hpT⟩, hgt,
        hqCol, hpCol, hqLine, hpLine⟩
  choose f hf using existsPair
  have hf_injective : Function.Injective f := by
    intro l₁ l₂ he
    obtain ⟨_, hlt, _, _, hp₁, hq₁⟩ := hf l₁
    have h₂ := hf l₂
    rw [← he] at h₂
    obtain ⟨_, _, _, _, hp₂, hq₂⟩ := h₂
    have hprod :
        (l₁.val.1 - l₂.val.1) * ((f l₁).2.1 - (f l₁).1.1) = 0 := by
      linear_combination hp₁ - hp₂ - hq₁ + hq₂
    have hdx : (f l₁).2.1 - (f l₁).1.1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr hlt)
    have hslope : l₁.val.1 = l₂.val.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hdx)
    have hintercept : l₁.val.2 = l₂.val.2 := by
      rw [hslope] at hp₁
      exact add_left_cancel (hp₁.symm.trans hp₂)
    exact Subtype.ext (Prod.ext hslope hintercept)
  refine ⟨L.attach.image f, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
    exact (hf l).1
  · simpa only [Finset.card_image_of_injective L.attach hf_injective, Finset.card_attach]
      using (le_rfl : L.card ≤ L.card)
  · intro e he
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, hlt, hpCol, hqCol, hp, hq⟩ := hf l
    exact ⟨hlt, hpCol, hqCol, l.val.1, l.val.2, hp, hq, (hL l.val l.property).1⟩
