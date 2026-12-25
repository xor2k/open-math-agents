import OMAStatements.S_mo_255065
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_255065

lemma gauge_iff (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ f, Gauge a b f) ↔ 0 < a * b := by
  constructor
  · rintro ⟨f, hc, hn, he⟩
    have h1 : f 1 * a = b * f 0 := by simpa using he 0
    have hs : 0 < f 0 * f 1 := by
      by_contra hneg
      have h0 : (0 : ℝ) ∈ Set.uIcc (f 0) (f 1) := by
        rw [Set.mem_uIcc]
        rcases le_total (f 0) 0 with h | h <;> rcases le_total (f 1) 0 with h' | h'
        · exact absurd (mul_pos_of_neg_of_neg (lt_of_le_of_ne h (hn 0))
            (lt_of_le_of_ne h' (hn 1))) hneg
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h', h⟩
        · exact absurd (mul_pos (lt_of_le_of_ne h (hn 0).symm)
            (lt_of_le_of_ne h' (hn 1).symm)) hneg
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (hc.continuousOn) h0
      exact hn t ht
    have h2 : (f 0 * f 1) * (a * b) = (b * f 0) ^ 2 := by
      linear_combination (f 0 * b) * h1
    have h3 : 0 < (b * f 0) ^ 2 := by
      have := mul_ne_zero hb (hn 0)
      positivity
    rw [← h2] at h3
    exact (mul_pos_iff_of_pos_left hs).1 h3
  · intro h
    have hr : 0 < b / a := by
      have : b / a = (a * b) / a ^ 2 := by field_simp
      rw [this]; positivity
    refine ⟨fun t => (b / a) ^ t, Real.continuous_const_rpow hr.ne',
      fun t => (Real.rpow_pos_of_pos hr t).ne', fun t => ?_⟩
    simp only [Real.rpow_add hr, Real.rpow_one]
    field_simp

lemma triv (a : ℝ) (ha : 0 < a) : ∃ h : Total 1 ≃ₜ Total a,
      ∀ t v : ℝ, h (Quot.mk _ (t, v)) = Quot.mk _ (t, a ^ t * v) := by
  have hc : Continuous fun t : ℝ => a ^ t := Real.continuous_const_rpow ha.ne'
  let F : Total 1 → Total a := Quot.lift (fun p => Quot.mk _ (p.1, a ^ p.1 * p.2)) (by
    rintro ⟨t, v⟩ ⟨s, w⟩ ⟨n, h1, h2⟩
    simp only [one_zpow, one_mul] at h1 h2
    subst h1 h2
    refine Quot.sound ⟨n, rfl, ?_⟩
    simp only [Real.rpow_add ha, Real.rpow_intCast]
    ring)
  let G : Total a → Total 1 := Quot.lift (fun p => Quot.mk _ (p.1, a ^ (-p.1) * p.2)) (by
    rintro ⟨t, v⟩ ⟨s, w⟩ ⟨n, h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    refine Quot.sound ⟨n, rfl, ?_⟩
    have : a ^ n ≠ 0 := (zpow_pos ha n).ne'
    simp only [neg_add, Real.rpow_add ha, Real.rpow_neg ha.le (n : ℝ), Real.rpow_intCast, one_zpow]
    field_simp)
  refine ⟨⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩, fun t v => rfl⟩
  · rintro ⟨t, v⟩
    change Quot.mk _ (t, a ^ (-t) * (a ^ t * v)) = Quot.mk _ (t, v)
    rw [← mul_assoc, ← Real.rpow_add ha]; simp
  · rintro ⟨t, v⟩
    change Quot.mk _ (t, a ^ t * (a ^ (-t) * v)) = Quot.mk _ (t, v)
    rw [← mul_assoc, ← Real.rpow_add ha]; simp
  · exact continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk ((hc.comp continuous_fst).mul continuous_snd)))
  · exact continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk ((hc.comp continuous_fst.neg).mul continuous_snd)))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_255065.main := by
  refine ⟨OMA_Helpers.gauge_iff, ?_, OMA_Helpers.triv, ?_⟩
  · intro a b
    constructor
    · rintro ⟨g, hg, h⟩
      exact mul_left_cancel₀ hg (h.trans (mul_comm b g))
    · rintro rfl
      exact ⟨1, one_ne_zero, by ring⟩
  · intro G X V _ _ _ _ _ χ h _ hh hχ
    refine ⟨⟨fun p => (p.1, Real.exp (h p.1) • p.2), fun p => (p.1, Real.exp (-h p.1) • p.2),
      ?_, ?_⟩, fun x v => rfl, fun g x v => ?_⟩
    · rintro ⟨x, v⟩
      simp [smul_smul, ← Real.exp_add]
    · rintro ⟨x, v⟩
      simp [smul_smul, ← Real.exp_add]
    · change (g • x, Real.exp (h (g • x)) • v) = (g • x, χ g • Real.exp (h x) • v)
      rw [hh, Real.exp_add, Real.exp_log (hχ g), smul_smul, mul_comm]
