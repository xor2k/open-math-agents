import OMAStatements.S_mo_466032

namespace OMA.S_mo_466032.Helper
open OMA.S_mo_466032

lemma e1 : (1 : G) + 1 = 0 := by decide
lemma e01 : ((0 : G) = 1) ↔ False := by decide
lemma e10 : ((1 : G) = 0) ↔ False := by decide
lemma cases2 : ∀ a : G, a = 0 ∨ a = 1 := by decide

lemma hh : halfPeriod + halfPeriod = 0 := by
  unfold halfPeriod
  rw [← AddCircle.coe_add]; norm_num

lemma half_ne : halfPeriod ≠ 0 := by
  intro h
  unfold halfPeriod at h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  simp at hn
  have : (n : ℝ) * 2 = 1 := by rw [hn]; norm_num
  have : n * 2 = 1 := by exact_mod_cast this
  omega

lemma cocyc : IsThreeCocycle generator := by
  intro a b c d
  rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;>
    rcases cases2 c with rfl | rfl <;> rcases cases2 d with rfl | rfl <;>
    simp only [generator, e1, e01, e10, add_zero, zero_add, if_true, if_false,
        and_false, false_and, and_self, sub_zero, sub_self, hh, neg_add_cancel, zero_sub]

lemma noncob : ¬ ∃ f : G → G → Coeff, BorelTwo f ∧
    ∀ a b c, generator a b c = deltaTwo f a b c := by
  rintro ⟨f, -, hf⟩
  have h1 := hf 1 1 1
  have h2 := hf 1 0 1
  simp only [generator, deltaTwo, e1, e01, e10, add_zero, zero_add, if_true, if_false,
        and_false, false_and, and_self] at h1 h2
  apply half_ne
  rw [h1]
  linear_combination (norm := abel) h2

lemma gen (w : G → G → G → Coeff) (hw : IsThreeCocycle w) :
    ∃ (n : ℤ) (f : G → G → Coeff), BorelTwo f ∧
      ∀ a b c, w a b c = n • generator a b c + deltaTwo f a b c := by
    have h0000 := hw 0 0 0 0
    have h0010 := hw 0 0 1 0
    have h0011 := hw 0 0 1 1
    have h1100 := hw 1 1 0 0
    have h1101 := hw 1 1 0 1
    have h1111 := hw 1 1 1 1
    simp only [add_zero, zero_add, e1] at h0000 h0010 h0011 h1100 h1101 h1111
    have T7 : (w 1 1 1 + w 0 0 1 - w 1 1 0) + (w 1 1 1 + w 0 0 1 - w 1 1 0) = 0 := by
      linear_combination (norm := abel) h0000 + h0011 - h1101 + h1111
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : Coeff) = w 1 1 1 + w 0 0 1 - w 1 1 0 :=
      QuotientAddGroup.mk_surjective _
    have h2 : ((2 * t : ℝ) : Coeff) = 0 := by
      rw [show 2 * t = t + t by ring, AddCircle.coe_add, ht]; exact T7
    rw [AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨k, hk⟩ := h2
    have hkI : k • halfPeriod = w 1 1 1 + w 0 0 1 - w 1 1 0 := by
      rw [halfPeriod, ← AddCircle.coe_zsmul, ← ht]
      congr 1
      simp at hk ⊢
      linarith
    refine ⟨k, fun a b => if a = 0 then (if b = 0 then 0 else w 0 0 1) else
      (if b = 0 then w 1 1 0 else 0), measurable_of_finite _, ?_⟩
    intro a b c
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;>
      rcases cases2 c with rfl | rfl <;>
      simp only [generator, deltaTwo, e1, hkI, e01, e10, add_zero, zero_add, if_true, if_false,
        and_false, false_and, and_self, smul_zero]
    · linear_combination (norm := abel) h0000
    · abel
    · linear_combination (norm := abel) h0010
    · linear_combination (norm := abel) h0000 + h0011
    · linear_combination (norm := abel) h0000 + h1100
    · linear_combination (norm := abel) h1101
    · abel
    · abel

end OMA.S_mo_466032.Helper

theorem OMA.solution : type_of% @OMA.S_mo_466032.main :=
  ⟨measurable_of_finite _, OMA.S_mo_466032.Helper.cocyc, OMA.S_mo_466032.Helper.noncob,
    fun w _ hw => OMA.S_mo_466032.Helper.gen w hw⟩
