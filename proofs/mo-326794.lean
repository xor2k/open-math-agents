import OMAStatements.S_mo_326794
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326794.main := by
  intro p hp K _ _ ⟨f, hf⟩
  have hsub : ∀ x : {x : K // x ^ p = 1}, x = ⟨1, one_pow p⟩ := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    have h : (x - 1) ^ p = 0 := by rw [sub_pow_char, hx, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp h)
  have hg : Function.Injective (fun a => (f a).2) := by
    intro a b hab
    apply hf
    exact Prod.ext (by rw [hsub (f a).1, hsub (f b).1]) hab
  have h1 := Fintype.card_le_of_injective _ hg
  simp at h1
  have := hp.out.two_le
  nlinarith
