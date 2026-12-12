import OMAStatements.S_mo_495341
import Mathlib

namespace OMA.Mo495341

open OMA.S_mo_495341

private theorem sections_one_subsingleton (k : Type) [Field k] :
    Subsingleton (GlobalSections k (-1)) := by
  have vanish (s : GlobalSections k (-1)) :
      s.val = (0, 0) := by
    apply Prod.ext
    · apply Polynomial.ext
      intro m
      have h := s.property ((m : ℤ) + 1)
      have hi : ¬ ((m : ℤ) + 1 ≤ 0) := by omega
      have he : ((m : ℤ) + 1 + -1).toNat = m := by omega
      have hn : 0 ≤ (m : ℤ) + 1 + -1 := by omega
      simpa only [hi, hn, if_true, if_false, he, Polynomial.coeff_zero] using h
    · apply Polynomial.ext
      intro m
      have h := s.property (-(m : ℤ))
      have hi : -(m : ℤ) ≤ 0 := by omega
      have he : (-(-(m : ℤ))).toNat = m := by omega
      have hn : ¬ (0 ≤ -(m : ℤ) + -1) := by omega
      simpa only [hi, hn, if_true, if_false, he, Polynomial.coeff_zero] using h.symm
  exact ⟨fun s t => Subtype.ext ((vanish s).trans (vanish t).symm)⟩

end OMA.Mo495341

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495341.main) := by
  rintro ⟨k, hk, h⟩
  letI : Field k := hk
  letI := OMA.Mo495341.sections_one_subsingleton k
  obtain ⟨s, t, hst⟩ := (h (-1)).exists_pair_ne
  exact hst (Subsingleton.elim s t)
