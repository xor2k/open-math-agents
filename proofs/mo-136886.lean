import OMAStatements.S_mo_136886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  unfold OMA.S_mo_136886.smooth
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (hd.mul_right b), fun p hp hd => h p hp (hd.mul_left a)⟩
  · rintro ⟨h1, h2⟩ p hp hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact h1 p hp h
    · exact h2 p hp h
