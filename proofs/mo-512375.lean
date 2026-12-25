import OMAStatements.S_mo_512375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_512375.main := by
  intro C D q models iso cover inv one two a b c
  constructor
  · rintro ⟨d, hd, hcd⟩
    rw [Finset.mem_filter] at hd
    obtain ⟨_, h1, h2⟩ := hd
    obtain ⟨ha, hb⟩ := inv c d hcd
    rw [one] at h1
    rw [two] at h2
    have ha' : D.a d = a := by linarith
    rw [ha'] at h2
    refine ⟨by rw [ha, ha'], ?_⟩
    rw [hb]; linarith
  · rintro ⟨ha, hb⟩
    obtain ⟨d, hd, hcd⟩ := cover c
    obtain ⟨ha2, hb2⟩ := inv c d hcd
    refine ⟨d, ?_, hcd⟩
    rw [Finset.mem_filter]
    refine ⟨hd, ?_, ?_⟩
    · rw [one, ← ha2, ha]
    · rw [two, ← ha2, ← hb2, ha, hb]
