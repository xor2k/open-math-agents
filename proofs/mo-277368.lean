import OMAStatements.S_mo_277368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277368.main := by
  intro C _ T t s x y hx hy hne
  refine ⟨fun n => x + n • y, ?_, ?_⟩
  · intro n m h
    have h' : n • y = m • y := add_left_cancel h
    have ht : n * t y = m * t y := by simpa using congrArg t h'
    have hs : n * s y = m * s y := by simpa using congrArg s h'
    by_contra hnm
    have h1 : t y = 0 := by
      by_contra h0
      exact hnm (mul_right_cancel₀ h0 ht)
    have h2 : s y = 0 := by
      by_contra h0
      exact hnm (mul_right_cancel₀ h0 hs)
    exact hne (by rw [h1, h2]; ring)
  · intro n
    refine ⟨T.add_mem hx (T.zsmul_mem hy n), ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : t x + n * t y = 0 := by simpa using h1
    have h2' : s x + n * s y = 0 := by simpa using h2
    exact hne (by linear_combination s y * h1' - t y * h2')
