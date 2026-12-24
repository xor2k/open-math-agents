import OMAStatements.S_mo_39007
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_39007.main := by
  intro K _ d
  constructor
  · rintro ⟨⟨a, b⟩, ha0, ha⟩ ⟨⟨a', b'⟩, hb0, hb⟩ h
    dsimp only at ha0 ha hb0 hb
    have key : ∀ j i, a j i = a' j i := by
      intro j i
      by_cases h1 : i < 0
      · rw [(ha0 j i h1).1, (hb0 j i h1).1]
      · by_cases h2 : i + 2 * (j : ℤ) ≤ d
        · exact congrFun h ⟨(j, i), not_lt.mp h1, h2⟩
        · rw [ha, hb, (ha0 j _ (by omega)).2, (hb0 j _ (by omega)).2]
    have key2 : ∀ j i, b j i = b' j i := by
      intro j i
      have e : d - 2 * (j : ℤ) - (d - 2 * (j : ℤ) - i) = i := by ring
      have h1 := ha j (d - 2 * (j : ℤ) - i)
      have h2 := hb j (d - 2 * (j : ℤ) - i)
      rw [e] at h1 h2
      rw [← h1, ← h2, key]
    have e1 : a = a' := funext fun j => funext fun i => key j i
    have e2 : b = b' := funext fun j => funext fun i => key2 j i
    subst e1 e2
    rfl
  · intro f
    let g : OMA.S_mo_39007.Chart K := fun j i =>
      if h : 0 ≤ i ∧ i + 2 * (j : ℤ) ≤ d then f ⟨(j, i), h⟩ else 0
    refine ⟨⟨(g, fun j i => g j (d - 2 * (j : ℤ) - i)), ?_, ?_⟩, ?_⟩
    · intro j i hi
      exact ⟨dif_neg (by omega), dif_neg (by omega)⟩
    · intro j i
      have e : d - 2 * (j : ℤ) - (d - 2 * (j : ℤ) - i) = i := by ring
      change g j i = g j (d - 2 * (j : ℤ) - (d - 2 * (j : ℤ) - i))
      rw [e]
    · funext t
      exact dif_pos t.2
