import OMAStatements.S_mo_232230
import Mathlib

/- Local obstruction to point modifications on a surface. If a scalar divides powers of both parameters forming a regular sequence in a domain, it is a unit. Here regularity is imposed directly on the two powers. This treats rank one and does not construct higher dimensional shtukas. -/
theorem OMA.solution : type_of% @OMA.S_mo_232230.main := by
  intro R _ _ x y a hx reg hax hay
  obtain ⟨b, hb⟩ := hax
  obtain ⟨c, hc⟩ := hay
  obtain ⟨d, hd⟩ := reg b ⟨c, by rw [hb, hc]; ring⟩
  have h : a * d = 1 := mul_left_cancel₀ hx (by
    calc
      x * (a * d) = a * (x * d) := by ring
      _ = x * 1 := by rw [← hd, ← hb, mul_one])
  exact ⟨⟨a, d, h, (mul_comm d a).trans h⟩, rfl⟩
