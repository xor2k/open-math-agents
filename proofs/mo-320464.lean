import OMAStatements.S_mo_320464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  have hd : (Polynomial.X - Polynomial.C x) ∣ p := Polynomial.dvd_iff_isRoot.mpr hx.2
  obtain ⟨q, hq⟩ := hd
  have hu : IsUnit (Polynomial.X - Polynomial.C x) ∨ IsUnit q := hp.isUnit_or_isUnit hq
  rcases hu with hu | hu
  · exact absurd hu (Polynomial.X_sub_C_ne_zero x |> fun _ => Polynomial.not_isUnit_X_sub_C x)
  · have h2 := hy.2
    rw [hq, Polynomial.eval_mul] at h2
    have hqu : IsUnit (q.eval y) := hu.map (Polynomial.evalRingHom y)
    simp at h2
    rcases h2 with h2 | h2
    · linarith
    · exact absurd h2 hqu.ne_zero
