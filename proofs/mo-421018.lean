import OMAStatements.S_mo_421018

open OMA.S_mo_421018

theorem OMA.solution : type_of% @OMA.S_mo_421018.main := by
  intro 𝕜 E _ _ _ H1 H2 h21 A B A2 hB hA2 hsym hsur v hv
  obtain ⟨vstar, hvstar⟩ := hv
  obtain ⟨w, hw⟩ := hsur vstar
  have hw' : A (B w) = vstar := (hA2 w).symm.trans hw
  have hinner (z : E) : inner 𝕜 v z = inner 𝕜 (B w : E) z := by
    obtain ⟨u, rfl⟩ := hsur z
    calc
      inner 𝕜 v (A2 u) = inner 𝕜 vstar (A ⟨u, h21 u.property⟩) := hvstar u
      _ = inner 𝕜 (A (B w)) (B u : E) := by rw [hw', hB u]
      _ = inner 𝕜 (B w : E) (A2 u) := by rw [hsym, ← hA2 u]
  have hzero : inner 𝕜 (v - (B w : E)) (v - (B w : E)) = 0 := by
    rw [inner_sub_left, hinner, sub_self]
  have heq : v = (B w : E) := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  rw [heq]
  exact (B w).property
