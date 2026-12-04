import OMAStatements.S_mo_357167
open OMA.S_mo_357167

theorem OMA.solution : type_of% @OMA.S_mo_357167.main := by
  intro R _ d A hdd hLeibniz
  let D : R → R := fun x => d x + A * x
  change (∀ x, D (D x) = (d A + A * A) * x) ∧
    ((∀ x, D (D x) = 0) ↔ d A + A * A = 0)
  have hD (x : R) : D (D x) = (d A + A * A) * x := by
    change d (d x + A * x) + A * (d x + A * x) = (d A + A * A) * x
    rw [map_add, hdd x, hLeibniz x, zero_add]
    noncomm_ring
  refine ⟨hD, ⟨?_, ?_⟩⟩
  · intro h
    simpa only [mul_one] using (hD 1).symm.trans (h 1)
  · intro h x
    rw [hD x, h, zero_mul]
