import OMAStatements.S_mo_225392

open OMA.S_mo_225392

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · apply Set.ext
    intro m
    change ((m.det = 1 ∧ m 1 0 = 0) ∧ (m.det = 1 ∧ m 0 1 = 0)) ↔
      (m.det = 1 ∧ m 1 0 = 0 ∧ m 0 1 = 0)
    constructor
    · rintro ⟨⟨hd, h10⟩, ⟨_, h01⟩⟩
      exact ⟨hd, h10, h01⟩
    · rintro ⟨hd, h10, h01⟩
      exact ⟨⟨hd, h10⟩, ⟨hd, h01⟩⟩
  · intro h
    let m : Mat := !![1, 1; 0, 1]
    have hm : m ∈ upper := by
      change m.det = 1 ∧ m 1 0 = 0
      refine ⟨?_, rfl⟩
      calc
        m.det = (1 : ℚ) * 1 - 1 * 0 := Matrix.det_fin_two m
        _ = 1 := by norm_num
    have hl := hm
    rw [h] at hl
    change m.det = 1 ∧ m 0 1 = 0 at hl
    have h01 : (1 : ℚ) = 0 := hl.2
    exact one_ne_zero h01
  · intro t ht
    let d : Mat := !![t, 0; 0, t⁻¹]
    have hd : d.det = 1 := by
      calc
        d.det = t * t⁻¹ - 0 * 0 := Matrix.det_fin_two d
        _ = 1 := by simp [mul_inv_cancel₀ ht]
    change (d.det = 1 ∧ d 1 0 = 0) ∧ (d.det = 1 ∧ d 0 1 = 0)
    exact ⟨⟨hd, rfl⟩, ⟨hd, rfl⟩⟩
