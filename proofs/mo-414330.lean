import OMAStatements.S_mo_414330
open OMA.S_mo_414330

theorem OMA.solution : type_of% @OMA.S_mo_414330.main := by
  intro C inst hadd G d hdd hd cup hzero hcup hdiff x
  refine ⟨fun n a => cup (n - (x : ℤ)) a a + cup (n - (x : ℤ) + 1) a (d a),
    ?_, ?_, ?_, ?_⟩
  · intro n a
    rfl
  · intro n a ha
    have h₁ := hcup (n - (x : ℤ)) n n a a ha ha
    have h₂ := hcup (n - (x : ℤ) + 1) n (n + 1) a (d a) ha (hd n a ha)
    rw [show n + n - (n - (x : ℤ)) = n + (x : ℤ) by omega] at h₁
    rw [show n + (n + 1) - (n - (x : ℤ) + 1) = n + (x : ℤ) by omega] at h₂
    exact (G (n + (x : ℤ))).add_mem h₁ h₂
  · intro n a ha
    simp only [ha, hzero, add_zero]
  · intro n a
    have hstep : n + 1 - (x : ℤ) = n - (x : ℤ) + 1 := by omega
    have hprev : n - (x : ℤ) + 1 - 1 = n - (x : ℤ) := by omega
    simp only [map_add, hdiff, hdd, hzero, add_zero, hstep, hprev]
    have cancel (u v w z : C) :
        (u + v + w + w) + (z + v + u) = z := by
      calc
        _ = z + ((u + u) + (v + v) + (w + w)) := by ac_rfl
        _ = z := by simp only [hadd, add_zero]
    exact cancel _ _ _ _
