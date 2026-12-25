import OMAStatements.S_mo_285042

theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  intro K field i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _
    j δ edge ev E W d q P Q inject cop pure boundary high quot start step abut exactness
  obtain ⟨a, b, bez⟩ := cop
  have low (v : V) : P • v = 0 := inject (by rw [map_smul, map_zero, pure])
  have fix (v : V) : b • (Q • v) = v := by
    have h := congrArg (fun t : Polynomial K => t • v) bez
    change (a * P + b * Q) • v = (1 : Polynomial K) • v at h
    rwa [add_smul, mul_smul, mul_smul, low, smul_zero, zero_add, one_smul] at h
  have diff : ∀ n < i, d n = 0 := by
    intro n hn
    have kill (y : D n) : Q • y = 0 := by
      obtain ⟨x, rfl⟩ := quot n hn y
      have hx : Q • x = 0 := Subtype.ext (high n hn x.val)
      rw [← map_smul, hx, map_zero]
    apply LinearMap.ext
    intro x
    have hx : b • (Q • x) = x := Subtype.ext (fix x.val)
    calc
      d n x = d n (b • (Q • x)) := congrArg (d n) hx.symm
      _ = 0 := by rw [map_smul, map_smul, kill, smul_zero]
  have survive (v : V) : ∀ n ≤ i, v ∈ E n := by
    intro n hn
    induction n with
    | zero => rw [start]; exact Submodule.mem_top
    | succ n ih =>
      exact (step n hn v).mpr ⟨ih (Nat.le_of_succ_le hn), by rw [diff n hn]; rfl⟩
  have onto : Function.Surjective edge := fun v => (abut v).mp (survive v i le_rfl)
  refine ⟨diff, onto, ?_⟩
  intro v
  obtain ⟨y, rfl⟩ := onto v
  have h : δ (b • (Q • y)) = 0 := by rw [map_smul, map_smul, boundary, smul_zero]
  obtain ⟨x, hx⟩ := (exactness _).mp h
  exact ⟨x, by rw [LinearMap.comp_apply, hx, map_smul, map_smul, fix]⟩
