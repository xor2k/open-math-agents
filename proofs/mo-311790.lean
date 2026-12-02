import OMAStatements.S_mo_311790

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  constructor
  · intro hp k hk v hv i
    let : Fact n.Prime := ⟨hp⟩
    have hmultiple (m : ℕ) : v ((m : ZMod n) * k) = v 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        simpa only [Nat.cast_succ, add_mul, one_mul] using
          (hv ((m : ZMod n) * k)).trans ih
    simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hk] using
      hmultiple (i / k).val
  · intro h
    refine Nat.prime_def_lt'.2 ⟨hn, ?_⟩
    intro d hd hdn hdvd
    let reduce : ZMod n →+* ZMod d := ZMod.castHom hdvd _
    have hstep : (d : ZMod n) ≠ 0 := by
      intro hz
      exact (Nat.not_le_of_lt hdn)
        (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d n).1 hz))
    have hreduce : reduce (d : ZMod n) = 0 := by
      rw [map_natCast, ZMod.natCast_self]
    have hone : (1 : ZMod d) ≠ 0 := by
      exact mt ZMod.one_eq_zero_iff.mp (by omega)
    let v (i : ZMod n) : ℝ := if reduce i = 0 then 0 else 1
    have hv (i : ZMod n) : v (i + (d : ZMod n)) = v i := by
      simp only [v, map_add, hreduce, add_zero]
    have hvone := h (d : ZMod n) hstep v hv 1
    simp [v, hone] at hvone
