import OMAStatements.S_mo_323413

theorem OMA.solution : type_of% @OMA.S_mo_323413.main := by
  intro n m hn hm
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  have he (a b : ℕ) :
      ((m * a : ℕ) : ZMod (n * m)) = ((m * b : ℕ) : ZMod (n * m)) ↔
      (a : ZMod n) = (b : ZMod n) := by
    rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.ModEq, Nat.mul_comm n m, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact ⟨Nat.eq_of_mul_eq_mul_left hm, congrArg (m * ·)⟩
  let f : ZMod n → ZMod (n * m) := fun x => ↑(m * x.val)
  have hf (k : ℕ) : f k = ↑(m * k) :=
    (he _ _).mpr (ZMod.natCast_zmod_val _)
  let i : ZMod n →+ ZMod (n * m) :=
    { toFun := f
      map_zero' := by simpa using hf 0
      map_add' := by
        intro x y
        change ((m * (x + y).val : ℕ) : ZMod (n * m)) = ↑(m * x.val) + ↑(m * y.val)
        rw [← Nat.cast_add, ← Nat.mul_add, he, Nat.cast_add]
        simp only [ZMod.natCast_zmod_val] }
  have hi (k : ℕ) : i k = ↑(m * k) := hf k
  refine ⟨i, hi, ?_, ?_, ?_⟩
  · intro x y h
    simpa only [ZMod.natCast_zmod_val] using (he x.val y.val).mp h
  · intro x
    exact ⟨↑x.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      change ZMod.castHom (dvd_mul_left m n) (ZMod m) (i y) = 0
      rw [← ZMod.natCast_zmod_val y, hi, map_natCast, Nat.cast_mul,
        ZMod.natCast_self, zero_mul]
    · intro h
      change ZMod.castHom (dvd_mul_left m n) (ZMod m) x = 0 at h
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨↑k, by rw [hi, ← hk, ZMod.natCast_zmod_val]⟩
