import OMAStatements.S_mo_456203
import Mathlib.SetTheory.Cardinal.NatCard

private theorem option_equiv_unit_circle (F : Type*) [Field F] (h₂ : (2 : F) ≠ 0)
    (h : ¬ IsSquare (-1 : F)) :
    Nonempty (Option F ≃ {ab : F × F // ab.1 ^ 2 + ab.2 ^ 2 = 1}) := by
  classical
  have denom (t : F) : 1 + t ^ 2 ≠ 0 := by
    intro ht
    apply h
    exact ⟨t, by linear_combination -ht⟩
  let u (t : F) := 2 / (1 + t ^ 2)
  have hu (t : F) : u t * (1 + t ^ 2) = 2 := div_mul_cancel₀ _ (denom t)
  have hu0 (t : F) : u t ≠ 0 := div_ne_zero h₂ (denom t)
  -- A line of slope `t` through `(-1, 0)` meets the circle again at
  -- `(u t - 1, t * u t)`, where `u t = 2 / (1 + t ^ 2)`.
  let point : Option F → {ab : F × F // ab.1 ^ 2 + ab.2 ^ 2 = 1}
    | none => ⟨(-1, 0), by simp⟩
    | some t => ⟨(u t - 1, t * u t), by
        change (u t - 1) ^ 2 + (t * u t) ^ 2 = 1
        linear_combination u t * hu t⟩
  let slope (ab : {ab : F × F // ab.1 ^ 2 + ab.2 ^ 2 = 1}) : Option F :=
    if ab.1.1 + 1 = 0 then none else some (ab.1.2 / (ab.1.1 + 1))
  refine ⟨⟨point, slope, ?_, ?_⟩⟩
  · intro t
    cases t with
    | none => simp [slope, point]
    | some t =>
      change (if u t - 1 + 1 = 0 then none else some (t * u t / (u t - 1 + 1))) = some t
      simp [hu0]
  · rintro ⟨⟨x, y⟩, hxy⟩
    change x ^ 2 + y ^ 2 = 1 at hxy
    change point (if x + 1 = 0 then none else some (y / (x + 1))) = _
    split_ifs with hx
    · have hnx : x = -1 := eq_neg_of_add_eq_zero_left hx
      have hy : y = 0 := by
        have hsq : y ^ 2 = 0 := by
          rw [hnx] at hxy
          linear_combination hxy
        simpa using hsq
      apply Subtype.ext
      simp [point, hnx, hy]
    · let t := y / (x + 1)
      change point (some t) = _
      have ht : t * (x + 1) = y := div_mul_cancel₀ _ hx
      have hprod : (x + 1) * ((x + 1) * (1 + t ^ 2) - 2) = 0 := by
        linear_combination hxy + (t * (x + 1) + y) * ht
      have hu_eq : u t = x + 1 := by
        apply (div_eq_iff (denom t)).mpr
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hx)).symm
      apply Subtype.ext
      change (u t - 1, t * u t) = (x, y)
      rw [hu_eq, ht, add_sub_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hq h
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p + 2).Prime := ⟨hq⟩
  have hp4 : p % 4 = 3 := by
    simpa [ZMod.exists_sq_eq_neg_one_iff] using h
  refine ⟨ZMod.exists_sq_eq_neg_one_iff.mpr (by omega), ?_⟩
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  obtain ⟨e⟩ := option_equiv_unit_circle (ZMod p) two_ne h
  rw [Nat.card_congr e.symm, Finite.card_option, Nat.card_eq_fintype_card, ZMod.card]
