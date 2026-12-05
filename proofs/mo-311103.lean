import OMAStatements.S_mo_311103

open OMA.S_mo_311103

private def rootPerm (g : Gal(K/ZMod 3)) : Equiv.Perm X :=
  g.toEquiv.subtypeEquiv fun a => by
    change a ^ 2 = -1 ↔ (g a) ^ 2 = -1
    calc
      a ^ 2 = -1 ↔ g (a ^ 2) = g (-1) := g.injective.eq_iff.symm
      _ ↔ (g a) ^ 2 = -1 := by simp

/-- Pullback along inverse permutations gives a left action on functions. -/
private def rootAction : Gal(K/ZMod 3) →* (H ≃+* H) where
  toFun g := RingEquiv.piCongrLeft' (fun _ : X => ZMod 2) (rootPerm g)
  map_one' := RingEquiv.ext fun _ => rfl
  map_mul' _ _ := RingEquiv.ext fun _ => rfl

private theorem frobeniusPair :
    ∃ (g : Gal(K/ZMod 3)) (x y : X),
      x ≠ y ∧ (∀ z : X, z = x ∨ z = y) ∧ rootPerm g x = y := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) zero_lt_two
  let x : X := ⟨a, ha⟩
  let y : X := ⟨-a, by simpa using ha⟩
  let g : Gal(K/ZMod 3) := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K
  refine ⟨g, x, y, ?_, ?_, ?_⟩
  · intro h
    have haneg : -a = a := (congrArg Subtype.val h).symm
    have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
    have ha0 := (Ring.eq_self_iff_eq_zero_of_char_ne_two hchar).mp haneg
    simp [ha0] at ha
  · intro z
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (z.property.trans ha.symm) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · apply Subtype.ext
    change g a = -a
    dsimp only [g]
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
    change a ^ (2 + 1) = -a
    rw [pow_succ, ha, neg_one_mul]

private theorem delta_idempotent (x : X) : delta x * delta x = delta x := by
  classical
  funext y
  by_cases h : y = x <;> simp [delta, h]

private theorem delta_ne_zero (x : X) : delta x ≠ 0 := by
  classical
  intro h
  simpa [delta] using congrFun h x

private theorem delta_injective : Function.Injective delta := by
  classical
  intro x y h
  by_contra hxy
  simpa [delta, hxy] using congrFun h x

/-- A primitive idempotent has exactly one nonzero coordinate. -/
private theorem primitive_iff_delta (e : H) : Primitive e ↔ ∃! x, delta x = e := by
  classical
  constructor
  · rintro ⟨he, hne, hmin⟩
    obtain ⟨x, hx⟩ : ∃ x : X, e x ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hxe : e x = 1 :=
      (eq_zero_or_one_of_sq_eq_self (by simpa [pow_two] using congrFun he x)).resolve_left hx
    have hmul : delta x * e = delta x := by
      funext y
      by_cases hy : y = x
      · subst y
        simp [delta, hxe]
      · simp [delta, hy]
    have h := (hmin _ (delta_idempotent x) hmul).resolve_left (delta_ne_zero x)
    exact ⟨x, h, fun y hy => delta_injective (hy.trans h.symm)⟩
  · rintro ⟨x, rfl, _⟩
    refine ⟨delta_idempotent x, delta_ne_zero x, ?_⟩
    intro f hf hmul
    have hoff (y : X) (hy : y ≠ x) : f y = 0 := by
      simpa [delta, hy] using (congrFun hmul y).symm
    have hsq : f x ^ 2 = f x := by simpa [pow_two] using congrFun hf x
    rcases eq_zero_or_one_of_sq_eq_self hsq with hx | hx
    · left
      funext y
      by_cases hy : y = x
      · simpa [hy] using hx
      · exact hoff y hy
    · right
      funext y
      by_cases hy : y = x
      · simpa [hy, delta] using hx
      · simpa [delta, hy] using hoff y hy

theorem OMA.solution : type_of% @OMA.S_mo_311103.main := by
  refine ⟨rootAction, ?_, ?_, ?_⟩
  · intro g f x
    change f ((rootPerm g).symm (rootPerm g x)) = f x
    rw [Equiv.symm_apply_apply]
  · exact primitive_iff_delta
  · obtain ⟨g, x, y, hne, hall, h⟩ := frobeniusPair
    refine ⟨g, x, y, hne, hall, ?_⟩
    funext z
    change delta x ((rootPerm g).symm z) = delta y z
    have hz : (rootPerm g).symm z = x ↔ z = y := by
      rw [Equiv.symm_apply_eq, h]
    classical
    by_cases hzy : z = y
    · simp only [delta, if_pos (hz.mpr hzy), if_pos hzy]
    · simp only [delta, if_neg (mt hz.mp hzy), if_neg hzy]
