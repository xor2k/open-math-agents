import OMAStatements.S_mo_190974

open OMA.S_mo_190974 Equiv.Perm

private def conjugation : Equiv.Perm (Fin 5) →* MulAut S where
  toFun := conj
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change 1 * x.val * (1 : Equiv.Perm (Fin 5))⁻¹ = x.val
    simp
  map_mul' r s := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (r * s) * x.val * (r * s)⁻¹ = r * (s * x.val * s⁻¹) * r⁻¹
    simp [mul_inv_rev, mul_assoc]

private def threeCycle (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) : S :=
  ⟨Equiv.swap a b * Equiv.swap b c, by
    rw [mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hbc, neg_mul_neg, one_mul]⟩

private def cycle012 : S := threeCycle 0 1 2 (by decide) (by decide)
private def cycle234 : S := threeCycle 2 3 4 (by decide) (by decide)

/-- A permutation centralizing both three-cycles fixes their sole common moved point,
and hence fixes its entire orbit under each cycle. -/
private theorem conjugation_injective : Function.Injective conjugation := by
  apply (injective_iff_map_eq_one conjugation).2
  intro p hp
  have commutes (x : S) (i : Fin 5) : p (x.val i) = x.val (p i) := by
    have h : p * x.val * p⁻¹ = x.val :=
      congrArg (fun g : MulAut S => (g x).val) hp
    have h' : p * x.val = x.val * p := by
      simpa [mul_assoc] using congrArg (· * p) h
    exact congrArg (fun q : Equiv.Perm (Fin 5) => q i) h'
  have moved (x : S) (hx : x.val 2 ≠ 2) : x.val (p 2) ≠ p 2 := by
    rw [← commutes x 2]
    exact fun h => hx (p.injective h)
  have common : ∀ i : Fin 5, cycle012.val i ≠ i → cycle234.val i ≠ i → i = 2 := by
    decide
  have h2 : p 2 = 2 := common (p 2) (moved cycle012 (by decide)) (moved cycle234 (by decide))
  have fixes_image (x : S) {i j : Fin 5} (hij : x.val i = j) (hi : p i = i) : p j = j := by
    rw [← hij, commutes, hi]
  have h0 := fixes_image cycle012 (i := 2) (j := 0) rfl h2
  have h1 := fixes_image cycle012 (i := 0) (j := 1) rfl h0
  have h3 := fixes_image cycle234 (i := 2) (j := 3) rfl h2
  have h4 := fixes_image cycle234 (i := 3) (j := 4) rfl h3
  apply Equiv.ext
  intro i
  change p i = i
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro h
  let t := Equiv.swap (0 : Fin 5) 1
  let f := Equiv.swap (2 : Fin 5) 3
  have odd : sign t = -1 := sign_swap (by decide)
  have hnontrivial : conjugation t ≠ 1 := by
    intro heq
    have ht : t = 1 := conjugation_injective (heq.trans (map_one conjugation).symm)
    have hpoint : (1 : Fin 5) = 0 := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) ht
    exact (by decide : (1 : Fin 5) ≠ 0) hpoint
  -- Robinson's MathOverflow answer uses a commuting product with a field automorphism.
  -- Here (0 1)(2 3) is even and its product with the field involution (2 3) is (0 1).
  let inner : S := ⟨t * f, by
    rw [mem_alternatingGroup, map_mul, odd, sign_swap (by decide : (2 : Fin 5) ≠ 3)]
    decide⟩
  have hproduct : inner.val * f = t := Equiv.mul_swap_mul_self _ _ _
  have hswaps : Commute t f := by
    change Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3 =
      Equiv.swap 2 3 * Equiv.swap 0 1
    decide
  have hcomm : Commute inner.val f := hswaps.mul_left (Commute.refl f)
  have hfield : f ^ 2 = 1 := by
    rw [pow_two, Equiv.swap_mul_self]
  have hinner : inner.val ^ 2 = 1 := by
    change (t * f) ^ 2 = 1
    rw [hswaps.mul_pow, hfield, mul_one, pow_two, Equiv.swap_mul_self]
  have horder : orderOf (conjugation t) = 2 := by
    apply orderOf_eq_prime _ hnontrivial
    rw [← map_pow, ← hproduct, hcomm.mul_pow, hinner, hfield, mul_one, map_one]
  rcases h (conjugation t) horder with ⟨s, hs⟩ | hf | hi
  · have heq : t = s.val := conjugation_injective hs
    have : (-1 : ℤˣ) = 1 := by rw [← odd, heq, mem_alternatingGroup.mp s.property]
    exact (by decide : (-1 : ℤˣ) ≠ 1) this
  · have heq : t = f := conjugation_injective hf
    have hpoint : (1 : Fin 5) = 0 := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) heq
    exact (by decide : (1 : Fin 5) ≠ 0) hpoint
  · exact hnontrivial hi
