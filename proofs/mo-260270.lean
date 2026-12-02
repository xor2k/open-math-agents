import OMAStatements.S_mo_260270

-- adapted from `central_prime_in_normal` in proofs/Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.lean
private theorem exists_central_involution {P : Type} [Group P] [Finite P] [Nontrivial P]
    (hP : IsPGroup 2 P) : ∃ z : Subgroup.center P, orderOf z = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn, hcard⟩ :=
    (hP.to_subgroup (Subgroup.center P)).nontrivial_iff_card.mp hP.center_nontrivial
  exact exists_prime_orderOf_dvd_card' 2 (hcard ▸ dvd_pow_self 2 hn.ne')

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hP, h₂, hg⟩
    let : Nontrivial P := P.nontrivial_iff_ne_bot.mpr hP
    let K : Subgroup P :=
      { carrier := {x | x ∈ Subgroup.center P ∧ x ^ 2 = 1}
        one_mem' := ⟨(Subgroup.center P).one_mem, one_pow _⟩
        mul_mem' := fun {x y} hx hy => by
          have hxy : Commute x y := Subgroup.mem_center_iff.mp hy.1 x
          exact ⟨(Subgroup.center P).mul_mem hx.1 hy.1, by rw [hxy.mul_pow, hx.2, hy.2, mul_one]⟩
        inv_mem' := fun {x} hx =>
          ⟨(Subgroup.center P).inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
    refine ⟨K.map P.subtype, ?_, ?_, ?_⟩
    · intro h
      have hK : K = ⊥ :=
        (Subgroup.map_eq_bot_iff_of_injective K (f := P.subtype) Subtype.coe_injective).mp h
      obtain ⟨z, hz⟩ := exists_central_involution h₂
      have hzK : (z : P) ∈ K :=
        ⟨z.property, congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)⟩
      have hz1 : (z : P) = 1 := Subgroup.mem_bot.mp (hK ▸ hzK)
      have hz_eq_one : z = 1 := Subtype.ext hz1
      simp [hz_eq_one] at hz
    · rintro _ ⟨x, hx, rfl⟩
      exact congrArg Subtype.val hx.2
    · have preserve (a : Subgroup.normalizer (P : Set G)) (x : P) (hx : x ∈ K) :
          P.normalizerMonoidHom a x ∈ K := by
        let f := P.normalizerMonoidHom a
        refine ⟨Subgroup.characteristic_iff_le_comap.mp inferInstance f hx.1, ?_⟩
        change (f x) ^ 2 = 1
        rw [← map_pow, hx.2, map_one]
      have forward (a : Subgroup.normalizer (P : Set G)) (x : G)
          (hx : x ∈ K.map P.subtype) : (a : G) * x * (a : G)⁻¹ ∈ K.map P.subtype := by
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨P.normalizerMonoidHom a y, preserve a y hy, rfl⟩
      apply Subgroup.mem_normalizer_iff.mpr
      intro x
      refine ⟨forward ⟨g, hg⟩ x, fun hx => ?_⟩
      simpa [mul_assoc] using forward (⟨g, hg⟩ : Subgroup.normalizer (P : Set G))⁻¹ _ hx
  · rintro ⟨E, hE, hsq, hg⟩
    refine ⟨E, hE, ?_, hg⟩
    intro x
    exact ⟨1, Subtype.ext (hsq x x.property)⟩
