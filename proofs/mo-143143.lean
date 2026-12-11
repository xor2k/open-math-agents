import OMAStatements.S_mo_143143

theorem OMA.solution : type_of% @OMA.S_mo_143143.main := by
  intro p hp G _
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨hfin, hnontriv, hG⟩
    have : Nontrivial (Subgroup.center G) := hG.center_nontrivial
    have hc : IsPGroup p (Subgroup.center G) := hG.to_subgroup (Subgroup.center G)
    obtain ⟨n, hn⟩ := hc.exists_card_eq
    have h1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      omega
    have hdvd : p ∣ Nat.card (Subgroup.center G) := by
      rw [hn]
      exact dvd_pow_self p hn0
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
    let K : Subgroup G := Subgroup.zpowers (z : G)
    have hK_le : K ≤ Subgroup.center G := Subgroup.zpowers_le.mpr z.2
    have hK_norm : K.Normal := ⟨fun k hk g => by
      have hcomm := Subgroup.mem_center_iff.mp (hK_le hk) g
      rw [hcomm, mul_inv_cancel_right]
      exact hk⟩
    refine ⟨K, hK_norm, hK_le, ?_, inferInstance, hG.to_quotient K⟩
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
  · rintro ⟨K, hK_norm, _, hK_card, hQ_fin, hQ_p⟩
    have : Finite K := Nat.finite_of_card_ne_zero (hK_card ▸ hp.ne_zero)
    have : Finite G := Finite.of_subgroup_quotient K
    have hK_nontriv : Nontrivial K :=
      Finite.one_lt_card_iff_nontrivial.mp (hK_card ▸ hp.one_lt)
    obtain ⟨a, b, hab⟩ := hK_nontriv
    refine ⟨inferInstance, ⟨⟨a, b, fun h => hab (Subtype.ext h)⟩⟩, ?_⟩
    obtain ⟨n, hn⟩ := hQ_p.exists_card_eq
    exact IsPGroup.of_card (n := n + 1) (by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K, hn, hK_card, pow_succ])
