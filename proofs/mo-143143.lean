import OMAStatements.S_mo_143143

open OMA.S_mo_143143
open scoped QuotientGroup

theorem OMA.solution : type_of% @OMA.S_mo_143143.main := by
  intro p hp G instG
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  constructor
  · rintro ⟨hFinite, hNontrivial, hPG⟩
    letI : Finite G := hFinite
    letI : Nontrivial G := hNontrivial
    letI : Nontrivial (Subgroup.center G) := hPG.center_nontrivial
    have hCenter : IsPGroup p (Subgroup.center G) :=
      hPG.to_subgroup (Subgroup.center G)
    have hCenterCard : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card
    have hDiv : p ∣ Nat.card (Subgroup.center G) :=
      hCenter.card_eq_or_dvd.resolve_left (ne_of_gt hCenterCard)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hDiv
    let K : Subgroup G := Subgroup.zpowers (x : G)
    have hKC : K ≤ Subgroup.center G := Subgroup.zpowers_le.mpr x.property
    letI hKN : K.Normal := by
      constructor
      intro y hy g
      rw [Subgroup.mem_center_iff.mp (hKC hy) g, mul_assoc, mul_inv_cancel, mul_one]
      exact hy
    have hKCard : Nat.card K = p :=
      (Nat.card_zpowers (x : G)).trans ((Subgroup.orderOf_coe x).trans hx)
    exact ⟨K, hKN, hKC, hKCard, inferInstance, hPG.to_quotient K⟩
  · rintro ⟨K, hKN, _, hKCard, hFinite, hPQ⟩
    letI : K.Normal := hKN
    letI : Finite (G ⧸ K) := hFinite
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hPQ
    have hCard : Nat.card G = p ^ (n + 1) := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K, hn, hKCard, pow_succ]
    letI : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hCard]
      exact pow_ne_zero _ hp.ne_zero)
    have hPG : IsPGroup p G := IsPGroup.of_card hCard
    exact ⟨inferInstance, hPG.nontrivial_iff_card.mpr ⟨n + 1, Nat.succ_pos n, hCard⟩, hPG⟩
