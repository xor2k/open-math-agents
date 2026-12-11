import OMAStatements.S_mo_435219

open OMA.S_mo_435219

theorem OMA.solution : type_of% @OMA.S_mo_435219.main := by
  intro n hn D X _ _ h
  obtain ⟨emb⟩ := h
  have he : Fintype.card (E n) = Fintype.card (V n) + Fintype.card (T n) := by
    simp only [Fintype.card_sum]
  have hw : Fintype.card (T n) = Fintype.card (P n) :=
    Fintype.card_congr emb.wire
  have hv : Fintype.card (V n) = 2 * Fintype.card (T n) := by
    rw [Fintype.card_sum]
    omega
  have ht : Fintype.card (T n) = n.choose 3 * 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hsides : Fintype.card (V n) +
      (Fintype.card D * 12 + Fintype.card (Σ x, Fin (emb.size x))) =
      Fintype.card (E n) * 2 := by
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr emb.side
  have hbalance : Fintype.card D * 12 + Fintype.card (Σ x, Fin (emb.size x)) =
      n.choose 3 * 12 := by
    omega
  have hiff : Fintype.card D = n.choose 3 ↔ IsEmpty X := by
    constructor
    · intro hd
      have hz : Fintype.card (Σ x, Fin (emb.size x)) = 0 := by omega
      have hs := Fintype.card_eq_zero_iff.mp hz
      exact ⟨fun x => hs.false ⟨x, ⟨0, emb.positive x⟩⟩⟩
    · intro hx
      have hz : Fintype.card (Σ x, Fin (emb.size x)) = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun y => hx.false y.1⟩
      omega
  refine ⟨hiff, ?_⟩
  intro hx
  have hchi : chi n D X = -(n.choose 3 : ℤ) + (n.choose 2 : ℤ) := by
    unfold chi
    rw [he, hv, ht, hiff.mpr hx, Fintype.card_eq_zero_iff.mpr hx]
    push_cast
    omega
  constructor
  · intro hn6
    have hval : chi n D X = -5 := by
      rw [hchi, hn6]
      norm_num [show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 2 = 15 by decide]
    refine ⟨hval, ?_⟩
    rintro ⟨g, hg⟩
    omega
  · intro hn7
    have hval : chi n D X = -14 := by
      rw [hchi, hn7]
      norm_num [show Nat.choose 7 3 = 35 by decide, show Nat.choose 7 2 = 21 by decide]
    refine ⟨hval, fun g => ?_⟩
    rw [hval]
    omega
