import OMAStatements.S_mo_457470

open OMA.S_mo_457470

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _hpq hN
  set s := Finset.range (Nat.log q N + 1)
  let f : ℕ → ℕ := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine Finset.sup_le fun b hb => ?_
    have hb_le : b ≤ Nat.log q N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hqb_pos : 0 < q ^ b := pow_pos hq.pos b
    have hqb_le : q ^ b ≤ N :=
      (Nat.pow_le_pow_right hq.pos hb_le).trans (Nat.pow_log_le_self q hN.ne')
    have hdiv_ne : N / q ^ b ≠ 0 := (Nat.div_pos hqb_le hqb_pos).ne'
    calc
      p ^ Nat.log p (N / q ^ b) * q ^ b ≤ (N / q ^ b) * q ^ b :=
        Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hdiv_ne)
      _ ≤ N := Nat.div_mul_le_self N (q ^ b)
  · obtain ⟨b, _, hb_eq⟩ := Finset.exists_mem_eq_sup s hs f
    exact ⟨Nat.log p (N / q ^ b), b, hb_eq⟩
  · rintro m ⟨hmN, a, b, rfl⟩
    have hqb_pos : 0 < q ^ b := pow_pos hq.pos b
    have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
    have hqb_le : q ^ b ≤ N :=
      (Nat.le_mul_of_pos_left (q ^ b) hpa_pos).trans hmN
    have hb_mem : b ∈ s :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hq.one_lt hqb_le))
    have hpa_le : p ^ a ≤ N / q ^ b :=
      (Nat.le_div_iff_mul_le hqb_pos).mpr hmN
    have ha_le : a ≤ Nat.log p (N / q ^ b) :=
      Nat.le_log_of_pow_le hp.one_lt hpa_le
    calc
      p ^ a * q ^ b ≤ p ^ Nat.log p (N / q ^ b) * q ^ b :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos ha_le)
      _ ≤ s.sup f := Finset.le_sup (f := f) hb_mem
