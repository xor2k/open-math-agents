import OMAStatements.S_mse_1477788

namespace OMA.Mse1477788

private theorem coprime_coefficient (m : ℕ) (hm : 0 < m) :
    ∃ x : ℕ, Odd x ∧ Nat.Coprime (15 * x + 4) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : Odd m
    · refine ⟨m, h, ?_⟩
      have h4 : Nat.Coprime 4 m := by
        simpa using (Nat.coprime_two_left.mpr h).pow_left 2
      simpa [Nat.mul_comm, Nat.add_comm] using
        (Nat.coprime_add_mul_left_left 4 m 15).mpr h4
    · have hmod : m % 2 = 0 := by
        rw [Nat.odd_iff] at h
        omega
      obtain ⟨x, hx, hc⟩ := ih (m / 2) (Nat.div_lt_self hm (by decide)) (by omega)
      have h2 : Nat.Coprime (15 * x + 4) 2 := by
        rw [Nat.coprime_two_right, Nat.odd_iff]
        have hx' := Nat.odd_iff.mp hx
        omega
      have hm' : 2 * (m / 2) = m := by omega
      exact ⟨x, hx, hm' ▸ h2.mul_right hc⟩

end OMA.Mse1477788

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1477788.main) := by
  intro h
  have hh := h 0 15 0 4 4 1 (Or.inr (Or.inl (by decide)))
  have hr : ∃ x y : ℝ, OMA.S_mse_1477788.quadratic 0 15 0 4 4 1 x y = 0 := by
    refine ⟨0, -1 / 4, ?_⟩
    norm_num [OMA.S_mse_1477788.quadratic]
  have hm (m : ℕ) (hm : 0 < m) :
      ∃ x y : ZMod m, OMA.S_mse_1477788.quadratic 0 15 0 4 4 1 x y = 0 := by
    obtain ⟨x, _, hc⟩ := OMA.Mse1477788.coprime_coefficient m hm
    let u := ZMod.unitOfCoprime (15 * x + 4) hc
    have hu : (u : ZMod m) = 15 * (x : ZMod m) + 4 := by
      simp [u, Nat.cast_add, Nat.cast_mul]
    refine ⟨(x : ZMod m), -(↑(u⁻¹) : ZMod m) * (4 * (x : ZMod m) + 1), ?_⟩
    calc
      _ = (15 * (x : ZMod m) + 4) *
          (-(↑(u⁻¹) : ZMod m) * (4 * (x : ZMod m) + 1)) +
          (4 * (x : ZMod m) + 1) := by
            simp [OMA.S_mse_1477788.quadratic]
            ring
      _ = -((u : ZMod m) * ↑(u⁻¹)) * (4 * (x : ZMod m) + 1) +
          (4 * (x : ZMod m) + 1) := by
            rw [← hu]
            ring
      _ = 0 := by
        rw [u.mul_inv]
        ring
  obtain ⟨x, y, hxy⟩ := hh.mpr ⟨hr, hm⟩
  have hzero : 15 * x * y + 4 * x + 4 * y + 1 = 0 := by
    simpa [OMA.S_mse_1477788.quadratic] using hxy
  have hprod : (15 * x + 4) * (15 * y + 4) = 1 := by
    calc
      _ = 15 * (15 * x * y + 4 * x + 4 * y + 1) + 1 := by ring
      _ = 1 := by rw [hzero]; norm_num
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨hx, _⟩ | ⟨hx, _⟩ <;> omega
