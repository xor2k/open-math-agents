import OMAStatements.S_mo_306524

open OMA.S_mo_306524

namespace OMA.P306524

open LaurentPolynomial

theorem tilt_eq (p n : ℕ) : tilt p n = if n < p ∨ p < 2 then weyl n
    else small p ((n + 1) % p) * frob p (tilt p ((n + 1) / p - 1)) := by
  rw [tilt]
  split_ifs <;> rfl

theorem frob_T (p : ℕ) (n : ℤ) : frob p (T n) = T ((p : ℤ) * n) := by
  show AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem frob_inj {p : ℕ} (hp : 0 < p) : Function.Injective (frob p) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b h
  have h1 : (p : ℤ) * a = (p : ℤ) * b := h
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne') h1

/-- evaluation at T = 1 -/
noncomputable def ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

theorem ev_T (n : ℤ) : ev (T n) = 1 := by
  simp [ev]

theorem ev_weyl (n : ℕ) : ev (weyl n) = n + 1 := by
  simp [weyl, map_sum, ev_T]

theorem ev_frob (p : ℕ) (f : ℤ[T;T⁻¹]) : ev (frob p f) = ev f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | C_mul_T n a =>
    have h : (C a : ℤ[T;T⁻¹]) = (a : ℤ[T;T⁻¹]) := by simp
    rw [h, map_mul, map_mul, map_mul, map_intCast, map_intCast, frob_T, ev_T, ev_T]

theorem den_ne : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h
  simp at h1

theorem weyl_mul (n : ℕ) : weyl n * (T 1 - T (-1)) = T ((n : ℤ) + 1) - T (-((n : ℤ) + 1)) := by
  have h : ∀ m : ℕ, (∑ i ∈ Finset.range m, (T ((n : ℤ) - 2 * (i : ℤ)) : ℤ[T;T⁻¹])) * (T 1 - T (-1)) =
      T ((n : ℤ) + 1) - T ((n : ℤ) + 1 - 2 * (m : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, ← T_add, ← T_add]
      have e1 : (n : ℤ) - 2 * (m : ℤ) + 1 = (n : ℤ) + 1 - 2 * (m : ℤ) := by ring
      have e2 : (n : ℤ) - 2 * (m : ℤ) + -1 = (n : ℤ) + 1 - 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2]
      ring
  rw [weyl, h]
  congr 2
  push_cast
  ring

theorem steinberg {p : ℕ} (hp : 0 < p) (m : ℕ) : weyl (p - 1) * frob p (weyl m) = weyl (p * (m + 1) - 1) := by
  apply mul_right_cancel₀ den_ne
  have h1 : 0 < p * (m + 1) := Nat.mul_pos hp (Nat.succ_pos m)
  have e1 : (((p - 1 : ℕ) : ℤ) + 1) = p := by omega
  have e2 : (((p * (m + 1) - 1 : ℕ) : ℤ) + 1) = p * ((m : ℤ) + 1) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  have h2 := congrArg (frob p) (weyl_mul m)
  rw [map_mul, map_sub, map_sub, frob_T, frob_T, frob_T, frob_T] at h2
  have h3 : weyl (p - 1) * (T 1 - T (-1)) = T ((p : ℤ) * 1) - T ((p : ℤ) * (-1)) := by
    rw [weyl_mul, e1]
    congr 2 <;> ring
  have h4 : weyl (p * (m + 1) - 1) * (T 1 - T (-1)) = T ((p : ℤ) * ((m : ℤ) + 1)) - T ((p : ℤ) * (-((m : ℤ) + 1))) := by
    rw [weyl_mul, e2]
    congr 2
  rw [h4, ← h2, ← h3]
  ring

theorem ev_small {p r : ℕ} (hr : r < p) : ev (small p r) = if r = 0 then (p : ℤ) else 2 * p := by
  unfold small
  split_ifs with h
  · rw [ev_weyl]
    omega
  · rw [map_add, ev_weyl, ev_weyl]
    omega

theorem small_ne {p r : ℕ} (hr : r < p) : small p r ≠ 0 := by
  intro h
  have h1 := ev_small hr
  rw [h, map_zero] at h1
  split_ifs at h1 <;> omega

theorem ev_tilt {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : (n : ℤ) + 1 ≤ ev (tilt p n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [tilt_eq]
    split_ifs with h
    · rw [ev_weyl]
    · have h0 : p ≤ n := by omega
      have h1 : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      have h2 : 0 < (n + 1) / p := Nat.div_pos (by omega) (by omega)
      have h3 := ih ((n + 1) / p - 1) (by omega)
      have h4 : (n + 1) % p < p := Nat.mod_lt _ (by omega)
      have h5 := Nat.div_add_mod (n + 1) p
      rw [map_mul, ev_frob, ev_small h4]
      set q := (n + 1) / p
      set r := (n + 1) % p
      have h6 : (((q - 1 : ℕ) : ℤ) + 1) = q := by omega
      rw [h6] at h3
      have h7 : (p : ℤ) * q + r = n + 1 := by exact_mod_cast h5
      have h8 : (r : ℤ) < p := by exact_mod_cast h4
      have h9 : (1 : ℤ) ≤ q := by exact_mod_cast h2
      split_ifs with hr
      · rw [hr] at h7
        have h10 : (p : ℤ) * q ≤ p * ev (tilt p (q - 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        push_cast at h7
        linarith
      · have h10 : (2 * p : ℤ) * q ≤ 2 * p * ev (tilt p (q - 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        nlinarith

theorem eve {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : tilt p m = weyl m ↔ ∃ c k, c < p ∧ m + 1 = c * p ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m < p
    · rw [tilt_eq, if_pos (Or.inl h)]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_cases h1 : m + 1 < p
      · exact ⟨m + 1, 0, h1, by simp⟩
      · exact ⟨1, 1, by omega, by rw [pow_one]; omega⟩
    · have h1 : (n : ℕ) → n = (m + 1) / p → n < m + 1 := fun n hn => hn ▸ Nat.div_lt_self (Nat.succ_pos m) (by omega)
      have h1 := h1 _ rfl
      have h2 : 0 < (m + 1) / p := Nat.div_pos (by omega) (by omega)
      have h3 := ih ((m + 1) / p - 1) (by omega)
      have h4 : (m + 1) % p < p := Nat.mod_lt _ (by omega)
      have h5 := Nat.div_add_mod (m + 1) p
      have h6 : (m + 1) / p - 1 + 1 = (m + 1) / p := by omega
      rw [h6] at h3
      by_cases hr : (m + 1) % p = 0
      · have h7 : weyl m = weyl (p - 1) * frob p (weyl ((m + 1) / p - 1)) := by
          rw [steinberg (by omega), h6]
          congr 1
          omega
        have h8 : tilt p m = weyl m ↔ tilt p ((m + 1) / p - 1) = weyl ((m + 1) / p - 1) := by
          rw [tilt_eq, if_neg (by omega), hr, h7]
          have h9 : small p 0 = weyl (p - 1) := by simp [small]
          have h10 : weyl (p - 1) ≠ 0 := h9 ▸ small_ne (by omega)
          rw [h9]
          exact ⟨fun h => frob_inj (by omega) (mul_left_cancel₀ h10 h), fun h => by rw [h]⟩
        rw [h8, h3]
        constructor
        · rintro ⟨c, k, hc, hk⟩
          refine ⟨c, k + 1, hc, ?_⟩
          rw [pow_succ, ← mul_assoc, ← hk, mul_comm]
          omega
        · rintro ⟨c, k, hc, hk⟩
          rcases k with _ | k
          · rw [pow_zero, mul_one] at hk
            omega
          · refine ⟨c, k, hc, ?_⟩
            rw [hk, pow_succ, ← mul_assoc]
            exact Nat.mul_div_cancel _ (by omega)
      · refine ⟨fun h7 => ?_, ?_⟩
        · exfalso
          have h8 := congrArg ev h7
          rw [tilt_eq, if_neg (by omega), map_mul, ev_frob, ev_small h4, if_neg hr, ev_weyl] at h8
          have h9 := ev_tilt hp ((m + 1) / p - 1)
          set q := (m + 1) / p
          set r := (m + 1) % p
          have h10 : (((q - 1 : ℕ) : ℤ) + 1) = q := by omega
          rw [h10] at h9
          have h11 : (p : ℤ) * q + r = m + 1 := by exact_mod_cast h5
          have h12 : (r : ℤ) < p := by exact_mod_cast h4
          have h13 : (1 : ℤ) ≤ q := by exact_mod_cast h2
          have h14 : (2 * p : ℤ) * q ≤ 2 * p * ev (tilt p (q - 1)) := mul_le_mul_of_nonneg_left h9 (by positivity)
          nlinarith
        · rintro ⟨c, k, hc, hk⟩
          exfalso
          rcases k with _ | k
          · rw [pow_zero, mul_one] at hk
            omega
          · apply hr
            rw [hk, pow_succ, ← mul_assoc]
            exact Nat.mul_mod_left _ _

theorem agree {p n : ℕ} (hp : 2 ≤ p) (h : p ≤ n) :
    tilt p n = quant p n ↔ ∃ c k, c < p ∧ (n + 1) / p = c * p ^ k := by
  have h2 : 0 < (n + 1) / p := Nat.div_pos (by omega) (by omega)
  have h4 : (n + 1) % p < p := Nat.mod_lt _ (by omega)
  have h3 := eve hp ((n + 1) / p - 1)
  have h6 : (n + 1) / p - 1 + 1 = (n + 1) / p := by omega
  rw [h6] at h3
  rw [← h3, tilt_eq, if_neg (by omega), quant, if_neg (by omega)]
  exact ⟨fun h => frob_inj (by omega) (mul_left_cancel₀ (small_ne h4) h), fun h => by rw [h]⟩

theorem agree_small {p n : ℕ} (h : n < p) : tilt p n = quant p n := by
  rw [tilt_eq, if_pos (Or.inl h), quant, if_pos h]

theorem part1 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    tilt p n = quant p n ↔ ∃ c k r, c < p ∧ 1 ≤ k ∧ r < p ∧ n + 1 = c * p ^ k + r := by
  by_cases h : n < p
  · refine ⟨fun _ => ?_, fun _ => agree_small h⟩
    by_cases h1 : n + 1 < p
    · exact ⟨0, 1, n + 1, by omega, le_rfl, h1, by simp⟩
    · exact ⟨1, 1, 0, by omega, le_rfl, by omega, by rw [pow_one]; omega⟩
  · rw [agree hp (by omega)]
    have h5 := Nat.div_add_mod (n + 1) p
    constructor
    · rintro ⟨c, k, hc, hk⟩
      refine ⟨c, k + 1, (n + 1) % p, hc, by omega, Nat.mod_lt _ (by omega), ?_⟩
      rw [pow_succ, ← mul_assoc, ← hk, mul_comm]
      exact h5.symm
    · rintro ⟨c, k, r, hc, hk, hr, he⟩
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨c, k, hc, ?_⟩
      rw [he, pow_succ, ← mul_assoc, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

theorem top_eq {p : ℕ} (hp : 2 ≤ p) : p ^ 2 + p - 1 + 1 = p * (p + 1) := by
  have : 0 < p ^ 2 := by positivity
  have h : p * (p + 1) = p ^ 2 + p := by ring
  omega

theorem top_ge {p : ℕ} (hp : 2 ≤ p) : p ≤ p ^ 2 + p - 1 := by
  have : 0 < p ^ 2 := by positivity
  omega

theorem top_ne {p : ℕ} (hp : 2 ≤ p) : tilt p (p ^ 2 + p - 1) ≠ quant p (p ^ 2 + p - 1) := by
  rw [Ne, agree hp (top_ge hp), top_eq hp, Nat.mul_div_cancel_left _ (by omega)]
  rintro ⟨c, k, hc, hk⟩
  rcases k with _ | k
  · rw [pow_zero, mul_one] at hk
    omega
  · have h1 : p ∣ p + 1 := ⟨c * p ^ k, by rw [hk, pow_succ]; ring⟩
    have h2 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 h1
    have := Nat.le_of_dvd one_pos h2
    omega

theorem part2 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∀ m ≤ n, tilt p m = quant p m) ↔ n < p ^ 2 + p - 1 := by
  constructor
  · intro h
    by_contra h1
    exact top_ne hp (h _ (by omega))
  · intro h m hm
    by_cases h1 : m < p
    · exact agree_small h1
    · rw [agree hp (by omega)]
      have h2 : (m + 1) / p < p + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← top_eq hp]
        omega
      by_cases h3 : (m + 1) / p < p
      · exact ⟨_, 0, h3, by simp⟩
      · exact ⟨1, 1, by omega, by rw [pow_one]; omega⟩

theorem quant_top {p : ℕ} (hp : 2 ≤ p) : quant p (p ^ 2 + p - 1) = weyl (p ^ 2 + p - 1) := by
  have h := top_ge hp
  rw [quant, if_neg (by omega), top_eq hp, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega)]
  have h9 : small p 0 = weyl (p - 1) := by simp [small]
  rw [h9, Nat.add_sub_cancel, steinberg (by omega), ← top_eq hp, Nat.add_sub_cancel]

theorem tilt_p {p : ℕ} (hp : 2 ≤ p) : tilt p p = weyl p + weyl (p - 2) := by
  have h1 : (p + 1) % p = 1 := by
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (p + 1) / p = 1 := by
    rw [Nat.add_div_left _ (by omega), Nat.div_eq_of_lt (by omega)]
  have h3 : tilt p 0 = 1 := by
    rw [tilt_eq, if_pos (Or.inl (by omega))]
    simp [weyl]
  rw [tilt_eq, if_neg (by omega), h1, h2, Nat.sub_self, h3, map_one, mul_one, small, if_neg one_ne_zero]
  congr 2
  omega

theorem tilt_top {p : ℕ} (hp : 2 ≤ p) :
    tilt p (p ^ 2 + p - 1) = weyl (p ^ 2 + p - 1) + weyl (p ^ 2 - p - 1) := by
  have h := top_ge hp
  rw [tilt_eq, if_neg (by omega), top_eq hp, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega)]
  have h9 : small p 0 = weyl (p - 1) := by simp [small]
  rw [h9, Nat.add_sub_cancel, tilt_p hp, map_add, mul_add, steinberg (by omega), steinberg (by omega), ← top_eq hp,
    Nat.add_sub_cancel]
  congr 3
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have e : (q + 2) ^ 2 = (q + 2) * (q + 1) + (q + 2) := by ring
  rw [e, Nat.add_sub_cancel, Nat.add_sub_cancel]

end OMA.P306524

theorem OMA.solution : type_of% @OMA.S_mo_306524.main := by
  intro p hp
  exact ⟨OMA.P306524.part1 hp.two_le, OMA.P306524.part2 hp.two_le, OMA.P306524.quant_top hp.two_le,
    OMA.P306524.tilt_top hp.two_le⟩
