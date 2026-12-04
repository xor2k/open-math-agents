import OMAStatements.S_mo_369125

open OMA.S_mo_369125
open scoped BigOperators
open Filter

private lemma sum_prod_tuples (m n : ℕ) (f : Fin m → ℝ) :
    (∑ t : Fin n → Fin m, ∏ j, f (t j)) = (∑ i, f i) ^ n := by
  classical
  calc
    (∑ t : Fin n → Fin m, ∏ j, f (t j)) =
        ∏ _j : Fin n, ∑ i, f i := by
          symm
          exact Fintype.prod_sum (fun (_j : Fin n) (i : Fin m) => f i)
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_369125.main := by
  classical
  intro m x hx a ha
  obtain ⟨i, hi⟩ := hx
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have h4 : 0 < moment m x 4 := by
    unfold moment
    apply div_pos _ hm
    have hxi : 0 < x i ^ 4 :=
      lt_of_le_of_ne (by positivity) (pow_ne_zero 4 hi).symm
    exact hxi.trans_le (Finset.single_le_sum
      (f := fun j : Fin m => x j ^ 4) (fun j _ => by positivity) (Finset.mem_univ i))
  let q : ℝ := (∑ i, (1 - a * x i ^ 2) ^ 2) / m
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hpow : expectedF m x a = fun n => q ^ n := by
    funext n
    unfold expectedF
    simp_rw [← Finset.prod_pow]
    rw [sum_prod_tuples m n (fun j => (1 - a * x j ^ 2) ^ 2)]
    exact (div_pow _ _ _).symm
  have hformula : q = 1 - (2 * a) * moment m x 2 + a ^ 2 * moment m x 4 := by
    have hterm (j : Fin m) :
        (1 - a * x j ^ 2) ^ 2 = 1 - (2 * a) * x j ^ 2 + a ^ 2 * x j ^ 4 := by
      ring
    simp only [q, moment, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp
  have hbound : q ≤ 1 ↔ a ≤ 2 * moment m x 2 / moment m x 4 := by
    rw [le_div_iff₀ h4, hformula]
    constructor
    · intro h
      apply (mul_le_mul_iff_right₀ ha).mp
      nlinarith only [h]
    · intro h
      have hh := mul_le_mul_of_nonneg_right h ha.le
      nlinarith only [hh]
  rw [hpow, ← hbound]
  constructor
  · rintro ⟨L, hL⟩
    by_contra! h
    have htop : Tendsto (fun n : ℕ => q ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt h
    have hge := (tendsto_atTop.1 htop) (L + 1)
    have hlt := (tendsto_order.1 hL).2 (L + 1) (by linarith)
    exact (hge.and hlt).exists.elim (fun n hn => (not_lt_of_ge hn.1) hn.2)
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · exact ⟨0, tendsto_pow_atTop_nhds_zero_of_lt_one hq h⟩
    · simp only [h, one_pow]
      exact ⟨1, tendsto_const_nhds⟩
