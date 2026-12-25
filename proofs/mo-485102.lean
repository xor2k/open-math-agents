import OMAStatements.S_mo_485102

open OMA.S_mo_485102
open Polynomial

private lemma belyiConst_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    belyiConst a b ≠ 0 := by
  unfold belyiConst
  have hab : (a + b : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  positivity

private lemma belyiConst_cast_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (belyiConst a b : ℂ) ≠ 0 := by
  exact_mod_cast belyiConst_ne_zero ha hb

private lemma aeval_belyiPoly (a b : ℕ) (z : ℂ) :
    aeval z (belyiPoly a b) = (belyiConst a b : ℂ) * z ^ a * (1 - z) ^ b := by
  simp [belyiPoly, map_mul, map_pow, map_sub]

private lemma aeval_derivative_belyiPoly {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    aeval z (derivative (belyiPoly a b)) =
      (belyiConst a b : ℂ) * z ^ (a - 1) * (1 - z) ^ (b - 1) *
        ((a : ℂ) - (a + b : ℂ) * z) := by
  have hd : derivative (belyiPoly a b) =
      C (belyiConst a b) *
        (C (a : ℚ) * X ^ (a - 1) * (1 - X) ^ b -
         C (b : ℚ) * X ^ a * (1 - X) ^ (b - 1)) := by
    unfold belyiPoly
    simp only [derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, derivative_X, mul_one, derivative_sub, derivative_one,
      zero_sub, C_eq_natCast]
    ring
  rw [hd]
  simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X, aeval_one, eq_ratCast]
  have hza : z ^ a = z ^ (a - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  have h1zb : (1 - z) ^ b = (1 - z) ^ (b - 1) * (1 - z) := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [hza, h1zb]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_485102.main := by
  intro a b ha2 hb2
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hc_q : belyiConst a b ≠ 0 := belyiConst_ne_zero ha hb
  have hc_c : (belyiConst a b : ℂ) ≠ 0 := belyiConst_cast_ne_zero ha hb
  have hab_c : (a + b : ℂ) ≠ 0 := by
    have : 0 < a + b := by omega
    exact_mod_cast this.ne'
  have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_c : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h0 : aeval (0 : ℂ) (belyiPoly a b) = 0 := by
    rw [aeval_belyiPoly, zero_pow ha.ne']; ring
  have h1 : aeval (1 : ℂ) (belyiPoly a b) = 0 := by
    rw [aeval_belyiPoly, sub_self, zero_pow hb.ne']; ring
  have hmid : aeval ((a : ℂ) / (a + b)) (belyiPoly a b) = 1 := by
    rw [aeval_belyiPoly]
    have hsub : (1 : ℂ) - (a : ℂ) / (a + b) = (b : ℂ) / (a + b) := by
      field_simp [hab_c]
      ring
    rw [hsub]
    unfold belyiConst
    push_cast
    rw [div_pow, div_pow, pow_add]
    field_simp [hab_c, ha_c, hb_c]
  have hderiv : ∀ z : ℂ,
      aeval z (derivative (belyiPoly a b)) =
        (belyiConst a b : ℂ) * z ^ (a - 1) * (1 - z) ^ (b - 1) *
          ((a : ℂ) - (a + b : ℂ) * z) :=
    aeval_derivative_belyiPoly ha hb
  have hcrit_iff : ∀ z : ℂ,
      aeval z (derivative (belyiPoly a b)) = 0 ↔
        z = 0 ∨ z = 1 ∨ z = (a : ℂ) / (a + b) := by
    intro z
    rw [hderiv z]
    constructor
    · intro h
      have h' : z ^ (a - 1) = 0 ∨ (1 - z) ^ (b - 1) = 0 ∨ (a : ℂ) - (a + b : ℂ) * z = 0 := by
        rcases mul_eq_zero.mp h with h1 | h2
        · rcases mul_eq_zero.mp h1 with h11 | h12
          · rcases mul_eq_zero.mp h11 with h111 | h112
            · exact (hc_c h111).elim
            · exact Or.inl h112
          · exact Or.inr (Or.inl h12)
        · exact Or.inr (Or.inr h2)
      rcases h' with hza | h1zb | hlin
      · exact Or.inl (eq_zero_of_pow_eq_zero hza)
      · exact Or.inr (Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1zb)).symm)
      · right; right
        have hz : (a + b : ℂ) * z = (a : ℂ) := by linear_combination -hlin
        exact (eq_div_iff hab_c).mpr (by simpa [mul_comm] using hz)
    · rintro (rfl | rfl | rfl)
      · rw [zero_pow (by omega)]; ring
      · rw [sub_self, zero_pow (by omega)]; ring
      · field_simp [hab_c]; ring
  have hdeg : (belyiPoly a b).natDegree = a + b := by
    unfold belyiPoly
    have h1 : (C (belyiConst a b) * X ^ a : Polynomial ℚ).natDegree = a := by
      rw [natDegree_C_mul_X_pow a (belyiConst a b) hc_q]
    have h2 : ((1 - X : Polynomial ℚ) ^ b).natDegree = b := by
      rw [natDegree_pow]
      have : (1 - X : Polynomial ℚ).natDegree = 1 := by
        rw [sub_eq_add_neg, add_comm]
        compute_degree!
      simp [this]
    have hn1 : C (belyiConst a b) * X ^ a ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hc_q) (pow_ne_zero a X_ne_zero)
    have hn2 : (1 - X : Polynomial ℚ) ^ b ≠ 0 := by
      apply pow_ne_zero
      intro h0'
      have := congr_arg (eval 0) h0'
      simp at this
    rw [natDegree_mul hn1 hn2, h1, h2]
  have hcrit_val : ∀ z : ℂ,
      aeval z (derivative (belyiPoly a b)) = 0 →
        aeval z (belyiPoly a b) = 0 ∨ aeval z (belyiPoly a b) = 1 := by
    intro z hz
    rcases (hcrit_iff z).mp hz with rfl | rfl | rfl
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inr hmid
  refine ⟨hdeg, h0, h1, hmid, hderiv, hcrit_iff, hcrit_val, ?_⟩
  intro g hg w hw
  rw [derivative_comp, eval_mul] at hw
  rw [eval_comp]
  have hmap_eval : ∀ x : ℂ,
      eval x (Polynomial.map (algebraMap ℚ ℂ) (belyiPoly a b)) = aeval x (belyiPoly a b) := by
    intro x
    rw [aeval_def, eval₂_eq_eval_map]
  have hmap_deval : ∀ x : ℂ,
      eval x (derivative (Polynomial.map (algebraMap ℚ ℂ) (belyiPoly a b))) =
        aeval x (derivative (belyiPoly a b)) := by
    intro x
    rw [derivative_map, aeval_def, eval₂_eq_eval_map]
  rcases mul_eq_zero.mp hw with hdg | hcomp
  · rw [hmap_eval]
    rcases hg w hdg with h0' | h1' | hm'
    · exact Or.inl (by rw [h0', h0])
    · exact Or.inl (by rw [h1', h1])
    · exact Or.inr (by rw [hm', hmid])
  · rw [eval_comp, hmap_deval] at hcomp
    rw [hmap_eval]
    exact hcrit_val (eval w g) hcomp
