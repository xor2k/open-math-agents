import OMAStatements.S_mo_338880

open OMA.S_mo_338880

namespace OMA.P_mo_338880

open Finset

noncomputable def phi (F : Type) [Field F] [Fintype F] [DecidableEq F] (a : F) : ℤ :=
  ∑ x : F, quadraticChar F (x * (x ^ 2 + a))

theorem chi_cube {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F (x ^ 3) = quadraticChar F x := by
  rw [map_pow]
  by_cases hx : x = 0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

theorem chi_sq {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F x ^ 2 = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx, quadraticChar_sq_one hx]

theorem phi_zero {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    phi F 0 = 0 := by
  unfold phi
  have h : ∀ x : F, x * (x ^ 2 + 0) = x ^ 3 := fun x => by ring
  simp only [h, chi_cube]
  exact quadraticChar_sum_zero hF

theorem phi_scale {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (t a : F) : phi F (t ^ 2 * a) = quadraticChar F t * phi F a := by
  by_cases ht : t = 0
  · subst ht
    simp [phi_zero hF]
  · unfold phi
    rw [mul_sum]
    symm
    apply Fintype.sum_bijective (t * ·) (mulLeft_bijective₀ t ht)
    intro x
    rw [show t * x * ((t * x) ^ 2 + t ^ 2 * a) = t ^ 3 * (x * (x ^ 2 + a)) by ring, map_mul (quadraticChar F) (t ^ 3),
      chi_cube]

theorem shift {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (d : F) (hd : d ≠ 0) : ∑ w : F, quadraticChar F (w * (w + d)) = -1 := by
  have hterm : ∀ w : F, quadraticChar F (w * (w + d)) =
      quadraticChar F (1 + d * w⁻¹) - if w = 0 then 1 else 0 := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · rw [if_neg hw, sub_zero, show w * (w + d) = w ^ 2 * (1 + d * w⁻¹) by field_simp,
        map_mul, quadraticChar_sq_one' hw, one_mul]
  rw [sum_congr rfl (fun w _ => hterm w), sum_sub_distrib]
  have h2 : ∑ w : F, quadraticChar F (1 + d * w⁻¹) = ∑ z : F, quadraticChar F z := by
    apply Fintype.sum_bijective (fun w => 1 + d * w⁻¹)
      ((Equiv.addLeft (1 : F)).bijective.comp
        ((mulLeft_bijective₀ d hd).comp inv_involutive.bijective))
    intro w
    rfl
  rw [h2, quadraticChar_sum_zero hF]
  simp

theorem pair {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) (u v : F) :
    ∑ a : F, quadraticChar F ((a + u) * (a + v)) =
      if u = v then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with h
  · subst h
    have hh : ∀ a : F, quadraticChar F ((a + u) * (a + u)) = 1 - if a = -u then 1 else 0 := by
      intro a
      by_cases ha : a = -u
      · simp [ha]
      · have hne : a + u ≠ 0 := by
          intro h0
          apply ha
          linear_combination h0
        rw [if_neg ha, ← pow_two, quadraticChar_sq_one' hne]
        ring
    rw [sum_congr rfl (fun a _ => hh a), sum_sub_distrib]
    simp
  · have hd : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [← shift hF (v - u) hd]
    apply Fintype.sum_bijective (fun a => a + u) (Equiv.addRight u).bijective
    intro a
    congr 1
    ring

theorem row {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (hm : quadraticChar F (-1) = 1) (x : F) :
    ∑ y : F, quadraticChar F (x * y) *
      (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
      if x = 0 then 0 else 2 * (Fintype.card F : ℤ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx]
    have hne : x ≠ -x := by
      intro h
      exact hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).1 h.symm)
    have hsplit : ∀ y : F, (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
        -1 + (Fintype.card F : ℤ) * ((if y = x then 1 else 0) + (if y = -x then 1 else 0)) := by
      intro y
      by_cases h1 : y = x
      · subst h1
        simp [hne] <;> ring
      · by_cases h2 : y = -x
        · subst h2
          simp [h1] <;> ring
        · have h3 : ¬ x ^ 2 = y ^ 2 := by
            intro h
            rcases sq_eq_sq_iff_eq_or_eq_neg.1 h.symm with h' | h'
            · exact h1 h'
            · exact h2 h'
          simp [h1, h2, h3]
    rw [sum_congr rfl (fun y _ => by rw [hsplit y])]
    have e1 : ∑ y : F, quadraticChar F (x * y) = 0 := by
      simp_rw [map_mul]
      rw [← mul_sum, quadraticChar_sum_zero hF, mul_zero]
    have e2 : ∑ y : F, quadraticChar F (x * y) * (if y = x then (1 : ℤ) else 0) = 1 := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
      rw [← pow_two, quadraticChar_sq_one' hx]
    have e3 : ∑ y : F, quadraticChar F (x * y) * (if y = -x then (1 : ℤ) else 0) = 1 := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
      rw [show x * -x = -1 * x ^ 2 by ring, map_mul, hm, quadraticChar_sq_one' hx, one_mul]
    rw [show (∑ y : F, quadraticChar F (x * y) * (-1 + (Fintype.card F : ℤ) *
        ((if y = x then 1 else 0) + (if y = -x then 1 else 0)))) =
        (∑ y : F, quadraticChar F (x * y)) * (-1) +
        (Fintype.card F : ℤ) * (∑ y : F, quadraticChar F (x * y) * (if y = x then 1 else 0)) +
        (Fintype.card F : ℤ) * (∑ y : F, quadraticChar F (x * y) * (if y = -x then 1 else 0))
        by rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
           apply sum_congr rfl
           intro y _
           ring]
    rw [e1, e2, e3]
    ring

theorem sumsq {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (hm : quadraticChar F (-1) = 1) :
    ∑ a : F, phi F a ^ 2 = 2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have step1 : ∀ a : F, phi F a ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F (x * y) * quadraticChar F ((a + x ^ 2) * (a + y ^ 2)) := by
    intro a
    unfold phi
    rw [sq, sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  rw [sum_congr rfl (fun a _ => step1 a)]
  have step2 : ∑ a : F, ∑ x : F, ∑ y : F,
      quadraticChar F (x * y) * quadraticChar F ((a + x ^ 2) * (a + y ^ 2)) =
      ∑ x : F, ∑ y : F, ∑ a : F,
      quadraticChar F (x * y) * quadraticChar F ((a + x ^ 2) * (a + y ^ 2)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [step2]
  have step3 : ∀ x y : F, ∑ a : F,
      quadraticChar F (x * y) * quadraticChar F ((a + x ^ 2) * (a + y ^ 2)) =
      quadraticChar F (x * y) * (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x y
    rw [← mul_sum, pair hF]
  simp_rw [step3, row hF hm]
  have h4 : ∀ x : F, (if x = 0 then (0 : ℤ) else 2 * (Fintype.card F : ℤ)) =
      2 * (Fintype.card F : ℤ) - if x = 0 then 2 * (Fintype.card F : ℤ) else 0 := by
    intro x
    split_ifs <;> ring
  rw [sum_congr rfl (fun x _ => h4 x), sum_sub_distrib]
  simp only [sum_const, card_univ, sum_ite_eq', mem_univ, if_true, nsmul_eq_mul]
  ring

theorem fiber {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (f : F → ℤ) : ∑ t : F, f (t ^ 2) = ∑ a : F, f a * (quadraticChar F a + 1) := by
  have h1 : ∀ a : F, f a * (quadraticChar F a + 1) = ∑ t : F, if t ^ 2 = a then f a else 0 := by
    intro a
    have hc := quadraticChar_card_sqrts hF a
    rw [Set.toFinset_ofPred] at hc
    rw [← hc, ← sum_boole, mul_sum]
    apply sum_congr rfl
    intro t _
    split_ifs <;> simp
  rw [sum_congr rfl (fun a _ => h1 a), sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_ite_eq]
  simp

theorem fiber2 {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (r : F) (hr : quadraticChar F r = -1) (f : F → ℤ) :
    ∑ t : F, f (t ^ 2 * r) = ∑ a : F, f a * (1 - quadraticChar F a) := by
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, MulChar.map_zero] at hr
    norm_num at hr
  rw [fiber hF (fun b => f (b * r))]
  apply Fintype.sum_bijective (r * ·) (mulLeft_bijective₀ r hr0)
  intro a
  rw [map_mul, hr, mul_comm a r]
  ring

theorem chi_sq_sum {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    ∑ t : F, quadraticChar F t ^ 2 = (Fintype.card F : ℤ) - 1 := by
  simp_rw [chi_sq]
  have h : ∀ t : F, (if t = 0 then (0 : ℤ) else 1) = 1 - if t = 0 then 1 else 0 := by
    intro t
    split_ifs <;> ring
  rw [sum_congr rfl (fun t _ => h t), sum_sub_distrib]
  simp

theorem jacobsthal {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (hm : quadraticChar F (-1) = 1) (r : F) (hr : quadraticChar F r = -1) :
    phi F 1 ^ 2 + phi F r ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have hA := fiber hF (fun a => phi F a ^ 2)
  have hB := fiber2 hF r hr (fun a => phi F a ^ 2)
  have hsum : (∑ t : F, phi F (t ^ 2) ^ 2) + (∑ t : F, phi F (t ^ 2 * r) ^ 2) =
      2 * ∑ a : F, phi F a ^ 2 := by
    rw [hA, hB, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  have hl1 : ∑ t : F, phi F (t ^ 2) ^ 2 = ((Fintype.card F : ℤ) - 1) * phi F 1 ^ 2 := by
    rw [← chi_sq_sum, sum_mul]
    apply sum_congr rfl
    intro t _
    rw [show t ^ 2 = t ^ 2 * 1 by ring, phi_scale hF]
    ring
  have hl2 : ∑ t : F, phi F (t ^ 2 * r) ^ 2 = ((Fintype.card F : ℤ) - 1) * phi F r ^ 2 := by
    rw [← chi_sq_sum, sum_mul]
    apply sum_congr rfl
    intro t _
    rw [phi_scale hF]
    ring
  rw [hl1, hl2, sumsq hF hm] at hsum
  have hq : (1 : ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq' : (Fintype.card F : ℤ) - 1 ≠ 0 := by omega
  apply mul_left_cancel₀ hq'
  linear_combination hsum

theorem count_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    ((univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card : ℤ) =
      Fintype.card F + phi F (-1) := by
  rw [natCast_card_filter, Fintype.sum_prod_type]
  unfold phi
  have h : ∀ x : F, ∑ y : F, (if y ^ 2 = x ^ 3 - x then (1 : ℤ) else 0) =
      1 + quadraticChar F (x * (x ^ 2 + -1)) := by
    intro x
    have hc := quadraticChar_card_sqrts hF (x ^ 3 - x)
    rw [Set.toFinset_ofPred] at hc
    rw [sum_boole, hc, show x * (x ^ 2 + -1) = x ^ 3 - x by ring]
    ring
  simp only at h ⊢
  rw [sum_congr rfl (fun x _ => h x), sum_add_distrib]
  simp

theorem phi_inert {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hm : quadraticChar F (-1) = -1) : phi F (-1) = 0 := by
  have h : phi F (-1) = - phi F (-1) := by
    unfold phi
    rw [← sum_neg_distrib]
    apply Fintype.sum_bijective (fun x => -x) neg_involutive.bijective
    intro x
    rw [show -x * ((-x) ^ 2 + -1) = -1 * (x * (x ^ 2 + -1)) by ring, map_mul (quadraticChar F) (-1), hm]
    ring
  omega

theorem zmod4_aux : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 = 0 → (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) := by
  decide

theorem two_dvd_of_zmod4 (S : ℤ) (h : (S : ZMod 4) = 0 ∨ (S : ZMod 4) = 2) : (2 : ℤ) ∣ S := by
  rcases h with h | h
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd S 4).1 h
    omega
  · have h' : ((S - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (S - 2) 4).1 h'
    omega

theorem count_zmod (p : ℕ) [Fact p.Prime] :
    (ptCount p : ℤ) =
      ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card : ℤ) := by
  unfold ptCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end OMA.P_mo_338880

open OMA.P_mo_338880 in
theorem OMA.solution : type_of% @OMA.S_mo_338880.main := by
  intro p hp
  have := Fact.mk hp
  constructor
  · intro h1
    have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hm : quadraticChar (ZMod p) (-1) = 1 := by
      rw [quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one hF
    have hJ := jacobsthal hF hm r hr
    rw [ZMod.card] at hJ
    obtain ⟨s, hs⟩ := (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).1 hm
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hs
      exact neg_ne_zero.2 one_ne_zero hs
    have hS : phi (ZMod p) (-1) = quadraticChar (ZMod p) s * phi (ZMod p) 1 := by
      rw [← phi_scale hF, show s ^ 2 * 1 = s * s by ring, ← hs]
    have hSA : phi (ZMod p) (-1) ^ 2 = phi (ZMod p) 1 ^ 2 := by
      rw [hS, mul_pow, quadraticChar_sq_one hs0, one_mul]
    set S := phi (ZMod p) (-1) with hSdef
    set B := phi (ZMod p) r with hBdef
    have h4 : ((S : ZMod 4)) ^ 2 + ((B : ZMod 4)) ^ 2 = 0 := by
      have : S ^ 2 + B ^ 2 = 4 * (p : ℤ) := by rw [hSA]; exact hJ
      have h' := congrArg (Int.cast : ℤ → ZMod 4) this
      push_cast at h'
      rw [h']
      rw [show (4 : ZMod 4) = 0 by rfl, zero_mul]
    obtain ⟨hS4, hB4⟩ := zmod4_aux _ _ h4
    obtain ⟨c, hc⟩ := two_dvd_of_zmod4 S hS4
    obtain ⟨d, hd⟩ := two_dvd_of_zmod4 B hB4
    refine ⟨-c, d, ?_, ?_⟩
    · have h4' : 4 * ((-c) ^ 2 + d ^ 2) = 4 * (p : ℤ) := by
        linear_combination hSA + hJ - (S + 2 * c) * hc - (B + 2 * d) * hd
      linarith
    · rw [count_zmod, count_eq hF, ZMod.card, ← hSdef, hc]
      ring
  · intro h3
    have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hm : quadraticChar (ZMod p) (-1) = -1 := by
      rw [quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_three_mod_four h3]
    have hc := count_eq hF (F := ZMod p)
    rw [phi_inert hm, ZMod.card, add_zero, ← count_zmod] at hc
    omega
