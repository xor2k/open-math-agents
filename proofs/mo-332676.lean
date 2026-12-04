import OMAStatements.S_mo_332676
open OMA.S_mo_332676

namespace MO332676Proof

lemma polar_eq (x y : V) :
    q (x + y) - q x - q y = x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2 := by
  simp only [q, Pi.add_apply]
  ring

lemma hyper_eq (h x : V) :
    hyper h x =
      h 0 * x 0 + (h 1 * x 1 + (h 2 * x 2 + (h 3 * x 3 + h 4 * x 4))) := by
  simp only [hyper, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

lemma hyper_smul (h x : V) (c : ℂ) : hyper h (c • x) = c * hyper h x := by
  simp only [hyper, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma first_coords (x : V) (a b c : ℂ)
    (ha : q (x + ![1, 0, 0, 0, a]) - q x - q ![1, 0, 0, 0, a] = 0)
    (hb : q (x + ![0, 1, 0, 0, b]) - q x - q ![0, 1, 0, 0, b] = 0)
    (hc : q (x + ![0, 0, 1, 0, c]) - q x - q ![0, 0, 1, 0, c] = 0) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [polar_eq] at ha hb hc
  exact ⟨by simpa using hb, by simpa using ha, by simpa using hc⟩

lemma singular_of_coords {W : Set V} {x : V} (hx : x ≠ 0) (hxW : x ∈ W)
    (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) : singularOn W x := by
  refine ⟨hx, hxW, by simp [q, h0, h1, h2], ?_⟩
  intro y hy
  simp [polar_eq, h0, h1, h2]

lemma test_mem (h : V) (hh : h 4 ≠ 0) (a b c d : ℂ) :
    hyper h ![a, b, c, d, -(h 0 * a + h 1 * b + h 2 * c + h 3 * d) / h 4] = 0 := by
  rw [hyper_eq]
  change h 0 * a + (h 1 * b + (h 2 * c +
    (h 3 * d + h 4 * (-(h 0 * a + h 1 * b + h 2 * c + h 3 * d) / h 4)))) = 0
  field_simp [hh]; ring

lemma chart (h : V) (hh : h 4 ≠ 0) :
    ∃ p : V, p ≠ 0 ∧ ∀ x, singularOn {v | hyper h v = 0} x ↔
      ∃ c : ℂ, c ≠ 0 ∧ x = c • p := by
  let p : V := ![0, 0, 0, 1, -(h 3) / h 4]
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = 0 := rfl
  have hp2 : p 2 = 0 := rfl
  have hp3 : p 3 = 1 := rfl
  have hp4 : p 4 = -(h 3) / h 4 := rfl
  have hpm : hyper h p = 0 := by
    rw [hyper_eq, hp0, hp1, hp2, hp3, hp4]
    field_simp [hh]; ring
  have hpn : p ≠ 0 := by
    intro he
    have H := congrFun he 3
    change (1 : ℂ) = 0 at H
    exact one_ne_zero H
  refine ⟨p, hpn, ?_⟩
  intro x
  constructor
  · rintro ⟨hx, hxH, _, hpol⟩
    change hyper h x = 0 at hxH
    obtain ⟨h0, h1, h2⟩ := first_coords x _ _ _
      (hpol _ (test_mem h hh 1 0 0 0))
      (hpol _ (test_mem h hh 0 1 0 0))
      (hpol _ (test_mem h hh 0 0 1 0))
    have hhx : h 3 * x 3 + h 4 * x 4 = 0 := by
      simpa [hyper_eq, h0, h1, h2] using hxH
    have hx4 : x 4 = x 3 * (-(h 3) / h 4) := by
      rw [← mul_div_assoc, eq_div_iff hh]
      linear_combination hhx
    have hxe : x = x 3 • p := by
      funext i
      fin_cases i
      · change x 0 = x 3 * p 0
        simp [h0, hp0]
      · change x 1 = x 3 * p 1
        simp [h1, hp1]
      · change x 2 = x 3 * p 2
        simp [h2, hp2]
      · change x 3 = x 3 * p 3
        simp [hp3]
      · exact hx4
    exact ⟨x 3, fun he => hx (by simpa [he] using hxe), hxe⟩
  · rintro ⟨c, hc, rfl⟩
    apply singular_of_coords (smul_ne_zero hc hpn)
    · change hyper h (c • p) = 0
      rw [hyper_smul, hpm, mul_zero]
    · change c * p 0 = 0
      simp [hp0]
    · change c * p 1 = 0
      simp [hp1]
    · change c * p 2 = 0
      simp [hp2]

end MO332676Proof

open MO332676Proof

theorem OMA.solution : type_of% @OMA.S_mo_332676.main := by
  refine ⟨?_, ?_, chart⟩
  · intro x
    constructor
    · rintro ⟨hx, _, _, hpol⟩
      exact ⟨hx, first_coords x 0 0 0 (hpol _ (Set.mem_univ _))
        (hpol _ (Set.mem_univ _)) (hpol _ (Set.mem_univ _))⟩
    · rintro ⟨hx, h0, h1, h2⟩
      exact singular_of_coords hx (Set.mem_univ _) h0 h1 h2
  · intro h _
    by_cases hh : h 4 = 0
    · let x : V := ![0, 0, 0, 0, 1]
      have hxn : x ≠ 0 := by
        intro he
        have H := congrFun he 4
        change (1 : ℂ) = 0 at H
        exact one_ne_zero H
      refine ⟨x, singular_of_coords hxn ?_ rfl rfl rfl⟩
      change hyper h x = 0
      rw [hyper_eq]
      change h 0 * 0 + (h 1 * 0 + (h 2 * 0 + (h 3 * 0 + h 4 * 1))) = 0
      simp [hh]
    · obtain ⟨p, _, hp⟩ := chart h hh
      exact ⟨p, (hp p).2 ⟨1, one_ne_zero, (one_smul ℂ p).symm⟩⟩
