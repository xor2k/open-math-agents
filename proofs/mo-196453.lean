import OMAStatements.S_mo_196453
import Mathlib

namespace OMA.H
open OMA.S_mo_196453 Complex

lemma rf_eq (y : ℝ) (z w : ℂ) : riemannForm y z w = (z.im * w.re - z.re * w.im) / y := by
  unfold riemannForm hermForm
  simp [Complex.div_ofReal_im]
  ring

lemma rf_add_left (y : ℝ) (a b w : ℂ) : riemannForm y (a + b) w = riemannForm y a w + riemannForm y b w := by
  simp only [rf_eq]; simp; ring

lemma rf_add_right (y : ℝ) (a b w : ℂ) : riemannForm y w (a + b) = riemannForm y w a + riemannForm y w b := by
  simp only [rf_eq]; simp; ring

lemma rf_nat_left (y : ℝ) (n : ℕ) (a w : ℂ) : riemannForm y ((n : ℂ) * a) w = n * riemannForm y a w := by
  simp only [rf_eq]; simp; ring

lemma rf_nat_right (y : ℝ) (n : ℕ) (a w : ℂ) : riemannForm y w ((n : ℂ) * a) = n * riemannForm y w a := by
  simp only [rf_eq]; simp; ring

lemma rf_div_left (y : ℝ) (n : ℕ) (a w : ℂ) : riemannForm y (a / (n : ℂ)) w = riemannForm y a w / n := by
  simp only [rf_eq]; simp [Complex.div_natCast_re, Complex.div_natCast_im]; ring

lemma rf_neg_left (y : ℝ) (a w : ℂ) : riemannForm y (-a) w = - riemannForm y a w := by
  unfold riemannForm hermForm; simp; ring

lemma rf_self (y : ℝ) (a : ℂ) : riemannForm y a a = 0 := by
  simp only [rf_eq]; ring

lemma rf_swap (y : ℝ) (a b : ℂ) : riemannForm y a b = - riemannForm y b a := by
  simp only [rf_eq]; ring

lemma rf_lat (τ : ℂ) (h : τ.im ≠ 0) (m1 k1 m2 k2 : ℤ) :
    riemannForm τ.im (latticePt τ m1 k1) (latticePt τ m2 k2) = ((k1 * m2 - m1 * k2 : ℤ) : ℝ) := by
  simp only [rf_eq, latticePt]; simp; field_simp; ring

lemma rf_int (τ : ℂ) (h : τ.im ≠ 0) (a b : ℂ) (ha : IsLattice τ a) (hb : IsLattice τ b) :
    ∃ k : ℤ, riemannForm τ.im a b = k := by
  obtain ⟨m1, k1, rfl⟩ := ha
  obtain ⟨m2, k2, rfl⟩ := hb
  exact ⟨_, rf_lat τ h m1 k1 m2 k2⟩

lemma ex_one (r : ℝ) (k : ℤ) (h : r = k) : cexp (-2 * (Real.pi : ℂ) * I * (r : ℂ)) = 1 := by
  rw [← exp_int_mul_two_pi_mul_I (-k), h]; congr 1; push_cast; ring

lemma aj_one (τ P ω : ℂ) (h : ∃ k : ℤ, riemannForm τ.im P ω = k) : ajChar τ P ω = 1 := by
  obtain ⟨k, hk⟩ := h; exact ex_one _ k hk

lemma aj_add_left (τ a b w : ℂ) : ajChar τ (a + b) w = ajChar τ a w * ajChar τ b w := by
  unfold ajChar; rw [rf_add_left, ← exp_add]; congr 1; push_cast; ring

lemma aj_add_right (τ a b w : ℂ) : ajChar τ w (a + b) = ajChar τ w a * ajChar τ w b := by
  unfold ajChar; rw [rf_add_right, ← exp_add]; congr 1; push_cast; ring

lemma aj_pow_left (τ a w : ℂ) (n : ℕ) : ajChar τ a w ^ n = ajChar τ ((n : ℂ) * a) w := by
  unfold ajChar; rw [rf_nat_left, ← exp_nat_mul]; congr 1; push_cast; ring

lemma aj_pow_right (τ a w : ℂ) (n : ℕ) : ajChar τ w a ^ n = ajChar τ w ((n : ℂ) * a) := by
  unfold ajChar; rw [rf_nat_right, ← exp_nat_mul]; congr 1; push_cast; ring

lemma aj_neg (τ a w : ℂ) : ajChar τ (-a) w = starRingEnd ℂ (ajChar τ a w) := by
  unfold ajChar; rw [← exp_conj, rf_neg_left]; congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

lemma herm_key (y : ℝ) (a b : ℂ) :
    hermForm y a b - hermForm y b a = 2 * I * (riemannForm y a b : ℂ) := by
  apply Complex.ext <;> simp [hermForm, riemannForm, Complex.div_ofReal_im, Complex.div_ofReal_re] <;> ring

lemma lat_sub (τ a b : ℂ) (ha : IsLattice τ a) (hb : IsLattice τ b) : IsLattice τ (a - b) := by
  obtain ⟨m1, k1, rfl⟩ := ha
  obtain ⟨m2, k2, rfl⟩ := hb
  exact ⟨m1 - m2, k1 - k2, by simp [latticePt]; ring⟩

lemma lat_nat (τ a : ℂ) (n : ℕ) (ha : IsLattice τ a) : IsLattice τ ((n : ℂ) * a) := by
  obtain ⟨m1, k1, rfl⟩ := ha
  exact ⟨n * m1, n * k1, by simp [latticePt]; ring⟩

lemma aj_congr (τ : ℂ) (hy0 : τ.im ≠ 0) (P P' ω : ℂ) (h : IsLattice τ (P - P'))
    (hω : IsLattice τ ω) : ajChar τ P ω = ajChar τ P' ω := by
  have e : P = (P - P') + P' := by ring
  conv_lhs => rw [e]
  rw [aj_add_left, aj_one _ _ _ (rf_int τ hy0 _ _ h hω), one_mul]

theorem part1 : Part1 := by
  intro x y hy τ
  have hτ : τ.im = y := rfl
  have hy0 : τ.im ≠ 0 := by rw [hτ]; exact hy.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    unfold hermForm
    rw [Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_pos (Complex.normSq_pos.2 hz) hy
  · intro m1 k1 m2 k2; exact rf_lat τ hy0 m1 k1 m2 k2
  · rw [rf_eq]; simp [τ, hy.ne']
  · rw [rf_eq]; simp [τ, hy.ne']
  · intro χ0 hχ
    refine ⟨?_, ?_⟩
    · intro ω1 ω2 z h1 h2
      obtain ⟨k, hk⟩ := rf_int τ hy0 ω1 ω2 h1 h2
      have key := herm_key τ.im ω1 ω2
      have hk' : ((riemannForm τ.im ω1 ω2 : ℝ) : ℂ) = (k : ℂ) := by rw [hk]; push_cast; rfl
      unfold ahFactor
      rw [hχ.2 ω1 ω2 h1 h2]
      have hE : cexp ((Real.pi : ℂ) * I * (riemannForm τ.im ω1 ω2 : ℂ)) *
          cexp ((Real.pi : ℂ) * hermForm τ.im z (ω1 + ω2) + (Real.pi : ℂ) / 2 * hermForm τ.im (ω1 + ω2) (ω1 + ω2))
          = cexp ((Real.pi : ℂ) * hermForm τ.im (z + ω2) ω1 + (Real.pi : ℂ) / 2 * hermForm τ.im ω1 ω1) *
            cexp ((Real.pi : ℂ) * hermForm τ.im z ω2 + (Real.pi : ℂ) / 2 * hermForm τ.im ω2 ω2) := by
        rw [← exp_add, ← exp_add, exp_eq_exp_iff_exists_int]
        refine ⟨k, ?_⟩
        unfold hermForm at key ⊢
        simp only [map_add]
        linear_combination ((Real.pi : ℂ) / 2) * key + 2 * (Real.pi : ℂ) * I * hk'
      linear_combination χ0 ω1 * χ0 ω2 * hE
    · intro P ω z hω
      unfold ahFactor ajFactor
      rw [div_eq_iff (mul_ne_zero (hχ.1 ω hω) (exp_ne_zero _)), mul_left_comm (cexp _), ← exp_add]
      congr 1; congr 1; unfold hermForm; ring
  · intro P
    refine ⟨fun z => cexp ((Real.pi : ℂ) * hermForm τ.im z P), fun z => exp_ne_zero _, ?_⟩
    intro ω z hω
    have key := herm_key τ.im P ω
    unfold ajFactor ajChar
    beta_reduce
    rw [← exp_sub, ← exp_add]
    refine congrArg Complex.exp ?_
    unfold hermForm at key ⊢
    linear_combination (Real.pi : ℂ) * key
  · intro P P' ω h hω; exact aj_congr τ hy0 P P' ω h hω
  · intro n P ω hP hω
    rw [aj_pow_left]; exact aj_one _ _ _ (rf_int τ hy0 _ _ hP hω)

theorem part2 : Part2 := by
  intro τ n χ hmul hlat
  have hpow : ∀ (m : ℕ) w, χ w ^ (m+1) = χ (((m+1 : ℕ) : ℂ) * w) := by
    intro m w
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← hmul]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x c s hc; unfold odaComposite odaPairing; field_simp
  · intro x x' h; unfold odaPairing
    rw [show (n:ℂ) * x = n * x' + n * (x - x') by ring, hmul, hlat _ h, mul_one]
  · intro x1 x2; unfold odaPairing; rw [mul_add, hmul]
  · intro x hx; unfold odaPairing
    rcases n with _ | m
    · simp
    · rw [hpow]; exact hlat _ hx

theorem part3 : Part3 := by
  intro x y hy τ n hn
  have hτ : τ.im = y := rfl
  have hy0 : τ.im ≠ 0 := by rw [hτ]; exact hy.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ∀ a₁ b₁ a₂ b₂ : ℤ, weilPairing τ n (((a₁ : ℂ) + (b₁ : ℂ) * τ) / (n : ℂ))
      (((a₂ : ℂ) + (b₂ : ℂ) * τ) / (n : ℂ)) =
      cexp (-2 * (Real.pi : ℂ) * I * (((a₁ * b₂ - a₂ * b₁ : ℤ) : ℂ) / (n : ℂ))) := by
    intro a1 b1 a2 b2
    unfold weilPairing odaPairing ajChar
    rw [show (n:ℂ) * ((a1 + b1 * τ) / n) = latticePt τ a1 b1 by unfold latticePt; field_simp,
      show ((a2:ℂ) + b2 * τ) = latticePt τ a2 b2 from rfl, rf_div_left, rf_lat τ hy0]
    congr 1; push_cast; ring
  refine ⟨h1, ?_, ?_⟩
  · intro a b
    rw [show (b:ℂ) / n * τ = (((0:ℤ):ℂ) + (b:ℂ) * τ) / n by push_cast; ring,
      show (a:ℂ) / n = ((a:ℂ) + ((0:ℤ):ℂ) * τ) / n by simp, h1]
    congr 1; push_cast; ring
  · intro a b
    unfold weilPairing odaPairing
    exact aj_neg _ _ _

theorem part4 : Part4 := by
  intro x y hy τ n hn
  have hτ : τ.im = y := rfl
  have hy0 : τ.im ≠ 0 := by rw [hτ]; exact hy.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P1 P1' P2; unfold weilPairing odaPairing; rw [mul_add, aj_add_right]
  · intro P1 P2 P2'; unfold weilPairing odaPairing; rw [aj_add_left]
  · intro P; unfold weilPairing odaPairing; apply aj_one
    exact ⟨0, by rw [rf_nat_right, rf_self]; simp⟩
  · intro P1 P2; unfold weilPairing odaPairing ajChar
    rw [← exp_add]
    convert ex_one (riemannForm τ.im P2 (n * P1) + riemannForm τ.im P1 (n * P2)) 0
      (by rw [rf_nat_right, rf_nat_right, rf_swap τ.im P1 P2]; simp) using 2
    push_cast; ring
  · intro P1 P1' P2 P2' h1 h2 h1' h2'
    unfold weilPairing odaPairing
    have e1 : (n:ℂ) * P1 = n * P1' + n * (P1 - P1') := by ring
    have hl : IsLattice τ ((n:ℂ) * P1') := by
      have := lat_sub τ _ _ h1 (lat_nat τ _ n h1')
      rwa [show (n:ℂ) * P1 - n * (P1 - P1') = n * P1' by ring] at this
    rw [e1, aj_add_right, ← aj_pow_right τ (P1 - P1') P2 n, aj_pow_left τ P2 (P1 - P1') n,
      aj_one τ _ _ (rf_int τ hy0 _ _ h2 h1'), mul_one]
    exact aj_congr τ hy0 P2 P2' _ h2' hl
  · intro P1 P2 h1 h2
    unfold weilPairing odaPairing
    rw [aj_pow_left]; exact aj_one _ _ _ (rf_int τ hy0 _ _ h2 h1)
  · intro a b h
    have hQ1 := h (1 / n) ⟨1, 0, by unfold latticePt; field_simp; simp⟩
    have hQ2 := h (τ / n) ⟨0, 1, by unfold latticePt; field_simp; simp⟩
    unfold weilPairing odaPairing ajChar at hQ1 hQ2
    rw [show (n:ℂ) * ((a + b * τ) / n) = latticePt τ a b by unfold latticePt; field_simp] at hQ1 hQ2
    rw [show (1:ℂ) / n = latticePt τ 1 0 / n by unfold latticePt; simp, rf_div_left,
      rf_lat τ hy0] at hQ1
    rw [show τ / n = latticePt τ 0 1 / n by unfold latticePt; simp, rf_div_left,
      rf_lat τ hy0] at hQ2
    rw [Complex.exp_eq_one_iff] at hQ1 hQ2
    obtain ⟨k1, hk1⟩ := hQ1
    obtain ⟨k2, hk2⟩ := hQ2
    push_cast at hk1 hk2
    have hinv : (n:ℂ) * (n:ℂ)⁻¹ = 1 := mul_inv_cancel₀ hn0
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hb0 : (2 * (Real.pi : ℂ) * I) * ((b : ℂ) - k1 * n) = 0 := by
      linear_combination (n:ℂ) * hk1 - 2 * (Real.pi : ℂ) * I * b * hinv
    have ha0 : (2 * (Real.pi : ℂ) * I) * ((a : ℂ) + k2 * n) = 0 := by
      linear_combination -(n:ℂ) * hk2 - 2 * (Real.pi : ℂ) * I * a * hinv
    have hb : (b : ℂ) = k1 * n := by
      have := (mul_eq_zero.1 hb0).resolve_left hpi; linear_combination this
    have ha : (a : ℂ) = -k2 * n := by
      have := (mul_eq_zero.1 ha0).resolve_left hpi; linear_combination this
    refine ⟨-k2, k1, ?_⟩
    rw [div_eq_iff hn0]; unfold latticePt; rw [ha, hb]; push_cast; ring

end OMA.H

theorem OMA.solution : type_of% @OMA.S_mo_196453.main :=
  ⟨OMA.H.part1, OMA.H.part2, OMA.H.part3, OMA.H.part4⟩
