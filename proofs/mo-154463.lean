import OMAStatements.S_mo_154463
import Mathlib

open OMA.S_mo_154463

private lemma bb_symm (m : ℕ) (x y : Fin (3 + m) → ℝ) :
    ((∑ i : Fin 3, x (Fin.castAdd m i) * y (Fin.castAdd m i)) -
      (∑ j : Fin m, x (Fin.natAdd 3 j) * y (Fin.natAdd 3 j))) =
    ((∑ i : Fin 3, y (Fin.castAdd m i) * x (Fin.castAdd m i)) -
      (∑ j : Fin m, y (Fin.natAdd 3 j) * x (Fin.natAdd 3 j))) := by
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma bb_lin_comb (m : ℕ) (a b c d : ℝ) (u v h w : Fin (3 + m) → ℝ)
    (huu : (∑ i : Fin 3, u (Fin.castAdd m i) * u (Fin.castAdd m i)) - (∑ j : Fin m, u (Fin.natAdd 3 j) * u (Fin.natAdd 3 j)) =
      (∑ i : Fin 3, v (Fin.castAdd m i) * v (Fin.castAdd m i)) - (∑ j : Fin m, v (Fin.natAdd 3 j) * v (Fin.natAdd 3 j)))
    (huv : (∑ i : Fin 3, u (Fin.castAdd m i) * v (Fin.castAdd m i)) - (∑ j : Fin m, u (Fin.natAdd 3 j) * v (Fin.natAdd 3 j)) = 0)
    (huh : (∑ i : Fin 3, u (Fin.castAdd m i) * h (Fin.castAdd m i)) - (∑ j : Fin m, u (Fin.natAdd 3 j) * h (Fin.natAdd 3 j)) = 0)
    (hvh : (∑ i : Fin 3, v (Fin.castAdd m i) * h (Fin.castAdd m i)) - (∑ j : Fin m, v (Fin.natAdd 3 j) * h (Fin.natAdd 3 j)) = 0)
    (huw : (∑ i : Fin 3, u (Fin.castAdd m i) * w (Fin.castAdd m i)) - (∑ j : Fin m, u (Fin.natAdd 3 j) * w (Fin.natAdd 3 j)) = 0)
    (hvw : (∑ i : Fin 3, v (Fin.castAdd m i) * w (Fin.castAdd m i)) - (∑ j : Fin m, v (Fin.natAdd 3 j) * w (Fin.natAdd 3 j)) = 0)
    (hhw : (∑ i : Fin 3, h (Fin.castAdd m i) * w (Fin.castAdd m i)) - (∑ j : Fin m, h (Fin.natAdd 3 j) * w (Fin.natAdd 3 j)) = 0) :
    let x : Fin (3 + m) → ℝ := fun k => a * u k + b * v k + c * h k + d * w k
    let B : (Fin (3 + m) → ℝ) → (Fin (3 + m) → ℝ) → ℝ := fun p q =>
      (∑ i : Fin 3, p (Fin.castAdd m i) * q (Fin.castAdd m i)) -
        (∑ j : Fin m, p (Fin.natAdd 3 j) * q (Fin.natAdd 3 j))
    B x x = (a ^ 2 + b ^ 2) * B u u + c ^ 2 * B h h + d ^ 2 * B w w := by
  intro x B
  have hsymm : ∀ p q, B p q = B q p := fun p q => bb_symm m p q
  have hadd_l : ∀ p q r, B (fun k => p k + q k) r = B p r + B q r := fun p q r => by
    simp only [B, add_mul, Finset.sum_add_distrib]; ring
  have hadd_r : ∀ p q r, B p (fun k => q k + r k) = B p q + B p r := fun p q r => by
    simp only [B, mul_add, Finset.sum_add_distrib]; ring
  have hsmul_l : ∀ r₀ p q, B (fun k => r₀ * p k) q = r₀ * B p q := fun r₀ p q => by
    simp only [B, mul_assoc, ← Finset.mul_sum]; ring
  have hsmul_r : ∀ r₀ p q, B p (fun k => r₀ * q k) = r₀ * B p q := fun r₀ p q => by
    have : ∀ k, p k * (r₀ * q k) = r₀ * (p k * q k) := fun k => by ring
    simp only [B, this, ← Finset.mul_sum]; ring
  have huv' : B u v = 0 := huv
  have huh' : B u h = 0 := huh
  have hvh' : B v h = 0 := hvh
  have huw' : B u w = 0 := huw
  have hvw' : B v w = 0 := hvw
  have hhw' : B h w = 0 := hhw
  have hvu : B v u = 0 := (hsymm v u).trans huv'
  have hhu : B h u = 0 := (hsymm h u).trans huh'
  have hhv : B h v = 0 := (hsymm h v).trans hvh'
  have hwu : B w u = 0 := (hsymm w u).trans huw'
  have hwv : B w v = 0 := (hsymm w v).trans hvw'
  have hwh : B w h = 0 := (hsymm w h).trans hhw'
  have hvv : B v v = B u u := huu.symm
  have hx : B x x = B (fun k => a * u k + b * v k + c * h k + d * w k)
      (fun k => a * u k + b * v k + c * h k + d * w k) := rfl
  simp only [hx, hadd_l, hadd_r, hsmul_l, hsmul_r, huv', huh', hvh', huw', hvw', hhw',
    hvu, hhu, hhv, hwu, hwv, hwh, hvv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_154463.main := by
  intro m
  let B : (Fin (3 + m) → ℝ) → (Fin (3 + m) → ℝ) → ℝ := fun x y =>
    (∑ i : Fin 3, x (Fin.castAdd m i) * y (Fin.castAdd m i)) -
      (∑ j : Fin m, x (Fin.natAdd 3 j) * y (Fin.natAdd 3 j))
  let BC : (Fin (3 + m) → ℂ) → (Fin (3 + m) → ℂ) → ℂ := fun x y =>
    (∑ i : Fin 3, x (Fin.castAdd m i) * y (Fin.castAdd m i)) -
      (∑ j : Fin m, x (Fin.natAdd 3 j) * y (Fin.natAdd 3 j))
  change (∀ (u v h : Fin (3 + m) → ℝ), BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) (fun k => (h k : ℂ)) = 0 ↔ B u h = 0 ∧ B v h = 0) ∧
    (∀ (u v : Fin (3 + m) → ℝ), (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) = 0 ∧ 0 < (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) (fun k => (u k : ℂ) - Complex.I * (v k : ℂ))).re) ↔ (B u u = B v v ∧ B u v = 0 ∧ 0 < B u u)) ∧
    (∀ (u v h w : Fin (3 + m) → ℝ), B u u = B v v → B u v = 0 → 0 < B u u → B u h = 0 → B v h = 0 → 0 < B h h → B u w = 0 → B v w = 0 → B h w = 0 → w ≠ 0 → B w w < 0) ∧
    (∀ (c : ℂ) (σ η : Fin (3 + m) → ℂ), c ≠ 0 → (BC (fun k => c * σ k) η = 0 ↔ BC σ η = 0))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) B_C(u + i v, h) = 0 <-> B(u, h) = 0 /\ B(v, h) = 0
    intro u v h
    have hre : (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) (fun k => (h k : ℂ))).re = B u h := by
      simp [BC, B, Complex.sub_re, Complex.re_sum, Complex.mul_re]
    have him : (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ)) (fun k => (h k : ℂ))).im = B v h := by
      simp [BC, B, Complex.sub_im, Complex.im_sum, Complex.mul_im]
    constructor
    · intro h0
      exact ⟨by rw [← hre, h0, Complex.zero_re], by rw [← him, h0, Complex.zero_im]⟩
    · rintro ⟨h1, h2⟩
      exact Complex.ext (by rw [hre, h1, Complex.zero_re]) (by rw [him, h2, Complex.zero_im])
  · -- (2) period domain positivity
    intro u v
    have hre1 : (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ))
        (fun k => (u k : ℂ) + Complex.I * (v k : ℂ))).re = B u u - B v v := by
      simp [BC, B, Complex.sub_re, Complex.re_sum, Complex.mul_re]; ring
    have him1 : (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ))
        (fun k => (u k : ℂ) + Complex.I * (v k : ℂ))).im = 2 * B u v := by
      have hterm : ∀ k, (((u k : ℂ) + Complex.I * (v k : ℂ)) *
          ((u k : ℂ) + Complex.I * (v k : ℂ))).im = 2 * (u k * v k) := fun k => by
        simp [Complex.mul_im]; ring
      simp only [BC, B, Complex.sub_im, Complex.im_sum, hterm, ← Finset.mul_sum]
      ring
    have hre2 : (BC (fun k => (u k : ℂ) + Complex.I * (v k : ℂ))
        (fun k => (u k : ℂ) - Complex.I * (v k : ℂ))).re = B u u + B v v := by
      have hterm : ∀ k, (((u k : ℂ) + Complex.I * (v k : ℂ)) *
          ((u k : ℂ) - Complex.I * (v k : ℂ))).re = u k * u k + v k * v k := fun k => by
        simp [Complex.mul_re]
      simp only [BC, B, Complex.sub_re, Complex.re_sum, hterm, Finset.sum_add_distrib]
      ring
    constructor
    · rintro ⟨h0, hpos⟩
      have h1 : B u u - B v v = 0 := by rw [← hre1, h0, Complex.zero_re]
      have h2 : 2 * B u v = 0 := by rw [← him1, h0, Complex.zero_im]
      rw [hre2] at hpos
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨heq, horth, hpos⟩
      refine ⟨Complex.ext ?_ ?_, ?_⟩
      · rw [hre1, heq, sub_self, Complex.zero_re]
      · rw [him1, horth, mul_zero, Complex.zero_im]
      · rw [hre2, ← heq]; linarith
  · -- (3) Hodge index theorem on span{u, v, h}^perp
    intro u v h w huu huv hu_pos huh hvh hh_pos huw hvw hhw hw_ne
    by_contra hnot
    push Not at hnot
    let T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := {
      toFun := fun c i =>
        c 0 * u (Fin.castAdd m i) + c 1 * v (Fin.castAdd m i) +
          c 2 * h (Fin.castAdd m i) + c 3 * w (Fin.castAdd m i)
      map_add' := fun c d => funext fun i => by simp only [Pi.add_apply]; ring
      map_smul' := fun r c => funext fun i => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    }
    have hnot_inj : ¬ Function.Injective T := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp at hle
    have hker_ne : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ T c = 0 := by
      by_contra hall
      push Not at hall
      apply hnot_inj
      intro c₁ c₂ heq
      have hsub : T (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
      by_contra hne
      exact hall (c₁ - c₂) (sub_ne_zero.mpr hne) hsub
    rcases hker_ne with ⟨c, hc_ne, hTc⟩
    let x : Fin (3 + m) → ℝ := fun k => c 0 * u k + c 1 * v k + c 2 * h k + c 3 * w k
    have hpos_part : ∑ i : Fin 3, x (Fin.castAdd m i) * x (Fin.castAdd m i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hi : x (Fin.castAdd m i) = 0 := congr_fun hTc i
        simp [hi]
    have hBx_le : B x x ≤ 0 := by
      have hneg_nn : 0 ≤ ∑ j : Fin m, x (Fin.natAdd 3 j) * x (Fin.natAdd 3 j) :=
        Finset.sum_nonneg fun j _ => mul_self_nonneg _
      change (∑ i : Fin 3, x (Fin.castAdd m i) * x (Fin.castAdd m i)) -
        (∑ j : Fin m, x (Fin.natAdd 3 j) * x (Fin.natAdd 3 j)) ≤ 0
      linarith
    have hBx_eq : B x x = (c 0 ^ 2 + c 1 ^ 2) * B u u + c 2 ^ 2 * B h h + c 3 ^ 2 * B w w :=
      bb_lin_comb m (c 0) (c 1) (c 2) (c 3) u v h w huu huv huh hvh huw hvw hhw
    have h0_nn : 0 ≤ (c 0 ^ 2 + c 1 ^ 2) * B u u := by positivity
    have h2_nn : 0 ≤ c 2 ^ 2 * B h h := by positivity
    have h3_nn : 0 ≤ c 3 ^ 2 * B w w := by positivity
    have hBx_zero : B x x = 0 := le_antisymm hBx_le (by linarith)
    have h0_zero : (c 0 ^ 2 + c 1 ^ 2) * B u u = 0 := by linarith
    have h2_zero : c 2 ^ 2 * B h h = 0 := by linarith
    have hc01 : c 0 ^ 2 + c 1 ^ 2 = 0 := (mul_eq_zero.mp h0_zero).resolve_right hu_pos.ne'
    have hc0 : c 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (c 0), sq_nonneg (c 1)])
    have hc1 : c 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (c 0), sq_nonneg (c 1)])
    have hc2 : c 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2_zero).resolve_right hh_pos.ne')
    have hc3 : c 3 ≠ 0 := by
      intro h3
      apply hc_ne
      funext i
      fin_cases i <;> assumption
    have hneg_zero : ∑ j : Fin m, x (Fin.natAdd 3 j) * x (Fin.natAdd 3 j) = 0 := by
      have hBx' : (∑ i : Fin 3, x (Fin.castAdd m i) * x (Fin.castAdd m i)) -
          (∑ j : Fin m, x (Fin.natAdd 3 j) * x (Fin.natAdd 3 j)) = 0 := hBx_zero
      linarith
    have hx_zero : ∀ k : Fin (3 + m), x k = 0 := by
      intro k
      by_cases hk : k.val < 3
      · let i : Fin 3 := ⟨k.val, hk⟩
        have hkeq : k = Fin.castAdd m i := Fin.ext rfl
        rw [hkeq]
        exact congr_fun hTc i
      · let j : Fin m := ⟨k.val - 3, by omega⟩
        have hkeq : k = Fin.natAdd 3 j := Fin.ext (by simp [j]; omega)
        rw [hkeq]
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => mul_self_nonneg (x (Fin.natAdd 3 r)))).mp
          hneg_zero j (Finset.mem_univ j)
        exact mul_self_eq_zero.mp hsq
    apply hw_ne
    funext k
    have hxk := hx_zero k
    have hxw : c 3 * w k = 0 := by
      change c 0 * u k + c 1 * v k + c 2 * h k + c 3 * w k = 0 at hxk
      rw [hc0, hc1, hc2] at hxk
      linarith
    exact (mul_eq_zero.mp hxw).resolve_left hc3
  · -- (4) projective scaling invariance
    intro c σ η hc
    have hscale : BC (fun k => c * σ k) η = c * BC σ η := by
      simp only [BC, mul_assoc, ← Finset.mul_sum]
      ring
    rw [hscale]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hc, fun h => by rw [h, mul_zero]⟩
