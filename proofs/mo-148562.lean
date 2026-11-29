import OMAStatements.S_mo_148562
import Mathlib

/-!
Proof of the claim of MathOverflow question 148562 (the dump of the page has no answer, none
was accepted, later answers were not available).

Sketch. Collect coefficients: `p = sin(n0 θ) + ∑_{m ≤ N} c m r^m sin(m θ)` with `c N > 0`,
`c ≥ 0`, `n0 < N`, and likewise `c'`, `N'` for the second polynomial.
* If `N ≠ N'`, take `θ = 2π/(N+N')`: then `sin(N' θ) = -sin(N θ) ≠ 0`, and for large `r` the
  two polynomials have the signs of their top terms, which are opposite.
* If `N = N'`, put `lam = c' N / c N`. Then `Q = p' - lam p` has degree `< N` in `r`, with
  coefficients `E m * S θ m` (`S` a sine value). If all `E m` vanish then `lam = 1` and `p = p'`.
  Otherwise let `M` be the top index with `E M ≠ 0`. For `θ = π/N + t` with small `t > 0` all the
  sines `sin(k θ)`, `1 ≤ k < N`, are at least `σ = sin(π/(2N))`, while `sin(N θ) = -sin(N t)` is
  negative and small. So `|Q| ≥ δ > 0` for `r ≥ R`, with fixed sign, uniformly in `t`; and for
  `t` small `p(R, θ) ≥ σ/2`, while `p(r, θ) → -∞`. By the intermediate value theorem `p` takes
  a small value `∓ε` at some `r ≥ R`, where `p' = lam p + Q` has the sign of `Q`: opposite signs.
-/

namespace OMA.P148562

open Finset Real

/-- The polynomial with collected coefficients. -/
noncomputable def F (n0 N : ℕ) (c : ℕ → ℝ) (r θ : ℝ) : ℝ :=
  Real.sin (n0 * θ) + ∑ m ∈ range (N + 1), c m * r ^ m * Real.sin (m * θ)

/-- Coefficient of `r^m` in `F`. -/
noncomputable def B (n0 : ℕ) (c : ℕ → ℝ) (θ : ℝ) (m : ℕ) : ℝ :=
  (if m = 0 then Real.sin (n0 * θ) else 0) + c m * Real.sin (m * θ)

theorem F_eq (n0 N : ℕ) (c : ℕ → ℝ) (r θ : ℝ) :
    F n0 N c r θ = ∑ m ∈ range (N + 1), B n0 c θ m * r ^ m := by
  unfold F B
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range (N + 1)) 0 (fun m => Real.sin (n0 * θ) * r ^ m)]
  rw [if_pos (mem_range.mpr (Nat.succ_pos N))]
  simp only [pow_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

theorem dom (M : ℕ) (Bd δ : ℝ) (hδ : 0 < δ) (hB : 0 ≤ Bd) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r → ∀ b : ℕ → ℝ, (∀ m, m < M → |b m| ≤ Bd) → δ ≤ b M →
      δ ≤ ∑ m ∈ range (M + 1), b m * r ^ m := by
  have h0 : 0 ≤ (M : ℝ) * Bd / δ := by positivity
  refine ⟨M * Bd / δ + 1, by linarith, ?_⟩
  intro r hr b hb hM
  have hr1 : 1 ≤ r := by linarith
  rw [Finset.sum_range_succ]
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simpa using hM
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have hlow : ∀ m ∈ range (k + 1), -(Bd * r ^ k) ≤ b m * r ^ m := by
    intro m hm
    have hm' : m < k + 1 := mem_range.mp hm
    have h1 := hb m hm'
    have h2 : r ^ m ≤ r ^ k := pow_le_pow_right₀ hr1 (by omega)
    have h3 : 0 < r ^ m := by positivity
    have h4 : |b m * r ^ m| ≤ Bd * r ^ k := by
      rw [abs_mul, abs_of_pos h3]
      exact mul_le_mul h1 h2 h3.le hB
    exact (abs_le.mp h4).1
  have hsum := Finset.sum_le_sum hlow
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hsum
  have hrk : 1 ≤ r ^ k := one_le_pow₀ hr1
  have hδr : ((k + 1 : ℕ) : ℝ) * Bd + δ ≤ δ * r := by
    have h5 : ((k + 1 : ℕ) : ℝ) * Bd / δ * δ = ((k + 1 : ℕ) : ℝ) * Bd := by field_simp
    have h6 : (((k + 1 : ℕ) : ℝ) * Bd / δ + 1) * δ ≤ r * δ := mul_le_mul_of_nonneg_right hr hδ.le
    linarith
  have htop : δ * (r * r ^ k) ≤ b (k + 1) * r ^ (k + 1) := by
    rw [pow_succ, mul_comm r (r ^ k)]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have h7 : δ * 1 ≤ (δ * r - ((k + 1 : ℕ) : ℝ) * Bd) * r ^ k :=
    mul_le_mul (by linarith) hrk (by norm_num) (by linarith)
  linarith

theorem big (b : ℕ → ℝ) (M : ℕ) (hb : b M ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r → 0 < b M * ∑ m ∈ range (M + 1), b m * r ^ m := by
  obtain ⟨R, hR1, hR⟩ := dom M (∑ m ∈ range M, |b M * b m|) (b M * b M) (mul_self_pos.mpr hb)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨R, hR1, fun r hr => ?_⟩
  have h1 := hR r hr (fun m => b M * b m)
    (fun m hm => Finset.single_le_sum (f := fun m => |b M * b m|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr hm)) le_rfl
  rw [Finset.mul_sum]
  have h2 : 0 < b M * b M := mul_self_pos.mpr hb
  have h3 : ∑ m ∈ range (M + 1), b M * b m * r ^ m = ∑ m ∈ range (M + 1), b M * (b m * r ^ m) :=
    Finset.sum_congr rfl fun m _ => by ring
  linarith

theorem sin_ge {a x : ℝ} (ha : 0 < a) (ha2 : a ≤ π / 2) (h1 : a ≤ x) (h2 : x ≤ π - a) :
    sin a ≤ sin x := by
  rcases le_or_gt x (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem exists_top (p : ℕ → Prop) (N : ℕ) (h : ∃ m, m < N ∧ p m) :
    ∃ M, M < N ∧ p M ∧ ∀ m, M < m → m < N → ¬ p m := by
  induction N with
  | zero => obtain ⟨m, hm, _⟩ := h; omega
  | succ N ih =>
    by_cases hN : p N
    · exact ⟨N, by omega, hN, fun m h1 h2 => by omega⟩
    · obtain ⟨m, hm, hpm⟩ := h
      have hmN : m < N := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
        · exact h
        · subst h; exact absurd hpm hN
      obtain ⟨M, hM, hpM, hmax⟩ := ih ⟨m, hmN, hpm⟩
      refine ⟨M, by omega, hpM, fun k h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact hmax k h1 h
      · subst h; exact hN

theorem step1 (n0 N N' : ℕ) (c c' : ℕ → ℝ) (hN : n0 < N) (hN' : n0 < N')
    (hc : 0 < c N) (hc' : 0 < c' N') (hne : N ≠ N') :
    ∃ r θ : ℝ, 0 < r ∧ F n0 N c r θ * F n0 N' c' r θ < 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * π / (N + N') := ⟨_, rfl⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNpos' : (0 : ℝ) < N' := by exact_mod_cast (by omega : 0 < N')
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hsum : (N : ℝ) * θ + N' * θ = 2 * π := by rw [hθ]; field_simp
  have hs' : sin (N' * θ) = - sin (N * θ) := by
    have : (N' : ℝ) * θ = 2 * π - N * θ := by linarith
    rw [this, Real.sin_two_pi_sub]
  have hNθ0 : 0 < (N : ℝ) * θ := by positivity
  have hN'θ0 : 0 < (N' : ℝ) * θ := by positivity
  have hs : sin (N * θ) ≠ 0 := by
    intro h0
    have h1 : sin (N * θ - π) = 0 := by rw [Real.sin_sub_pi, h0, neg_zero]
    have h2 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp h1
    have h3 : (N : ℝ) * θ = N' * θ := by linarith
    have h4 : (N : ℝ) = N' := mul_right_cancel₀ hθpos.ne' h3
    exact hne (by exact_mod_cast h4)
  have hBN : B n0 c θ N = c N * sin (N * θ) := by
    simp only [B, if_neg (show N ≠ 0 by omega), zero_add]
  have hBN' : B n0 c' θ N' = c' N' * sin (N' * θ) := by
    simp only [B, if_neg (show N' ≠ 0 by omega), zero_add]
  obtain ⟨R1, hR1, h1⟩ := big (B n0 c θ) N (by rw [hBN]; exact mul_ne_zero hc.ne' hs)
  obtain ⟨R2, hR2, h2⟩ := big (B n0 c' θ) N'
    (by rw [hBN', hs']; exact mul_ne_zero hc'.ne' (neg_ne_zero.mpr hs))
  refine ⟨max R1 R2, θ, by have := le_max_left R1 R2; linarith, ?_⟩
  have e1 := h1 _ (le_max_left R1 R2)
  have e2 := h2 _ (le_max_right R1 R2)
  rw [← F_eq, hBN] at e1
  rw [← F_eq, hBN', hs'] at e2
  have h3 := mul_pos e1 e2
  have h4 : 0 < sin (N * θ) * sin (N * θ) := mul_self_pos.mpr hs
  by_contra hcon
  push_neg at hcon
  have h5 : 0 < c N * c' N' * (sin (N * θ) * sin (N * θ)) := by positivity
  nlinarith [mul_nonneg h5.le hcon]

theorem step2 (n0 N : ℕ) (c c' : ℕ → ℝ) (hn0 : 1 ≤ n0) (hN : n0 < N)
    (hcn : ∀ m, 0 ≤ c m) (hc : 0 < c N) (hc' : 0 < c' N)
    (hne : ∃ r θ : ℝ, F n0 N c r θ ≠ F n0 N c' r θ) :
    ∃ r θ : ℝ, 0 < r ∧ F n0 N c r θ * F n0 N c' r θ < 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = c' N / c N := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlamc : lam * c N = c' N := by rw [hlam]; field_simp
  let E : ℕ → ℝ := fun m => if m = 0 then 1 - lam else c' m - lam * c m
  let S : ℝ → ℕ → ℝ := fun θ m => if m = 0 then sin (n0 * θ) else sin (m * θ)
  have hQ : ∀ r θ, F n0 N c' r θ - lam * F n0 N c r θ
      = ∑ m ∈ range N, E m * S θ m * r ^ m := by
    intro r θ
    rw [F_eq, F_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
    have hlast : B n0 c' θ N * r ^ N - lam * (B n0 c θ N * r ^ N) = 0 := by
      simp only [B, if_neg (show N ≠ 0 by omega), zero_add]
      rw [← hlamc]; ring
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m = 0
    · subst hm; simp [B, E, S]; ring
    · simp [B, E, S, hm]; ring
  by_cases hE : ∀ m, m < N → E m = 0
  · obtain ⟨r, θ, hrθ⟩ := hne
    apply hrθ
    have h1 := hQ r θ
    have hl1 : lam = 1 := by
      have h2 := hE 0 (by omega)
      simp only [E, if_true] at h2
      linarith
    rw [Finset.sum_eq_zero (fun m hm => by rw [hE m (mem_range.mp hm)]; ring)] at h1
    rw [hl1] at h1
    linarith
  push_neg at hE
  obtain ⟨M, hMN, hEM, hMmax⟩ := exists_top (fun m => E m ≠ 0) N hE
  have hMmax' : ∀ m, M < m → m < N → E m = 0 := fun m h1 h2 => not_not.mp (hMmax m h1 h2)
  have hQ' : ∀ r θ, F n0 N c' r θ - lam * F n0 N c r θ
      = ∑ m ∈ range (M + 1), E m * S θ m * r ^ m := by
    intro r θ
    rw [hQ]
    symm
    apply Finset.sum_subset (range_mono (by omega))
    intro m hm hm'
    rw [mem_range] at hm hm'
    rw [hMmax' m (by omega) hm]; ring
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = sin (π / (2 * N)) := ⟨_, rfl⟩
  have ha0 : 0 < π / (2 * N) := by positivity
  have ha1 : π / (2 * N) ≤ π / 2 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have hσ : 0 < σ := by
    rw [hσdef]; exact sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  obtain ⟨τ, hτ2, hτE⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ τ * E M = |E M| := by
    rcases lt_or_gt_of_ne hEM with h | h
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, by norm_num, by rw [abs_of_pos h]; ring⟩
  have hτabs : |τ| = 1 := by
    have h1 : |τ| * |τ| = 1 := by rw [abs_mul_abs_self]; exact hτ2
    nlinarith [abs_nonneg τ]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = |E M| * σ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact mul_pos (abs_pos.mpr hEM) hσ
  obtain ⟨R, hR1, hR⟩ := dom M (∑ m ∈ range N, |E m|) δ hδ
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hRpos : 0 < R := by linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min (π / (2 * N * N)) (σ / (2 * c N * R ^ N * N)) :=
    ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; apply lt_min <;> positivity
  have ht1 : t ≤ π / (2 * N * N) := by rw [htdef]; exact min_le_left _ _
  have ht2 : t ≤ σ / (2 * c N * R ^ N * N) := by rw [htdef]; exact min_le_right _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = π / N + t := ⟨_, rfl⟩
  have hNt : (N : ℝ) * t ≤ π / (2 * N) := by
    have h1 : (N : ℝ) * (π / (2 * N * N)) = π / (2 * N) := by field_simp
    have h2 := mul_le_mul_of_nonneg_left ht1 hNpos.le
    linarith
  have hNt2 : c N * R ^ N * ((N : ℝ) * t) ≤ σ / 2 := by
    have h1 : c N * R ^ N * ((N : ℝ) * (σ / (2 * c N * R ^ N * N))) = σ / 2 := by field_simp
    have h3 : 0 < c N * R ^ N * N := by positivity
    have h4 := mul_le_mul_of_nonneg_left ht2 h3.le
    have h5 : c N * R ^ N * N * (σ / (2 * c N * R ^ N * N))
        = c N * R ^ N * ((N : ℝ) * (σ / (2 * c N * R ^ N * N))) := by ring
    have h6 : c N * R ^ N * N * t = c N * R ^ N * ((N : ℝ) * t) := by ring
    linarith
  have hNθ : (N : ℝ) * θ = N * t + π := by rw [hθ]; field_simp; ring
  have hsN : sin (N * θ) = - sin (N * t) := by rw [hNθ, Real.sin_add_pi]
  have hNt0 : 0 < (N : ℝ) * t := by positivity
  have hsNt0 : 0 < sin (N * t) := sin_pos_of_pos_of_lt_pi hNt0 (by linarith [pi_pos])
  have hsNt1 : sin (N * t) ≤ N * t := (Real.sin_lt hNt0).le
  have hk : ∀ k : ℕ, 1 ≤ k → k < N → σ ≤ sin (k * θ) := by
    intro k hk1 hk2
    rw [hσdef]
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk2' : (k : ℝ) ≤ N - 1 := by
      have h1 : k + 1 ≤ N := hk2
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
      push_cast at h2; linarith
    have hθ0 : 0 < θ := by rw [hθ]; positivity
    have h4 : π / N = 2 * (π / (2 * N)) := by field_simp
    have hθlow : π / (2 * N) ≤ θ := by rw [hθ]; linarith
    apply sin_ge ha0 ha1
    · nlinarith
    · have h1 : (k : ℝ) * θ ≤ (N - 1) * θ := mul_le_mul_of_nonneg_right hk2' hθ0.le
      have h2 : ((N : ℝ) - 1) * θ = π - π / N + (N - 1) * t := by rw [hθ]; field_simp
      have h3 : ((N : ℝ) - 1) * t ≤ N * t := by nlinarith
      linarith
  have hS : ∀ m, m < N → σ ≤ S θ m ∧ |S θ m| ≤ 1 := by
    intro m hm
    by_cases h0 : m = 0
    · simp only [S, if_pos h0]; exact ⟨hk n0 hn0 hN, abs_sin_le_one _⟩
    · simp only [S, if_neg h0]; exact ⟨hk m (by omega) hm, abs_sin_le_one _⟩
  have hQlow : ∀ r, R ≤ r → δ ≤ τ * (F n0 N c' r θ - lam * F n0 N c r θ) := by
    intro r hr
    have hb1 : ∀ m, m < M → |(fun m => τ * (E m * S θ m)) m| ≤ ∑ m ∈ range N, |E m| := by
      intro m hm
      show |τ * (E m * S θ m)| ≤ _
      rw [abs_mul, abs_mul, hτabs, one_mul]
      calc |E m| * |S θ m| ≤ |E m| * 1 :=
            mul_le_mul_of_nonneg_left (hS m (by omega)).2 (abs_nonneg _)
        _ = |E m| := mul_one _
        _ ≤ _ := Finset.single_le_sum (f := fun m => |E m|) (fun _ _ => abs_nonneg _)
            (mem_range.mpr (by omega))
    have hb2 : δ ≤ (fun m => τ * (E m * S θ m)) M := by
      show δ ≤ τ * (E M * S θ M)
      rw [← mul_assoc, hτE, hδdef]
      exact mul_le_mul_of_nonneg_left (hS M hMN).1 (abs_nonneg _)
    have h1 := hR r hr (fun m => τ * (E m * S θ m)) hb1 hb2
    rw [hQ', Finset.mul_sum]
    exact h1.trans (le_of_eq (Finset.sum_congr rfl fun m _ => by ring))
  have hFR : σ / 2 ≤ F n0 N c R θ := by
    unfold F
    rw [Finset.sum_range_succ, hsN]
    have h1 : 0 ≤ ∑ m ∈ range N, c m * R ^ m * sin (m * θ) := by
      apply Finset.sum_nonneg
      intro m hm
      rw [mem_range] at hm
      by_cases h0 : m = 0
      · subst h0; simp
      · have e1 := hk m (by omega) hm
        have e2 := hcn m
        have e3 : 0 ≤ sin (m * θ) := by linarith
        positivity
    have h2 := hk n0 hn0 hN
    have h3 : c N * R ^ N * sin (N * t) ≤ c N * R ^ N * (N * t) :=
      mul_le_mul_of_nonneg_left hsNt1 (by positivity)
    have h4 : c N * R ^ N * -sin (N * t) = -(c N * R ^ N * sin (N * t)) := by ring
    linarith
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ, δ' = c N * sin (N * t) := ⟨_, rfl⟩
  have hδ' : 0 < δ' := by rw [hδ'def]; positivity
  obtain ⟨R', hR'1, hR'⟩ := dom N (∑ m ∈ range N, |B n0 c θ m|) δ' hδ'
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hFT : F n0 N c (max R R') θ ≤ -δ' := by
    have hb1 : ∀ m, m < N → |(fun m => -B n0 c θ m) m| ≤ ∑ m ∈ range N, |B n0 c θ m| := by
      intro m hm
      show |-B n0 c θ m| ≤ _
      rw [abs_neg]
      exact Finset.single_le_sum (f := fun m => |B n0 c θ m|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr hm)
    have hb2 : δ' ≤ (fun m => -B n0 c θ m) N := by
      show δ' ≤ -B n0 c θ N
      simp only [B, if_neg (show N ≠ 0 by omega), zero_add]
      rw [hsN, hδ'def]
      apply le_of_eq; ring
    have h1 := hR' (max R R') (le_max_right _ _) (fun m => -B n0 c θ m) hb1 hb2
    rw [F_eq]
    have h2 : ∑ m ∈ range (N + 1), -B n0 c θ m * (max R R') ^ m
        = -∑ m ∈ range (N + 1), B n0 c θ m * (max R R') ^ m := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [h2] at h1; linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (δ / (2 * lam)) (min δ' (σ / 2)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]; exact lt_min (by positivity) (lt_min hδ' (by positivity))
  have hε1 : lam * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * lam) := by rw [hεdef]; exact min_le_left _ _
    have h2 : lam * (δ / (2 * lam)) = δ / 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hlam0.le
    linarith
  have hε2 : ε ≤ δ' := by rw [hεdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ σ / 2 := by rw [hεdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hτε : |τ * ε| = ε := by rw [abs_mul, hτabs, one_mul, abs_of_pos hε0]
  have hcont : ContinuousOn (fun r => F n0 N c r θ) (Set.Icc R (max R R')) := by
    apply Continuous.continuousOn; unfold F; fun_prop
  have hmem : -(τ * ε) ∈ Set.Icc (F n0 N c (max R R') θ) (F n0 N c R θ) := by
    have h1 := abs_le.mp hτε.le
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨r, hr, hFr⟩ := intermediate_value_Icc' (le_max_left R R') hcont hmem
  have hr0 : 0 < r := by linarith [hr.1]
  have hq := hQlow r hr.1
  have hp := hcon r θ hr0
  have hFr' : F n0 N c r θ = -(τ * ε) := hFr
  have h1 : τ * F n0 N c r θ = -ε := by rw [hFr']; linear_combination (-ε) * hτ2
  have h2 : δ / 2 ≤ τ * F n0 N c' r θ := by
    have e1 : τ * (F n0 N c' r θ - lam * F n0 N c r θ)
        = τ * F n0 N c' r θ - lam * (τ * F n0 N c r θ) := by ring
    rw [h1] at e1
    linarith
  have h3 : (τ * F n0 N c r θ) * (τ * F n0 N c' r θ) = F n0 N c r θ * F n0 N c' r θ := by
    linear_combination (F n0 N c r θ * F n0 N c' r θ) * hτ2
  have h4 : (τ * F n0 N c r θ) * (τ * F n0 N c' r θ) < 0 := by
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

theorem core (n0 N N' : ℕ) (c c' : ℕ → ℝ) (hn0 : 1 ≤ n0) (hN : n0 < N) (hN' : n0 < N')
    (hcn : ∀ m, 0 ≤ c m) (hc : 0 < c N) (hc' : 0 < c' N')
    (hne : ∃ r θ : ℝ, F n0 N c r θ ≠ F n0 N' c' r θ) :
    ∃ r θ : ℝ, 0 < r ∧ F n0 N c r θ * F n0 N' c' r θ < 0 := by
  by_cases h : N = N'
  · subst h
    exact step2 n0 N c c' hn0 hN hcn hc hc' hne
  · exact step1 n0 N N' c c' hN hN' hc hc' h

/-- Collected coefficient of exponent `m`. -/
noncomputable def cf (l : ℕ) (n : Fin l → ℕ) (a : Fin l → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin l, if n j = m then a j else 0

theorem p_eq (n0 l : ℕ) (n : Fin l → ℕ) (a : Fin l → ℝ) (N : ℕ) (hN : ∀ j, n j ≤ N)
    (r θ : ℝ) : OMA.S_mo_148562.p n0 l n a r θ = F n0 N (cf l n a) r θ := by
  unfold OMA.S_mo_148562.p F cf
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (mem_range.mpr (Nat.lt_succ_of_le (hN j)))]

theorem cf_nonneg (l : ℕ) (n : Fin l → ℕ) (a : Fin l → ℝ) (ha : ∀ j, 0 ≤ a j) (m : ℕ) :
    0 ≤ cf l n a m := by
  unfold cf
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact ha j
  · exact le_rfl

theorem cf_top (l : ℕ) (n : Fin l → ℕ) (a : Fin l → ℝ) (ha : ∀ j, 0 ≤ a j) (j0 : Fin l)
    (h0 : 0 < a j0) : 0 < cf l n a (n j0) := by
  have h1 : (if n j0 = n j0 then a j0 else 0) ≤ cf l n a (n j0) :=
    Finset.single_le_sum (f := fun j => if n j = n j0 then a j else 0)
      (fun j _ => by split_ifs; exacts [ha j, le_rfl]) (Finset.mem_univ j0)
  rw [if_pos rfl] at h1
  linarith

end OMA.P148562

theorem OMA.solution : type_of% @OMA.S_mo_148562.main := by
  intro n0 l n n' a a' hn0 hn hnn hn' hnn' ha hal ha' hal' hne
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨r, θ, _, h⟩ := hne
    exact absurd (by simp [OMA.S_mo_148562.p]) h
  let j0 : Fin l := ⟨l - 1, by omega⟩
  have hj0 : j0.val + 1 = l := by show l - 1 + 1 = l; omega
  have hle : ∀ j : Fin l, j ≤ j0 := fun j => by
    rw [Fin.le_def]; show j.val ≤ l - 1; have := j.isLt; omega
  have hN : ∀ j, n j ≤ n j0 := fun j => hn.monotone (hle j)
  have hN' : ∀ j, n' j ≤ n' j0 := fun j => hn'.monotone (hle j)
  have key := OMA.P148562.core n0 (n j0) (n' j0) (OMA.P148562.cf l n a) (OMA.P148562.cf l n' a')
    hn0 (hnn j0) (hnn' j0) (OMA.P148562.cf_nonneg l n a ha)
    (OMA.P148562.cf_top l n a ha j0 (hal j0 hj0))
    (OMA.P148562.cf_top l n' a' ha' j0 (hal' j0 hj0))
    (by
      obtain ⟨r, θ, _, h⟩ := hne
      refine ⟨r, θ, ?_⟩
      rw [← OMA.P148562.p_eq n0 l n a (n j0) hN, ← OMA.P148562.p_eq n0 l n' a' (n' j0) hN']
      exact h)
  obtain ⟨r, θ, hr, h⟩ := key
  refine ⟨r, θ, hr, ?_⟩
  rw [OMA.P148562.p_eq n0 l n a (n j0) hN, OMA.P148562.p_eq n0 l n' a' (n' j0) hN']
  exact h
