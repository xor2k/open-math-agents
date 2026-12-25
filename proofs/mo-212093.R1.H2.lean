import OMAReductions.R_mo_212093_R1

/-!
# Proof of `mo-212093.R1.H2`

We prove that the square-root Chebyshev error bound `ψ(N, χ) - δ_{q,1} N = O(N ^ σ)` for all
`σ > 1 / 2` implies nonvanishing of `χ.LFunction s` for every primitive Dirichlet character `χ`
of modulus `q` and every `s : ℂ` with `1 / 2 < s.re < 1`.

## Proof Strategy
1. Fix `s₀` with `1 / 2 < s₀.re < 1`, set `σ₀ = (1 / 2 + s₀.re) / 2` and `σ = (1 / 2 + σ₀) / 2`,
   and let `E(N) = ∑_{n=1}^N (χ(n) Λ(n) - δ_{q,1})`. By hypothesis, `‖E(N)‖ ≤ C' * N ^ σ`.
2. Using the complex mean value theorem on `[n, n + 1]`, we bound
   `‖(n : ℂ) ^ (-s) - (n + 1 : ℂ) ^ (-s)‖ ≤ ‖s‖ * n ^ (-s.re - 1)` for `s.re > 0`.
3. By the Weierstrass M-test (`tendstoUniformlyOn_tsum` + `SummableLocallyUniformlyOn.differentiableOn`),
   `F(s) = ∑' n, E(n + 1) * ((n + 1 : ℂ) ^ (-s) - (n + 2 : ℂ) ^ (-s))` is holomorphic on
   `Ω = {s : ℂ | σ₀ < s.re}`.
4. For `s.re > 1`, Abel summation identifies `F(s) + δ_{q,1} ζ(s) = -deriv χ.LFunction s / χ.LFunction s`,
   so `G(s) = (F(s) + δ_{q,1} ζ(s)) * χ.LFunction s + deriv χ.LFunction s` vanishes on `{s | 1 < s.re}`.
5. Since `U = Ω \ {1}` is open and path-connected, the identity principle gives `G = 0` on `U`,
   so `deriv χ.LFunction = (-H) * χ.LFunction` on `U` with `H` analytic on `U`.
6. If `χ.LFunction s₀ = 0`, then `χ.LFunction` has finite positive analytic order `m` at `s₀`
   (as `χ.LFunction 2 ≠ 0`), giving `m - 1 = ord(deriv χ.LFunction) = ord(-H) + m ≥ m`, a contradiction.
-/

namespace MO212093H2Proof

open Filter Topology Complex Finset Set

private lemma norm_cpow_neg_sub_le (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hderiv : ∀ t ∈ Icc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt g ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le hn_pos ht.1
    have hslit : (t : ℂ) ∈ slitPlane := Or.inl (by simpa using ht_pos)
    have h2 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) hslit
    exact h2.comp_ofReal
  have hdiff : ∀ t ∈ Icc (n : ℝ) (n + 1 : ℝ), DifferentiableAt ℝ g t :=
    fun t ht => (hderiv t ht).differentiableAt
  have hbound : ∀ t ∈ Icc (n : ℝ) (n + 1 : ℝ),
      ‖deriv g t‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le hn_pos ht.1
    rw [(hderiv t ht).deriv, norm_mul, norm_neg]
    have hcpow : ‖(t : ℂ) ^ (-s - 1)‖ = t ^ (-s.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp
    rw [hcpow]
    have hrpow : t ^ (-s.re - 1) ≤ (n : ℝ) ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hn_pos ht.1 (by linarith)
    exact mul_le_mul_of_nonneg_left hrpow (norm_nonneg s)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc (n : ℝ) (n + 1 : ℝ))
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have hdist : ‖(n + 1 : ℝ) - (n : ℝ)‖ = 1 := by
    rw [show (n + 1 : ℝ) - (n : ℝ) = 1 by ring, norm_one]
  rw [hdist, mul_one] at hmvt
  rw [norm_sub_rev]
  simpa [g, Nat.cast_add, Nat.cast_one] using hmvt

private lemma joinedIn_segment {U : Set ℂ} {a b : ℂ}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ U) :
    JoinedIn U a b := by
  refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
            continuous_toFun := by fun_prop
            source' := by simp
            target' := by simp }, ?_⟩
  intro t
  exact hseg t t.2.1 t.2.2

private lemma isConnected_halfPlane_diff_one {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    IsConnected ({z : ℂ | σ₀ < z.re} \ {1}) := by
  let U : Set ℂ := {z : ℂ | σ₀ < z.re} \ {1}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · change σ₀ < (2 : ℝ)
      linarith
    · simp
  have hpath : IsPathConnected U := by
    refine ⟨2, h2U, ?_⟩
    intro z hz
    have hz_re : σ₀ < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    have hjoin_im_ne : ∀ w : ℂ, σ₀ < w.re → w.im ≠ 0 → JoinedIn U (2 : ℂ) w := by
      intro w hw_re hw_im
      let w₂ : ℂ := ⟨2, w.im⟩
      have h1 : JoinedIn U (2 : ℂ) w₂ := by
        apply joinedIn_segment
        intro t ht0 ht1
        refine ⟨?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, w₂]
          change σ₀ < (1 - t) * 2 + t * 2
          linarith
        · intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, w₂] at hre
          norm_num at hre
          linarith
      have h2 : JoinedIn U w₂ w := by
        apply joinedIn_segment
        intro t ht0 ht1
        refine ⟨?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, w₂]
          by_cases ht0' : t = 0
          · subst ht0'; linarith
          · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
            have h1t : 0 ≤ 1 - t := by linarith
            nlinarith
        · intro heq
          have him := congrArg Complex.im heq
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.one_im, w₂] at him
          have : (1 - t) * w.im + t * w.im = w.im := by ring
          rw [this] at him
          exact hw_im him
      exact h1.trans h2
    by_cases him : z.im ≠ 0
    · exact hjoin_im_ne z hz_re him
    · push Not at him
      have hz_re_ne : z.re ≠ 1 := by
        intro hre
        apply hz_ne
        exact Complex.ext (by simpa using hre) (by simpa using him)
      let z' : ℂ := ⟨z.re, 1⟩
      have h1 : JoinedIn U (2 : ℂ) z' := hjoin_im_ne z' hz_re (by simp [z'])
      have h2 : JoinedIn U z' z := by
        apply joinedIn_segment
        intro t ht0 ht1
        refine ⟨?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, z']
          have : (1 - t) * z.re + t * z.re = z.re := by ring
          linarith
        · intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, z'] at hre
          have : (1 - t) * z.re + t * z.re = z.re := by ring
          rw [this] at hre
          exact hz_re_ne hre
      exact h1.trans h2
  exact hpath.isConnected

private lemma abel_partial_sum {a E : ℕ → ℂ} (hE0 : E 0 = 0)
    (hdiff : ∀ n : ℕ, a (n + 1) = E (n + 1) - E n) (s : ℂ) :
    ∀ N : ℕ,
      ∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) =
        E N * ((N + 1 : ℕ) : ℂ) ^ (-s) +
          ∑ n ∈ Finset.range N,
            E (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))
  | 0 => by simp [hE0]
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, abel_partial_sum hE0 hdiff s N, hdiff N]
    ring

private lemma summable_nat_add_one_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-α)) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα
  have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ (-α))) := by
    refine h1.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  exact (summable_nat_add_iff 1).mpr h2

private lemma main_proof
    (hψ : ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ σ : ℝ, 1 / 2 < σ →
        ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
          ‖(∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if q = 1 then (N : ℂ) else 0)‖ ≤ C * (N : ℝ) ^ σ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (s₀ : ℂ) (hs₀_lo : 1 / 2 < s₀.re) (hs₀_hi : s₀.re < 1) :
    χ.LFunction s₀ ≠ 0 := by
  let δ : ℂ := if q = 1 then 1 else 0
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else χ n * (ArithmeticFunction.vonMangoldt n : ℂ) - δ
  let E : ℕ → ℂ := fun N => ∑ n ∈ Finset.Icc 1 N, a n
  have hE0 : E 0 = 0 := by simp [E]
  have hEdiff : ∀ n : ℕ, a (n + 1) = E (n + 1) - E n := by
    intro n
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    simp only [E, hIcc, Finset.sum_insert hnotmem]
    ring
  have hE_eq : ∀ N : ℕ, 1 ≤ N →
      E N = (∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
        (if q = 1 then (N : ℂ) else 0) := by
    intro N _
    have h1 : E N = ∑ n ∈ Finset.Icc 1 N, (χ n * (ArithmeticFunction.vonMangoldt n : ℂ) - δ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by
        have := (Finset.mem_Icc.mp hn).1; omega
      simp [a, hn0]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    have hcard : N + 1 - 1 = N := by omega
    rw [hcard, nsmul_eq_mul]
    congr 1
    by_cases hq : q = 1 <;> simp [δ, hq]
  let σ₀ : ℝ := (1 / 2 + s₀.re) / 2
  let σ : ℝ := (1 / 2 + σ₀) / 2
  have hσ_lo : 1 / 2 < σ := by dsimp [σ, σ₀]; linarith
  have hσ_lt_σ₀ : σ < σ₀ := by dsimp [σ, σ₀]; linarith
  have hσ₀_lt_s₀ : σ₀ < s₀.re := by dsimp [σ₀]; linarith
  have hσ₀_lt_one : σ₀ < 1 := by linarith
  have hσ₀_pos : 0 < σ₀ := by linarith
  obtain ⟨C, hC⟩ := hψ q χ hχ σ hσ_lo
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hE_bound : ∀ N : ℕ, 1 ≤ N → ‖E N‖ ≤ C' * (N : ℝ) ^ σ := by
    intro N hN
    rw [hE_eq N hN]
    exact (hC N hN).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  let Ω : Set ℂ := {z : ℂ | σ₀ < z.re}
  let U : Set ℂ := Ω \ {1}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hU_open : IsOpen U := hΩ_open.sdiff isClosed_singleton
  have hU_conn : IsConnected U := isConnected_halfPlane_diff_one hσ₀_lt_one
  let term : ℕ → ℂ → ℂ := fun n s =>
    E (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))
  let F : ℂ → ℂ := fun s => ∑' n : ℕ, term n s
  have hterm_summable : ∀ s ∈ Ω, Summable (fun n : ℕ => term n s) := by
    intro s hs
    have hs_re : σ₀ < s.re := hs
    have hα : 1 < s.re - σ + 1 := by linarith
    refine Summable.of_norm_bounded (g := fun n : ℕ => (C' * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re - σ + 1)))
      ((summable_nat_add_one_rpow_neg hα).mul_left (C' * ‖s‖)) fun n => ?_
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc ‖term n s‖ = ‖E (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ :=
          norm_mul _ _
      _ ≤ (C' * ((n + 1 : ℕ) : ℝ) ^ σ) * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
          gcongr
          · exact hE_bound (n + 1) hn1
          · exact norm_cpow_neg_sub_le (n + 1) hn1 s (by linarith)
      _ = (C' * ‖s‖) * (((n + 1 : ℕ) : ℝ) ^ σ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by ring
      _ = (C' * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re - σ + 1)) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; ring
  have hF_loc : HasSumLocallyUniformlyOn term F Ω := by
    refine hasSumLocallyUniformlyOn_of_of_forall_exists_nhds fun w hw => ?_
    have hw_re : σ₀ < w.re := hw
    let r : ℝ := (w.re - σ₀) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    let σ₁ : ℝ := (w.re + σ₀) / 2
    have hσ₁_gt : σ < σ₁ := by dsimp [σ₁]; linarith
    have hα : 1 < σ₁ - σ + 1 := by linarith
    let B : Set ℂ := Metric.ball w r
    have hB_nhds : B ∈ 𝓝[Ω] w := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w hr)
    have hM_sum : Summable (fun n : ℕ => (C' * (‖w‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ + 1))) :=
      (summable_nat_add_one_rpow_neg hα).mul_left (C' * (‖w‖ + r))
    have hM_bound : ∀ n : ℕ, ∀ s ∈ B,
        ‖term n s‖ ≤ (C' * (‖w‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ + 1)) := by
      intro n s hs
      have hdist : ‖s - w‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      have hre_sub : |s.re - w.re| ≤ ‖s - w‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - w)
      have hs_re : σ₁ ≤ s.re := by
        have := (abs_le.mp (hre_sub.trans hdist.le)).1
        dsimp [σ₁, r] at *; linarith
      have hs_norm : ‖s‖ ≤ ‖w‖ + r := by
        have := norm_sub_norm_le s w
        linarith
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
      have hrpow_le : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      calc ‖term n s‖ = ‖E (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ :=
            norm_mul _ _
        _ ≤ (C' * ((n + 1 : ℕ) : ℝ) ^ σ) * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
            gcongr
            · exact hE_bound (n + 1) hn1
            · exact norm_cpow_neg_sub_le (n + 1) hn1 s (by dsimp [σ₁] at *; linarith)
        _ ≤ (C' * ((n + 1 : ℕ) : ℝ) ^ σ) * ((‖w‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1)) := by
            gcongr
        _ = (C' * (‖w‖ + r)) * (((n + 1 : ℕ) : ℝ) ^ σ * ((n + 1 : ℕ) : ℝ) ^ (-σ₁ - 1)) := by ring
        _ = (C' * (‖w‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ + 1)) := by
            rw [← Real.rpow_add hn_pos]
            congr 2; ring
    refine ⟨B, hB_nhds, hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr ?_⟩
    exact tendstoUniformlyOn_tsum hM_sum hM_bound
  have hterm_diff : ∀ n : ℕ, ∀ s ∈ Ω, DifferentiableAt ℂ (term n) s := by
    intro n s _
    have h1 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : (((n + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-z)) s :=
      DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl h1)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-z)) s :=
      DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl h2)
    exact (hd1.sub hd2).const_mul (E (n + 1))
  have hF_diff : DifferentiableOn ℂ F Ω :=
    hF_loc.summableLocallyUniformlyOn.differentiableOn hΩ_open hterm_diff
  have hF_ana : AnalyticOnNhd ℂ F U :=
    (hF_diff.mono Set.sdiff_subset).analyticOnNhd hU_open
  let H : ℂ → ℂ := fun s => F s + (if q = 1 then riemannZeta s else 0)
  have hH_ana : AnalyticOnNhd ℂ H U := by
    refine hF_ana.add ?_
    by_cases hq : q = 1
    · simp only [if_pos hq]
      have hd : DifferentiableOn ℂ riemannZeta U := fun s hs =>
        (differentiableAt_riemannZeta hs.2).differentiableWithinAt
      exact hd.analyticOnNhd hU_open
    · simp only [if_neg hq]
      exact analyticOnNhd_const
  have hL_diff : DifferentiableOn ℂ χ.LFunction U := fun s hs =>
    (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs.2)).differentiableWithinAt
  have hL_ana : AnalyticOnNhd ℂ χ.LFunction U := hL_diff.analyticOnNhd hU_open
  have hdL_ana : AnalyticOnNhd ℂ (deriv χ.LFunction) U := hL_ana.deriv
  let G : ℂ → ℂ := fun s => H s * χ.LFunction s + deriv χ.LFunction s
  have hG_ana : AnalyticOnNhd ℂ G U := (hH_ana.mul hL_ana).add hdL_ana
  have hG_zero_right : ∀ s : ℂ, 1 < s.re → G s = 0 := by
    intro s hs
    have hsΩ : s ∈ Ω := by change σ₀ < s.re; linarith
    have hF_eq_L : F s = LSeries a s := by
      have hsum_a : LSeriesSummable a s := by
        have h1 : LSeriesSummable
            ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s :=
          DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
        have h2 : LSeriesSummable (fun _ : ℕ => δ) s := by
          by_cases hq : q = 1
          · simp only [δ, if_pos hq]
            exact LSeriesSummable_one_iff.mpr hs
          · simp only [δ, if_neg hq]
            exact LSeriesSummable_zero
        have h3 := h1.sub h2
        refine h3.congr fun n => ?_
        by_cases hn : n = 0 <;> simp [LSeries.term, a, hn, Pi.sub_apply, Pi.mul_apply]
      have ht_F : Tendsto (fun N => ∑ n ∈ Finset.range N, term n s) atTop (𝓝 (F s)) :=
        (hterm_summable s hsΩ).hasSum.tendsto_sum_nat
      have ht_rem : Tendsto (fun N : ℕ => E N * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : ∀ᶠ N : ℕ in atTop,
            ‖E N * ((N + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ C' * (N : ℝ) ^ (σ - s.re) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re]
          have hrpow : ((N + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) (by linarith)
          calc ‖E N‖ * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
              ≤ (C' * (N : ℝ) ^ σ) * (N : ℝ) ^ (-s.re) := by
                gcongr
                exact hE_bound N hN
            _ = C' * ((N : ℝ) ^ σ * (N : ℝ) ^ (-s.re)) := by ring
            _ = C' * (N : ℝ) ^ (σ - s.re) := by
                rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
        have ht0 : Tendsto (fun N : ℕ => C' * (N : ℝ) ^ (σ - s.re)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => x ^ (σ - s.re)) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith : 0 < -(σ - s.re))).congr fun x => by
              congr 1; ring
          have h2 := h1.comp tendsto_natCast_atTop_atTop
          simpa using h2.const_mul C'
        exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ht0
      have ht_rhs : Tendsto
          (fun N => E N * ((N + 1 : ℕ) : ℂ) ^ (-s) + ∑ n ∈ Finset.range N, term n s)
          atTop (𝓝 (F s)) := by
        simpa using ht_rem.add ht_F
      have ht_lhs : Tendsto
          (fun N => ∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s))
          atTop (𝓝 (LSeries a s)) := by
        have hsum := hsum_a.hasSum.tendsto_sum_nat
        have hshift := hsum.comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun N => ?_
        dsimp only [Function.comp_apply]
        rw [Finset.sum_range_succ']
        have h0 : LSeries.term a s 0 = 0 := by simp [LSeries.term]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Complex.cpow_neg, div_eq_mul_inv]
      have heq_seq : (fun N => ∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)) =
          (fun N => E N * ((N + 1 : ℕ) : ℂ) ^ (-s) + ∑ n ∈ Finset.range N, term n s) := by
        funext N
        exact abel_partial_sum hE0 hEdiff s N
      rw [heq_seq] at ht_lhs
      exact tendsto_nhds_unique ht_rhs ht_lhs
    have hLa : LSeries a s =
        LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s -
          (if q = 1 then riemannZeta s else 0) := by
      have h1 : LSeriesSummable
          ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s :=
        DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
      have h2 : LSeriesSummable (fun _ : ℕ => δ) s := by
        by_cases hq : q = 1
        · simp only [δ, if_pos hq]; exact LSeriesSummable_one_iff.mpr hs
        · simp only [δ, if_neg hq]; exact LSeriesSummable_zero
      have hcongr : LSeries a s =
          LSeries (((fun n : ℕ => (χ n : ℂ)) *
            (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) - fun _ => δ) s := by
        refine LSeries_congr (fun {n} hn => ?_) s
        simp [a, hn, Pi.sub_apply, Pi.mul_apply]
      rw [hcongr, LSeries_sub h1 h2]
      congr 1
      by_cases hq : q = 1
      · simp only [δ, if_pos hq]
        have : LSeries (fun _ : ℕ => (1 : ℂ)) s = LSeries 1 s :=
          LSeries_congr (fun {n} _ => by simp) s
        rw [this, LSeries_one_eq_riemannZeta hs]
      · simp only [δ, if_neg hq]
        exact congrFun LSeries_zero s
    have hH_eq : H s = - deriv χ.LFunction s / χ.LFunction s := by
      have h1 : H s =
          LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
        dsimp only [H]
        rw [hF_eq_L, hLa, sub_add_cancel]
      rw [h1, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
        ← DirichletCharacter.LFunction_eq_LSeries χ hs]
      have hderiv_eq : deriv (LSeries (fun n : ℕ => (χ n : ℂ))) s = deriv χ.LFunction s := by
        refine Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ?_)
        exact ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs,
          fun z hz => (DirichletCharacter.LFunction_eq_LSeries χ hz).symm⟩
      rw [hderiv_eq]
    have hL_ne : χ.LFunction s ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
        intro h1; subst h1; simp at hs)) hs.le
    dsimp only [G]
    rw [hH_eq, div_mul_cancel₀ _ hL_ne]
    ring
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨?_, by simp⟩
    change σ₀ < (2 : ℝ)
    linarith
  have hG_ev : G =ᶠ[𝓝 (2 : ℂ)] 0 := by
    refine Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        change (1 : ℝ) < (2 : ℝ); norm_num))
      fun z hz => hG_zero_right z hz
  have hG_zero_U : EqOn G 0 U :=
    hG_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn.isPreconnected h2U hG_ev
  intro hzero
  have hs₀U : s₀ ∈ U := by
    refine ⟨hσ₀_lt_s₀, ?_⟩
    intro h1; subst h1; norm_num at hs₀_hi
  have hL_ne_top : analyticOrderAt χ.LFunction s₀ ≠ ⊤ := by
    have h2_ne : χ.LFunction 2 ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (Or.inr (by norm_num)) (by
        change (1 : ℝ) ≤ (2 : ℝ); norm_num)
    have h2_ord : analyticOrderAt χ.LFunction 2 ≠ ⊤ := by
      have : analyticOrderAt χ.LFunction 2 = 0 :=
        (hL_ana 2 h2U).analyticOrderAt_eq_zero.mpr h2_ne
      rw [this]
      exact ENat.natCast_ne_top 0
    exact (hL_ana.exists_analyticOrderAt_ne_top_iff_forall hU_conn).mp ⟨⟨2, h2U⟩, h2_ord⟩ ⟨s₀, hs₀U⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hL_ne_top
  have hd_eq : deriv χ.LFunction =ᶠ[𝓝 s₀] (-H) * χ.LFunction := by
    filter_upwards [hU_open.mem_nhds hs₀U] with s hs
    have hGs : H s * χ.LFunction s + deriv χ.LFunction s = 0 := hG_zero_U hs
    change deriv χ.LFunction s = (-H s) * χ.LFunction s
    linear_combination hGs
  have hord_d1 : analyticOrderAt (deriv χ.LFunction) s₀ + 1 = (m : ℕ∞) := by
    have h := (hL_ana s₀ hs₀U).analyticOrderAt_deriv_add_one
    simp only [hzero, sub_zero] at h
    rw [h, ← hm]
  have hord_d2 : (m : ℕ∞) ≤ analyticOrderAt (deriv χ.LFunction) s₀ := by
    rw [analyticOrderAt_congr hd_eq,
      analyticOrderAt_mul (hH_ana s₀ hs₀U).neg (hL_ana s₀ hs₀U), ← hm]
    exact le_add_self
  have hle : (m : ℕ∞) + 1 ≤ (m : ℕ∞) := by
    calc (m : ℕ∞) + 1 ≤ analyticOrderAt (deriv χ.LFunction) s₀ + 1 := by gcongr
      _ = (m : ℕ∞) := hord_d1
  have hle_nat : m + 1 ≤ m := by
    exact_mod_cast hle
  omega

end MO212093H2Proof

theorem OMA.solution : OMA.R_mo_212093_R1.H2 :=
  fun hψ q _ χ hχ s hlo hhi => MO212093H2Proof.main_proof hψ q χ hχ s hlo hhi
