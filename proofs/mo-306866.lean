import OMAStatements.S_mo_306866

open OMA.S_mo_306866
open Polynomial

namespace OMA.P_mo_306866

lemma eval_orbit (n : ℕ) (c : ℂ) :
    aeval c (mandelbrotPoly n) = (quadMap c)^[n] 0 := by
  induction n with
  | zero => simp [mandelbrotPoly]
  | succ n ih =>
    simp [mandelbrotPoly, Function.iterate_succ_apply', quadMap, ih]

lemma eval_derivative_succ (n : ℕ) (c : ℂ) :
    aeval c (derivative (mandelbrotPoly (n + 1))) =
      2 * aeval c (mandelbrotPoly n) * aeval c (derivative (mandelbrotPoly n)) + 1 := by
  rw [mandelbrotPoly, derivative_add, derivative_sq, derivative_X]
  simp only [map_add, map_mul, map_one, aeval_C, map_ofNat]

lemma newton_iter (n : ℕ) (c : ℂ) :
    (newtonStep c)^[n] (0, 0) =
      ((quadMap c)^[n] 0, aeval c (derivative (mandelbrotPoly n))) := by
  induction n with
  | zero => simp [mandelbrotPoly]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (f := quadMap c), ih,
      eval_derivative_succ, eval_orbit]
    rfl

lemma perturb_iter (n : ℕ) (C δ : ℂ) :
    (perturbStep C δ)^[n] (0, 0) =
      ((quadMap C)^[n] 0, (quadMap (C + δ))^[n] 0 - (quadMap C)^[n] 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, perturbStep, quadMap]
    congr 1
    ring

lemma poly_degree (n : ℕ) : IsMonicOfDegree (mandelbrotPoly (n + 1)) (2 ^ n) := by
  induction n with
  | zero => simpa [mandelbrotPoly] using (isMonicOfDegree_X ℤ)
  | succ n ih =>
    rw [mandelbrotPoly, pow_succ]
    apply (ih.pow 2).add_right
    rw [natDegree_X]
    have : 0 < (2 : ℕ) ^ n := by positivity
    omega

lemma integral_eval {c : ℂ} (hc : IsIntegral ℤ c) (p : ℤ[X]) :
    IsIntegral ℤ (aeval c p) := by
  have hm : c ∈ integralClosure ℤ ℂ := (mem_integralClosure_iff ℤ ℂ).mpr hc
  apply (mem_integralClosure_iff ℤ ℂ).mp
  have he : (↑(aeval (⟨c, hm⟩ : integralClosure ℤ ℂ) p) : ℂ) = aeval c p :=
    coe_aeval_mk_apply (S := integralClosure ℤ ℂ) (p := p) c hm
  exact he ▸ (aeval (⟨c, hm⟩ : integralClosure ℤ ℂ) p).property

lemma half_not_integral : ¬ IsIntegral ℤ (-(1 : ℂ) / 2) := by
  let f : ℚ →ₐ[ℤ] ℂ := (Algebra.ofId ℚ ℂ).restrictScalars ℤ
  have hf : f (-(1 : ℚ) / 2) = -(1 : ℂ) / 2 := by
    rw [map_div₀, map_neg, map_one, map_ofNat]
  intro h
  rw [← hf, isIntegral_algHom_iff f f.injective] at h
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  change (k : ℚ) = -(1 : ℚ) / 2 at hk
  have hki : k * 2 = -1 := by
    exact_mod_cast (show (k : ℚ) * 2 = -1 by rw [hk]; norm_num)
  omega

lemma simple_root (n : ℕ) (c : ℂ) (hc : aeval c (mandelbrotPoly (n + 1)) = 0) :
    aeval c (derivative (mandelbrotPoly (n + 1))) ≠ 0 := by
  have hi : IsIntegral ℤ c := ⟨_, (poly_degree n).monic, hc⟩
  rw [eval_derivative_succ]
  intro h
  have he : aeval c (mandelbrotPoly n) * aeval c (derivative (mandelbrotPoly n)) =
      -(1 : ℂ) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    linear_combination h
  have hp := (integral_eval hi (mandelbrotPoly n)).mul
    (integral_eval hi (derivative (mandelbrotPoly n)))
  exact half_not_integral (he ▸ hp)

lemma escape {c : ℂ} (hc : 2 < ‖c‖) (n : ℕ) : ‖c‖ ≤ ‖(quadMap c)^[n + 1] 0‖ := by
  induction n with
  | zero => simp [quadMap]
  | succ n ih =>
    let z := (quadMap c)^[n + 1] 0
    change ‖c‖ ≤ ‖z‖ at ih
    rw [Function.iterate_succ_apply']
    change ‖c‖ ≤ ‖z ^ 2 + c‖
    have ht := norm_add_le (z ^ 2 + c) (-c)
    rw [add_neg_cancel_right, norm_neg, norm_pow] at ht
    nlinarith [mul_nonneg (show 0 ≤ ‖z‖ by positivity)
      (show 0 ≤ ‖z‖ - 2 by linarith)]

lemma root_count (n : ℕ) :
    ((mandelbrotPoly (n + 1)).map (Int.castRingHom ℂ)).roots.toFinset.card = 2 ^ n := by
  classical
  let p := (mandelbrotPoly (n + 1)).map (algebraMap ℤ ℂ)
  change p.roots.toFinset.card = _
  have hp : p ≠ 0 := ((poly_degree n).monic.map _).ne_zero
  have hs : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro c
    rw [count_roots]
    by_contra! h
    obtain ⟨hr, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).mp h
    have hr' : aeval c (mandelbrotPoly (n + 1)) = 0 := by
      simpa only [p, IsRoot, eval_map_algebraMap] using hr
    have hd' : aeval c (derivative (mandelbrotPoly (n + 1))) = 0 := by
      simpa only [p, IsRoot, derivative_map, eval_map_algebraMap] using hd
    exact simple_root n c hr' hd'
  rw [Multiset.toFinset_card_of_nodup hs, IsAlgClosed.card_roots_eq_natDegree]
  exact (natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) _).trans
    (poly_degree n).natDegree_eq

end OMA.P_mo_306866

open OMA.P_mo_306866

theorem OMA.solution : type_of% @OMA.S_mo_306866.main := by
  refine ⟨newton_iter, ?_, ?_⟩
  · intro n C δ
    exact congrArg Prod.snd (perturb_iter n C δ)
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨(poly_degree n).monic, (poly_degree n).natDegree_eq, ?_, root_count n⟩
      intro c hc
      refine ⟨simple_root n c hc, ?_⟩
      by_contra! h
      have he := escape h n
      rw [← eval_orbit, hc, norm_zero] at he
      linarith
