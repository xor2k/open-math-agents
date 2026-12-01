import OMAStatements.S_mo_369813
import Mathlib

namespace OMA.S_mo_369813.Aux
open OMA.S_mo_369813 MeasureTheory

lemma var_le (ψ ψ' : ℝ → ℂ) (hd : ∀ x, HasDerivAt ψ (ψ' x) x) (hi : Integrable ψ') (J : ℕ)
    (s : Fin (J + 1) → ℝ) (hs : Monotone s) :
    ∑ j : Fin J, ‖ψ (s j.succ) - ψ (s j.castSucc)‖ ≤ ∫ x, ‖ψ' x‖ := by
  set a : ℕ → ℝ := fun k => s ⟨min k J, by omega⟩ with ha
  have hmono : Monotone a := by
    intro m n hmn
    exact hs (by simp only [Fin.mk_le_mk]; omega)
  have hk : ∀ k < J, ‖ψ (a (k + 1)) - ψ (a k)‖ ≤ ∫ x in a k..a (k + 1), ‖ψ' x‖ := by
    intro k hk
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a k) (b := a (k + 1))
      (fun x _ => hd x) (hi.intervalIntegrable)
    rw [← h1]
    exact intervalIntegral.norm_integral_le_integral_norm (hmono (Nat.le_succ k))
  have hsum : ∑ j : Fin J, ‖ψ (s j.succ) - ψ (s j.castSucc)‖ =
      ∑ k ∈ Finset.range J, ‖ψ (a (k + 1)) - ψ (a k)‖ := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ‖ψ (a (k + 1)) - ψ (a k)‖) J]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 : a (j.val + 1) = s j.succ := by
      simp only [ha]; congr 1; ext; simp
    have e2 : a j.val = s j.castSucc := by
      simp only [ha]; congr 1; ext; simp
    rw [e1, e2]
  rw [hsum]
  calc ∑ k ∈ Finset.range J, ‖ψ (a (k + 1)) - ψ (a k)‖
      ≤ ∑ k ∈ Finset.range J, ∫ x in a k..a (k + 1), ‖ψ' x‖ :=
        Finset.sum_le_sum (fun k hk' => hk k (Finset.mem_range.1 hk'))
    _ = ∫ x in a 0..a J, ‖ψ' x‖ := by
        apply intervalIntegral.sum_integral_adjacent_intervals
        intro k _
        exact hi.norm.intervalIntegrable
    _ ≤ ∫ x, ‖ψ' x‖ := by
        rw [intervalIntegral.integral_of_le (hmono (Nat.zero_le J))]
        exact setIntegral_le_integral hi.norm (Filter.Eventually.of_forall (fun x => norm_nonneg _))

lemma holder_w (p : ℝ) (hp : 1 < p) (F K : ℝ → ENNReal) (hF : Measurable F) (hK : Measurable K) :
    (∫⁻ y, F y * K y) ^ p ≤ (∫⁻ y, F y ^ p * K y) * (∫⁻ y, K y) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have hpq' : p / q = p - 1 := by
    rw [hq, Real.conjExponent]
    field_simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq (f := fun y => F y * K y ^ (1 / p))
    (g := fun y => K y ^ (1 / q)) (hF.mul (hK.pow_const _)).aemeasurable
    (hK.pow_const _).aemeasurable
  have e1 : ∀ y, (fun y => F y * K y ^ (1 / p)) y * (fun y => K y ^ (1 / q)) y = F y * K y := by
    intro y
    simp only
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
      ENNReal.rpow_one]
  have e2 : ∀ y, ((fun y => F y * K y ^ (1 / p)) y) ^ p = F y ^ p * K y := by
    intro y
    simp only
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
  have e3 : ∀ y, ((fun y => K y ^ (1 / q)) y) ^ q = K y := by
    intro y
    simp only
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  calc (∫⁻ y, F y * K y) ^ p
      ≤ ((∫⁻ y, F y ^ p * K y) ^ (1 / p) * (∫⁻ y, K y) ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = (∫⁻ y, F y ^ p * K y) * (∫⁻ y, K y) ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, ← hpq']
        congr 2
        field_simp

lemma holder_w' (p : ℝ) (hp : 1 < p) (F K : ℝ → ENNReal) (hF : AEMeasurable F) (hK : Measurable K) :
    (∫⁻ y, F y * K y) ^ p ≤ (∫⁻ y, F y ^ p * K y) * (∫⁻ y, K y) ^ (p - 1) := by
  have h := holder_w p hp (hF.mk F) (K) hF.measurable_mk hK
  have e1 : ∫⁻ y, F y * K y = ∫⁻ y, hF.mk F y * K y :=
    lintegral_congr_ae (hF.ae_eq_mk.mono (fun y hy => by simp only [hy]))
  have e2 : ∫⁻ y, F y ^ p * K y = ∫⁻ y, hF.mk F y ^ p * K y :=
    lintegral_congr_ae (hF.ae_eq_mk.mono (fun y hy => by simp only [hy]))
  rw [e1, e2]
  exact h

lemma lin_fin (p : ℝ) (hp : 1 < p) (F K : ℝ → ENNReal) (hF : AEMeasurable F) (hK : Measurable K)
    (hFp : ∫⁻ y, F y ^ p ≠ ⊤) (B : ENNReal) (hB : B ≠ ⊤) (hKB : ∀ y, K y ≤ B)
    (hK1 : ∫⁻ y, K y ≠ ⊤) : ∫⁻ y, F y * K y ≠ ⊤ := by
  have h := holder_w' p hp F K hF hK
  have h2 : ∫⁻ y, F y ^ p * K y ≤ (∫⁻ y, F y ^ p) * B := by
    rw [← lintegral_mul_const' _ _ hB]
    exact lintegral_mono (fun y => by gcongr; exact hKB y)
  intro hA
  rw [hA, ENNReal.top_rpow_of_pos (by linarith)] at h
  have h3 : (∫⁻ y, F y ^ p * K y) * (∫⁻ y, K y) ^ (p - 1) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hK1)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hFp hB) h2
  exact h3 (top_le_iff.1 h)

lemma eLp_eq (p : ℝ) (hp : 1 < p) (f : ℝ → ℂ) :
    eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) := by
  have h0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]

lemma Lp_fin (p : ℝ) (hp : 1 < p) (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal p)) :
    ∫⁻ y, ‖f y‖ₑ ^ p ≠ ⊤ := by
  intro h
  have := hf.2.ne
  rw [eLp_eq p hp, h, ENNReal.top_rpow_of_pos (by positivity)] at this
  exact this rfl

lemma conv_integrable (p : ℝ) (hp : 1 < p) (ψ : ℝ → ℂ) (hψc : Continuous ψ) (hψ : Integrable ψ)
    (B : ℝ) (hb : ∀ x, ‖ψ x‖ ≤ B) (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal p)) (x : ℝ) :
    Integrable (fun y => f y * ψ (x - y)) := by
  have hcont : Continuous (fun y => ψ (x - y)) := hψc.comp (continuous_const.sub continuous_id)
  refine ⟨hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp only [enorm_mul]
  refine lt_top_iff_ne_top.2 ?_
  refine lin_fin p hp (fun y => ‖f y‖ₑ) (fun y => ‖ψ (x - y)‖ₑ) hf.aestronglyMeasurable.enorm
    hcont.measurable.enorm (Lp_fin p hp f hf) (ENNReal.ofReal B) ENNReal.ofReal_ne_top ?_ ?_
  · intro y
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb _)
  · rw [lintegral_sub_left_eq_self (fun y => ‖ψ y‖ₑ) x]
    exact hψ.hasFiniteIntegral.ne

lemma var_main (p : ℝ) (hp : 1 < p) (ψ ψ' : ℝ → ℂ) (hd : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hi : Integrable ψ') (hψ : Integrable ψ) (B : ℝ) (hb : ∀ x, ‖ψ x‖ ≤ B) (f : ℝ → ℂ)
    (hf : MemLp f (ENNReal.ofReal p)) :
    pVar p (conv f ψ) ≤ (2 * ∫⁻ y, ‖ψ y‖ₑ) ^ ((p - 1) / p) * (ENNReal.ofReal (∫ x, ‖ψ' x‖)) ^ (1 / p) *
      eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  set M : ENNReal := 2 * ∫⁻ y, ‖ψ y‖ₑ with hM
  set V : ENNReal := ENNReal.ofReal (∫ x, ‖ψ' x‖) with hV
  set I : ENNReal := ∫⁻ y, ‖f y‖ₑ ^ p with hI
  have hFm : AEMeasurable (fun y => ‖f y‖ₑ) := hf.aestronglyMeasurable.enorm
  have hFpm : AEMeasurable (fun y => ‖f y‖ₑ ^ p) := hFm.pow_const _
  unfold pVar
  refine iSup_le (fun J => iSup_le (fun t => iSup_le (fun ht => ?_)))
  -- the kernels
  set K : Fin J → ℝ → ENNReal := fun j y => ‖ψ (t j.succ - y) - ψ (t j.castSucc - y)‖ₑ with hK
  have hKm : ∀ j, Measurable (K j) := by
    intro j
    exact ((hψc.comp (continuous_const.sub continuous_id)).sub
      (hψc.comp (continuous_const.sub continuous_id))).measurable.enorm
  have hKint : ∀ j, ∫⁻ y, K j y ≤ M := by
    intro j
    calc ∫⁻ y, K j y ≤ ∫⁻ y, (‖ψ (t j.succ - y)‖ₑ + ‖ψ (t j.castSucc - y)‖ₑ) :=
          lintegral_mono (fun y => enorm_sub_le)
      _ = M := by
          have hm : Measurable (fun y => ‖ψ (t j.succ - y)‖ₑ) :=
            (hψc.comp (continuous_const.sub continuous_id)).measurable.enorm
          rw [lintegral_add_left hm,
            lintegral_sub_left_eq_self (fun y => ‖ψ y‖ₑ) (t j.succ),
            lintegral_sub_left_eq_self (fun y => ‖ψ y‖ₑ) (t j.castSucc), hM, two_mul]
  have hKsum : ∀ y, ∑ j, K j y ≤ V := by
    intro y
    have := var_le ψ ψ' hd hi J (fun j => t j - y) (fun a b hab => by
      have := ht.monotone hab
      simp only; linarith)
    simp only [hK, hV]
    have e : ∑ j : Fin J, ‖ψ (t j.succ - y) - ψ (t j.castSucc - y)‖ₑ =
        ENNReal.ofReal (∑ j : Fin J, ‖ψ (t j.succ - y) - ψ (t j.castSucc - y)‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      simp only [ofReal_norm]
    rw [e]
    exact ENNReal.ofReal_le_ofReal this
  have hstep : ∀ j, ENNReal.ofReal (‖conv f ψ (t j.succ) - conv f ψ (t j.castSucc)‖ ^ p) ≤
      (∫⁻ y, ‖f y‖ₑ ^ p * K j y) * M ^ (p - 1) := by
    intro j
    have hΔ : conv f ψ (t j.succ) - conv f ψ (t j.castSucc) =
        ∫ y, f y * (ψ (t j.succ - y) - ψ (t j.castSucc - y)) := by
      unfold conv
      rw [← integral_sub (conv_integrable p hp ψ hψc hψ B hb f hf _)
        (conv_integrable p hp ψ hψc hψ B hb f hf _)]
      congr 1; ext y; ring
    have hE : ‖conv f ψ (t j.succ) - conv f ψ (t j.castSucc)‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * K j y := by
      rw [hΔ]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      refine lintegral_congr (fun y => ?_)
      rw [enorm_mul]
    have h1 : ENNReal.ofReal (‖conv f ψ (t j.succ) - conv f ψ (t j.castSucc)‖ ^ p) =
        ‖conv f ψ (t j.succ) - conv f ψ (t j.castSucc)‖ₑ ^ p := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [h1]
    calc ‖conv f ψ (t j.succ) - conv f ψ (t j.castSucc)‖ₑ ^ p
        ≤ (∫⁻ y, ‖f y‖ₑ * K j y) ^ p := ENNReal.rpow_le_rpow hE hp0.le
      _ ≤ (∫⁻ y, ‖f y‖ₑ ^ p * K j y) * (∫⁻ y, K j y) ^ (p - 1) :=
          holder_w' p hp (fun y => ‖f y‖ₑ) (K j) hFm (hKm j)
      _ ≤ (∫⁻ y, ‖f y‖ₑ ^ p * K j y) * M ^ (p - 1) := by
          gcongr
          exact hKint j
  have hS : ∑ j : Fin J, ENNReal.ofReal (‖conv f ψ (t j.succ) - conv f ψ (t j.castSucc)‖ ^ p) ≤
      M ^ (p - 1) * V * I := by
    calc ∑ j : Fin J, ENNReal.ofReal (‖conv f ψ (t j.succ) - conv f ψ (t j.castSucc)‖ ^ p)
        ≤ ∑ j : Fin J, (∫⁻ y, ‖f y‖ₑ ^ p * K j y) * M ^ (p - 1) :=
          Finset.sum_le_sum (fun j _ => hstep j)
      _ = (∫⁻ y, ∑ j : Fin J, ‖f y‖ₑ ^ p * K j y) * M ^ (p - 1) := by
          rw [← Finset.sum_mul, lintegral_finsetSum']
          intro j _
          exact hFpm.mul (hKm j).aemeasurable
      _ ≤ (∫⁻ y, ‖f y‖ₑ ^ p * V) * M ^ (p - 1) := by
          gcongr with y
          rw [← Finset.mul_sum]
          exact mul_le_mul_right (hKsum y) _
      _ = M ^ (p - 1) * V * I := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hI]
          ring
  rw [eLp_eq p hp]
  calc (∑ j : Fin J, ENNReal.ofReal (‖conv f ψ (t j.succ) - conv f ψ (t j.castSucc)‖ ^ p)) ^ (1 / p)
      ≤ (M ^ (p - 1) * V * I) ^ (1 / p) := ENNReal.rpow_le_rpow hS (by positivity)
    _ = M ^ ((p - 1) / p) * V ^ (1 / p) * I ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        congr 2
        ring

lemma dyad_bound (p : ℝ) (hp : 1 < p) (φ : SchwartzMap ℝ ℂ) (k : ℤ) (f : ℝ → ℂ)
    (hf : MemLp f (ENNReal.ofReal p)) :
    pVar p (conv f (dyad (⇑φ) k)) ≤
      ((2 * ∫⁻ y, ‖φ y‖ₑ) ^ ((p - 1) / p) *
        (ENNReal.ofReal (∫ x, ‖SchwartzMap.derivCLM ℝ ℂ φ x‖)) ^ (1 / p)) *
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  set φ' := SchwartzMap.derivCLM ℝ ℂ φ with hφ'
  set c : ℝ := (2 : ℝ) ^ k with hcdef
  have hc : 0 < c := zpow_pos (by norm_num) k
  set a : ℝ := ∫ x, ‖φ' x‖ with ha
  have hψ_eq : dyad (⇑φ) k = fun x => (c : ℂ) * φ (c * x) := rfl
  have hd : ∀ x, HasDerivAt (dyad (⇑φ) k) (((c * c : ℝ) : ℂ) * φ' (c * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => c * x) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 : HasDerivAt φ (φ' (c * x)) (c * x) := by
      rw [hφ', SchwartzMap.derivCLM_apply]
      exact φ.differentiableAt.hasDerivAt
    have h3 := (h2.scomp x h1).const_mul (c : ℂ)
    rw [hψ_eq]
    refine HasDerivAt.congr_deriv h3 ?_
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  have hi : Integrable (fun x : ℝ => ((c * c : ℝ) : ℂ) * φ' (c * x)) :=
    (φ'.integrable.comp_mul_left' hc.ne').const_mul _
  have hψ : Integrable (dyad (⇑φ) k) := by
    rw [hψ_eq]
    exact (φ.integrable.comp_mul_left' hc.ne').const_mul _
  have hb : ∀ x, ‖dyad (⇑φ) k x‖ ≤ c * ‖φ.toBoundedContinuousFunction‖ := by
    intro x
    rw [hψ_eq]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    gcongr
    have := BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction (c * x)
    simpa using this
  have hnorm : ∀ x, ‖dyad (⇑φ) k x‖ = c * ‖φ (c * x)‖ := by
    intro x
    rw [hψ_eq]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hnorm' : ∀ x, ‖((c * c : ℝ) : ℂ) * φ' (c * x)‖ = (c * c) * ‖φ' (c * x)‖ := by
    intro x
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hc hc).le]
  have hL : ∫⁻ y, ‖dyad (⇑φ) k y‖ₑ = ∫⁻ y, ‖φ y‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hψ,
      ← ofReal_integral_norm_eq_lintegral_enorm φ.integrable]
    congr 1
    simp_rw [hnorm]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ‖φ x‖) c]
    simp only [smul_eq_mul, abs_inv, abs_of_pos hc]
    field_simp
  have hV : ∫ x, ‖((c * c : ℝ) : ℂ) * φ' (c * x)‖ = c * a := by
    simp_rw [hnorm']
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ‖φ' x‖) c, ha]
    simp only [smul_eq_mul, abs_inv, abs_of_pos hc]
    field_simp
  have key := var_main p hp _ _ hd hi hψ _ hb f hf
  rw [hL, hV] at key
  have hk : ENNReal.ofReal (c * a) ^ (1 / p) =
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / p)) * ENNReal.ofReal a ^ (1 / p) := by
    have e1 : ((2 : ℝ) ^ ((k : ℝ) / p)) = c ^ (1 / p) := by
      rw [hcdef, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [e1, ENNReal.ofReal_mul hc.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos hc]
  rw [hk] at key
  calc _ ≤ _ := key
    _ = _ := by ring


end OMA.S_mo_369813.Aux

open OMA.S_mo_369813 OMA.S_mo_369813.Aux MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_369813.main := by
  intro p hp φ _
  set Ct : ENNReal := (2 * ∫⁻ y, ‖φ y‖ₑ) ^ ((p - 1) / p) *
    (ENNReal.ofReal (∫ x, ‖SchwartzMap.derivCLM ℝ ℂ φ x‖)) ^ (1 / p) with hCt
  have hp0 : 0 < p := by linarith
  have hfin : ∫⁻ y, ‖φ y‖ₑ ≠ ⊤ := φ.integrable.hasFiniteIntegral.ne
  have hCtop : Ct ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by apply div_nonneg <;> linarith)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  refine ⟨Ct.toReal + 1, by positivity, fun k f hf => ?_⟩
  have hle : Ct ≤ ENNReal.ofReal (Ct.toReal + 1) := by
    calc Ct = ENNReal.ofReal Ct.toReal := (ENNReal.ofReal_toReal hCtop).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  calc pVar p (conv f (dyad (⇑φ) k))
      ≤ Ct * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / p)) * eLpNorm f (ENNReal.ofReal p) volume :=
        dyad_bound p hp φ k f hf
    _ ≤ ENNReal.ofReal (Ct.toReal + 1) * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / p)) *
          eLpNorm f (ENNReal.ofReal p) volume := by gcongr
    _ = ENNReal.ofReal ((Ct.toReal + 1) * (2 : ℝ) ^ ((k : ℝ) / p)) *
          eLpNorm f (ENNReal.ofReal p) volume := by
        rw [ENNReal.ofReal_mul (by positivity)]
