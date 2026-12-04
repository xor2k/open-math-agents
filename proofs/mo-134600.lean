import OMAStatements.S_mo_134600

open OMA.S_mo_134600
open Filter Topology

lemma mo134600_completed_reflection (xi : Bool) (z : ℂ) :
    completed xi (1 - z) = completed xi z := by
  have h : (1 - z) * (1 - z - 1) / 2 = z * (z - 1) / 2 := by ring
  unfold completed
  rw [h, completedRiemannZeta_one_sub]

lemma mo134600_weight_mul (xi : Bool) (z : ℂ) (hz : z ≠ 0)
    (hw : weight xi z ≠ 0) : weight xi z * riemannZeta z = completed xi z := by
  have hg : Complex.Gammaℝ z ≠ 0 := by
    intro he
    exact hw (by simp [weight, he])
  unfold weight completed
  rw [mul_assoc, riemannZeta_def_of_ne_zero hz]
  field_simp [hg]

lemma mo134600_completed_hasDerivAt (xi : Bool) (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1)
    (hd : DifferentiableAt ℂ (weight xi) z) (hw : weight xi z ≠ 0) :
    HasDerivAt (completed xi)
      (deriv (weight xi) z * riemannZeta z + weight xi z * deriv riemannZeta z) z := by
  have he : completed xi =ᶠ[𝓝 z] (fun u => weight xi u * riemannZeta u) := by
    have hne : ∀ᶠ u in 𝓝 z, u ≠ (0 : ℂ) := continuousAt_id.eventually_ne h0
    filter_upwards [hne, hd.continuousAt.eventually_ne hw] with u hu huw
    exact (mo134600_weight_mul xi u hu huw).symm
  exact (hd.hasDerivAt.mul (differentiableAt_riemannZeta h1).hasDerivAt).congr_of_eventuallyEq he

lemma mo134600_weight_deriv_mul (xi : Bool) (z : ℂ) (hz : z ≠ 0)
    (hw : weight xi z ≠ 0) :
    deriv (weight xi) z * riemannZeta z =
      completed xi z * (deriv (weight xi) z / weight xi z) := by
  rw [← mo134600_weight_mul xi z hz hw]
  field_simp [hw]

theorem OMA.solution : type_of% @OMA.S_mo_134600.main := by
  intro xi s hs0 hs1 hds hdt hws hwt D N hD
  have ht0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have ht1 : 1 - s ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have hder_s := mo134600_completed_hasDerivAt xi s hs0 hs1 hds hws
  have hder_t := mo134600_completed_hasDerivAt xi (1 - s) ht0 ht1 hdt hwt
  have hreflect : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
    have hf : (fun z : ℂ => 1 - z) = ((fun _ : ℂ => (1 : ℂ)) - id) := rfl
    rw [hf]
    simpa only [zero_sub] using (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)
  have heq : (fun z : ℂ => completed xi (1 - z)) = completed xi :=
    funext (mo134600_completed_reflection xi)
  have hcomp := hder_t.comp s hreflect
  change HasDerivAt (fun z : ℂ => completed xi (1 - z)) (_ * -1) s at hcomp
  rw [heq] at hcomp
  have hsum : (deriv (weight xi) s * riemannZeta s + weight xi s * deriv riemannZeta s) +
      (deriv (weight xi) (1 - s) * riemannZeta (1 - s) +
        weight xi (1 - s) * deriv riemannZeta (1 - s)) = 0 := by
    have h := hder_s.deriv.symm.trans hcomp.deriv
    linear_combination h
  rw [mo134600_weight_deriv_mul xi s hs0 hws,
    mo134600_weight_deriv_mul xi (1 - s) ht0 hwt, mo134600_completed_reflection xi s] at hsum
  have hbalance : completed xi s * D = -N := by
    dsimp [D, N]
    linear_combination hsum
  have hvalue : completed xi s = -N / D := (eq_div_iff hD).2 hbalance
  refine ⟨hvalue, ?_⟩
  constructor
  · intro hc
    simpa [hc] using hbalance.symm
  · intro hn
    simp [hvalue, hn]
