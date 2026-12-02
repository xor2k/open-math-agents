import OMAStatements.S_mo_330359
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open OMA.S_mo_330359

namespace OMA.S_mo_330359.Proof

private noncomputable def L' (x : ℝ) : ℝ :=
  1 + Real.exp x * Real.log x + Real.exp x / x

private noncomputable def L'' (x : ℝ) : ℝ :=
  Real.exp x * Real.log x + 2 * Real.exp x / x - Real.exp x / x ^ 2

private lemma hasDerivAt_L {x : ℝ} (hx : 0 < x) : HasDerivAt L (L' x) x := by
  have h1 : HasDerivAt (fun t => t + Real.exp t * Real.log t)
      (1 + (Real.exp x * Real.log x + Real.exp x * x⁻¹)) x :=
    (hasDerivAt_id x).add ((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne'))
  refine h1.congr_deriv ?_
  unfold L'
  ring

private lemma hasDerivAt_L' {x : ℝ} (hx : 0 < x) : HasDerivAt L' (L'' x) x := by
  have h1 : HasDerivAt (fun t => 1 + Real.exp t * Real.log t + Real.exp t / t)
      (0 + (Real.exp x * Real.log x + Real.exp x * x⁻¹) +
        (Real.exp x * x - Real.exp x * 1) / x ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).add
      ((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne'))).add
      ((Real.hasDerivAt_exp x).div (hasDerivAt_id x) hx.ne')
  refine h1.congr_deriv ?_
  unfold L''
  field_simp [hx.ne']
  ring

private lemma L_ode {x : ℝ} (hx : 0 < x) :
    x * L'' x - (2 * x - 1) * L' x + (x - 1) * L x = x ^ 2 - 3 * x + 1 := by
  unfold L L' L''
  field_simp [hx.ne']
  ring

private lemma L_one : L 1 = 1 := by
  simp [L]

private lemma L'_one : L' 1 = Real.exp 1 + 1 := by
  simp [L']
  ring

private lemma L''_one : L'' 1 = Real.exp 1 := by
  simp [L'']
  ring

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  refine h.congr_deriv ?_
  ring

private lemma isConst_on_Ioi {g : ℝ → ℝ} (hg : ∀ x, 0 < x → HasDerivAt g 0 x)
    {x : ℝ} (hx : 0 < x) : g x = g 1 := by
  have hconv : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi 0
  exact Convex.is_const_of_fderivWithin_eq_zero hconv
    (fun y hy => (hg y hy).hasDerivWithinAt.differentiableWithinAt)
    (fun y hy => by
      have h := ((hg y hy).hasDerivWithinAt (s := Set.Ioi 0)).hasFDerivWithinAt
      rw [h.fderivWithin (uniqueDiffOn_Ioi 0 y hy)]
      simp)
    hx (by norm_num)

end OMA.S_mo_330359.Proof

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hf
  constructor
  · rintro ⟨hode, hf1, hf''1⟩ x hx
    let v : ℝ → ℝ := fun t => Real.exp (-t) * (f t - L t)
    let v' : ℝ → ℝ := fun t => Real.exp (-t) * (f' t - OMA.S_mo_330359.Proof.L' t - (f t - L t))
    let w : ℝ → ℝ := fun t => t * v' t
    have hv : ∀ t, 0 < t → HasDerivAt v (v' t) t := by
      intro t ht
      have hd := (OMA.S_mo_330359.Proof.hasDerivAt_exp_neg t).mul
        ((hf t ht).1.sub (OMA.S_mo_330359.Proof.hasDerivAt_L ht))
      refine hd.congr_deriv ?_
      dsimp [v']
      ring
    have hw : ∀ t, 0 < t → HasDerivAt w 0 t := by
      intro t ht
      have hsub : HasDerivAt (fun s => f' s - OMA.S_mo_330359.Proof.L' s - (f s - L s))
          (f'' t - OMA.S_mo_330359.Proof.L'' t - (f' t - OMA.S_mo_330359.Proof.L' t)) t :=
        ((hf t ht).2.sub (OMA.S_mo_330359.Proof.hasDerivAt_L' ht)).sub
          ((hf t ht).1.sub (OMA.S_mo_330359.Proof.hasDerivAt_L ht))
      have hv' : HasDerivAt v'
          (Real.exp (-t) * (f'' t - OMA.S_mo_330359.Proof.L'' t -
            2 * (f' t - OMA.S_mo_330359.Proof.L' t) + (f t - L t))) t := by
        have hd := (OMA.S_mo_330359.Proof.hasDerivAt_exp_neg t).mul hsub
        refine hd.congr_deriv ?_
        ring
      have hwt := (hasDerivAt_id t).mul hv'
      refine hwt.congr_deriv ?_
      have hode_t := hode t ht
      have hL_t := OMA.S_mo_330359.Proof.L_ode ht
      calc 1 * v' t + id t * (Real.exp (-t) * (f'' t - OMA.S_mo_330359.Proof.L'' t -
            2 * (f' t - OMA.S_mo_330359.Proof.L' t) + (f t - L t)))
          = Real.exp (-t) * ((t * f'' t - (2 * t - 1) * f' t + (t - 1) * f t) -
              (t * OMA.S_mo_330359.Proof.L'' t - (2 * t - 1) * OMA.S_mo_330359.Proof.L' t +
                (t - 1) * L t)) := by dsimp [v']; ring
        _ = 0 := by rw [hode_t, hL_t]; ring
    have hw_const : ∀ t, 0 < t → w t = w 1 := fun t ht =>
      OMA.S_mo_330359.Proof.isConst_on_Ioi hw ht
    have hf'1 : f' 1 = Real.exp 1 + 1 := by
      have h1 := hode 1 zero_lt_one
      rw [hf1, hf''1] at h1
      linarith
    have hw1 : w 1 = 0 := by
      dsimp [w, v']
      rw [hf1, hf'1, OMA.S_mo_330359.Proof.L_one, OMA.S_mo_330359.Proof.L'_one]
      ring
    have hv_zero : ∀ t, 0 < t → HasDerivAt v 0 t := by
      intro t ht
      have hwt := hw_const t ht
      rw [hw1] at hwt
      have hv't : v' t = 0 := (mul_eq_zero.mp hwt).resolve_left ht.ne'
      simpa [hv't] using hv t ht
    have hv_const := OMA.S_mo_330359.Proof.isConst_on_Ioi hv_zero hx
    have hv1 : v 1 = 0 := by
      dsimp [v]
      rw [hf1, OMA.S_mo_330359.Proof.L_one]
      ring
    rw [hv1] at hv_const
    have hfl : f x - L x = 0 :=
      (mul_eq_zero.mp hv_const).resolve_left (Real.exp_ne_zero (-x))
    linarith
  · intro hf_eq
    have hnhds : ∀ x, 0 < x → f =ᶠ[nhds x] L := fun x hx =>
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hf_eq
    have hf'_eq : ∀ x, 0 < x → f' x = OMA.S_mo_330359.Proof.L' x := by
      intro x hx
      have hL : HasDerivAt L (f' x) x := (hf x hx).1.congr_of_eventuallyEq (hnhds x hx).symm
      exact hL.unique (OMA.S_mo_330359.Proof.hasDerivAt_L hx)
    have hnhds' : ∀ x, 0 < x → f' =ᶠ[nhds x] OMA.S_mo_330359.Proof.L' := fun x hx =>
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hf'_eq
    have hf''_eq : ∀ x, 0 < x → f'' x = OMA.S_mo_330359.Proof.L'' x := by
      intro x hx
      have hL' : HasDerivAt OMA.S_mo_330359.Proof.L' (f'' x) x :=
        (hf x hx).2.congr_of_eventuallyEq (hnhds' x hx).symm
      exact hL'.unique (OMA.S_mo_330359.Proof.hasDerivAt_L' hx)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hf_eq x hx, hf'_eq x hx, hf''_eq x hx]
      exact OMA.S_mo_330359.Proof.L_ode hx
    · rw [hf_eq 1 zero_lt_one]
      exact OMA.S_mo_330359.Proof.L_one
    · rw [hf''_eq 1 zero_lt_one]
      exact OMA.S_mo_330359.Proof.L''_one
