import OMAStatements.S_mo_334363
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_334363

noncomputable def kk (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  4*x*(1+x^2)*iteratedDeriv 2 f x + (1+x^2)^2*iteratedDeriv 3 f x
noncomputable def hh (f : ℝ → ℝ) (x : ℝ) : ℝ := (1+x^2)^2 * iteratedDeriv 2 f x
noncomputable def f1 (η : ℝ) : ℝ := 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2))

lemma e2 (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma hp (x : ℝ) : HasDerivAt (fun x : ℝ => (1+x^2)^2) (4*x*(1+x^2)) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_add 1).pow 2
  exact h.congr_deriv (by simp <;> ring)

lemma hq (x : ℝ) : HasDerivAt (fun x : ℝ => 4*x*(1+x^2)) (4*(1+3*x^2)) x := by
  have h := ((hasDerivAt_id' x).const_mul 4).mul (((hasDerivAt_id' x).pow 2).const_add 1)
  exact h.congr_deriv (by simp <;> ring)

lemma core (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) :
    (∀ x, HasDerivAt (hh f) (kk f x) x) ∧ (∀ x, HasDerivAt (kk f) (L f x) x) := by
  have d2 : Differentiable ℝ (iteratedDeriv 2 f) := hf.differentiable_iteratedDeriv 2 (by norm_num)
  have d3 : Differentiable ℝ (iteratedDeriv 3 f) := hf.differentiable_iteratedDeriv 3 (by norm_num)
  have e3 : deriv (iteratedDeriv 2 f) = iteratedDeriv 3 f := (iteratedDeriv_succ).symm
  have e4 : deriv (iteratedDeriv 3 f) = iteratedDeriv 4 f := (iteratedDeriv_succ).symm
  have g2 : ∀ x, HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := fun x => by
    have := (d2 x).hasDerivAt
    rwa [e3] at this
  have g3 : ∀ x, HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f x) x := fun x => by
    have := (d3 x).hasDerivAt
    rwa [e4] at this
  constructor
  · intro x
    have h := (hp x).mul (g2 x)
    exact h.congr_deriv (by unfold kk; ring)
  · intro x
    have h := ((hq x).mul (g2 x)).add ((hp x).mul (g3 x))
    exact h.congr_deriv (by unfold L; ring)

lemma part1 (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) :
    (∀ η, L f η = 0) ↔ ∃ A B : ℝ, ∀ η, iteratedDeriv 2 f η = (A * η + B) / (1 + η ^ 2) ^ 2 := by
  obtain ⟨hA, hB⟩ := core f hf
  constructor
  · intro hL
    have hc : ∀ x, kk f x = kk f 0 := fun x =>
      is_const_of_deriv_eq_zero (fun x => (hB x).differentiableAt)
        (fun x => by rw [(hB x).deriv, hL x]) x 0
    have hc2 : ∀ x y, hh f x - kk f 0 * x = hh f y - kk f 0 * y :=
      is_const_of_deriv_eq_zero (f := fun x => hh f x - kk f 0 * x)
        (fun x => ((hA x).sub ((hasDerivAt_id' x).const_mul (kk f 0))).differentiableAt)
        (fun x => by
          have h := (hA x).sub ((hasDerivAt_id' x).const_mul (kk f 0))
          have h2 : HasDerivAt (fun x => hh f x - kk f 0 * x) 0 x := by
            refine h.congr_deriv ?_
            rw [hc x]; ring
          exact h2.deriv)
    refine ⟨kk f 0, hh f 0, fun η => ?_⟩
    have h3 := hc2 η 0
    have h4 : hh f η = kk f 0 * η + hh f 0 := by linarith
    rw [eq_div_iff (by positivity), ← h4]
    unfold hh; ring
  · rintro ⟨A, B, h⟩ η
    have hl : hh f = fun x => A*x+B := funext fun x => by
      unfold hh; rw [h x]; field_simp
    have hk : kk f = fun _ => A := funext fun x => (hA x).unique (by
      rw [hl]
      exact (((hasDerivAt_id' x).const_mul A).add_const B).congr_deriv (by ring))
    have := hB η
    rw [hk] at this
    exact this.unique (hasDerivAt_const η A)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_334363.main := by
  refine ⟨fun f hf => OMA_Helpers.part1 f hf, ?_⟩
  intro hall
  change ∀ η, OMA.S_mo_334363.L OMA_Helpers.f1 η = 0 at hall
  have hcd : ContDiff ℝ 4 OMA_Helpers.f1 := by
    unfold OMA_Helpers.f1
    apply ContDiff.mul contDiff_const
    apply ContDiff.add Real.contDiff_arctan
    apply ContDiff.div contDiff_id (by fun_prop)
    intro x; positivity
  have hd : ∀ x, HasDerivAt OMA_Helpers.f1 (4/Real.pi/(1+x^2)^2) x := fun x => by
    have hs : HasDerivAt (fun y : ℝ => 1 + y^2) (2*x) x :=
      (((hasDerivAt_id' x).pow 2).const_add 1).congr_deriv (by simp)
    have hu : HasDerivAt (fun y : ℝ => y / (1 + y^2)) ((1*(1+x^2) - x*(2*x))/(1+x^2)^2) x :=
      (hasDerivAt_id' x).div hs (by positivity)
    have h2 : HasDerivAt (fun y : ℝ => Real.arctan y + y / (1 + y^2))
        (1/(1+x^2) + (1*(1+x^2) - x*(2*x))/(1+x^2)^2) x := (Real.hasDerivAt_arctan x).add hu
    have h := h2.const_mul (2/Real.pi)
    have hpi := Real.pi_pos
    exact h.congr_deriv (by field_simp; ring)
  have hd' : deriv OMA_Helpers.f1 = fun x => 4/Real.pi/(1+x^2)^2 := funext fun x => (hd x).deriv
  have hdd : ∀ x, HasDerivAt (fun x : ℝ => 4/Real.pi/(1+x^2)^2)
      (4/Real.pi*(-(4*x*(1+x^2))/((1+x^2)^2)^2)) x := fun x => by
    have h := (hasDerivAt_const x (4/Real.pi)).div (OMA_Helpers.hp x) (by positivity : (1+x^2)^2 ≠ 0)
    exact h.congr_deriv (by ring)
  have h2 : ∀ x, iteratedDeriv 2 OMA_Helpers.f1 x = 4/Real.pi*(-(4*x*(1+x^2))/((1+x^2)^2)^2) :=
    fun x => by rw [OMA_Helpers.e2, hd']; exact (hdd x).deriv
  obtain ⟨A, B, h⟩ := (OMA_Helpers.part1 _ hcd).1 hall
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  rw [h2] at e0 e1 e2
  have hpi := Real.pi_pos
  field_simp at e0 e1 e2
  nlinarith
