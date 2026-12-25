import OMAStatements.S_mo_313305
import Mathlib

open OMA.S_mo_313305

theorem OMA.solution : type_of% @OMA.S_mo_313305.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Section pushforward under rho = pi o nu
    intro X W M π ν ρ hcomp γ hsec x
    rw [← hcomp (γ x), hsec x]
  · -- (2) Lepagean congruence implies pullback equality
    intro X W M ν γ T Lform η Θ hcong hvan x t
    rw [hcong x t, hvan x t, add_zero]
  · -- (3) Poincare-Cartan modulo contact form
    intro L Lv dt dq v
    refine ⟨by unfold poincareCartan contactForm; ring, fun hc => ?_⟩
    unfold poincareCartan contactForm at *; linear_combination Lv * hc
  · -- (4) Holonomic lift kills contact form and pulls back to L
    intro q L Lv t _
    exact ⟨by unfold contactForm; ring, by unfold poincareCartan; ring⟩
  · -- (5) Free particle Poincare-Cartan = v dq - (v^2/2) dt
    intro dt dq v
    unfold poincareCartan; ring
