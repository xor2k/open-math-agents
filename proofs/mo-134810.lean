import OMAStatements.S_mo_134810
import Mathlib

namespace OMA_Helpers
open Complex

theorem const_of_exp (d : ℂ → ℂ) (hd : Continuous d) (h : ∀ z, exp (d z) = 1) :
    ∀ z, d z = d 0 := by
  obtain ⟨F, _, uniq⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (ContinuousMap.const ℂ (1 : ℂ)) (a₀ := (0 : ℂ)) (e₀ := d 0) (h 0) (fun _ => by simp)
  have h1 := uniq ⟨d, hd⟩ ⟨rfl, funext h⟩
  have h2 := uniq (ContinuousMap.const ℂ (d 0)) ⟨rfl, funext (fun _ => h 0)⟩
  intro z
  have := congrArg (fun G : C(ℂ, ℂ) => G z) (h1.trans h2.symm)
  simpa using this

end OMA_Helpers

open Complex OMA.S_mo_134810 in
theorem OMA.solution : type_of% @OMA.S_mo_134810.main := by
  intro E _ _ _ _ a ha0 hac
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    constructor
    · intro h
      have h1 := h 1
      simp only [movePt, Prod.mk.injEq] at h1
      obtain ⟨h1, h2⟩ := h1
      have e1 : exp 1 ≠ 1 := by
        intro he
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
        have := congrArg Complex.re hn
        simp at this
      have e2 : exp (-1) ≠ 1 := by
        intro he
        apply e1
        have := congrArg (fun w => w⁻¹) he
        simpa [Complex.exp_neg] using this
      have hx : x = 0 := by
        by_contra hx
        exact e1 (mul_right_cancel₀ hx (by simpa using h1))
      have hy : y = 0 := by
        by_contra hy
        exact e2 (mul_right_cancel₀ hy (by simpa using h2))
      simp [hx, hy]
    · intro h z
      simp only [Prod.ext_iff] at h
      obtain ⟨h1, h2⟩ := h
      simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
      subst h1 h2
      simp [movePt]
  · intro f hf hf0 hinv
    obtain ⟨x0⟩ := (inferInstance : Nonempty (E × Plane))
    obtain ⟨F, hF, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨f, hf⟩ (a₀ := x0) (e₀ := log (f x0)) (exp_log (hf0 x0)) (fun x => hf0 x)
    have hFe : ∀ x, exp (F x) = f x := fun x => congrFun hF.2 x
    refine ⟨F, F.continuous, ?_, hFe⟩
    intro z e p
    have hcont : Continuous fun w : ℂ => F (a w e, movePt w p) - F (e, p) := by
      refine Continuous.sub ?_ continuous_const
      refine F.continuous.comp ?_
      refine (hac e).prodMk ?_
      unfold movePt
      fun_prop
    have := OMA_Helpers.const_of_exp _ hcont (fun w => by
      rw [Complex.exp_sub, hFe, hFe, hinv, div_self (hf0 _)]) z
    have h0 : F (a 0 e, movePt 0 p) - F (e, p) = 0 := by
      simp [ha0, movePt]
    rw [h0] at this
    exact sub_eq_zero.mp this
  · refine ⟨fun x => 1 - x.2.1 * x.2.2, by fun_prop, ?_, ?_, ?_, ?_⟩
    · intro z e p
      simp only [movePt]
      have : exp z * exp (-z) = 1 := by rw [← Complex.exp_add]; simp
      linear_combination (-(p.1 * p.2)) * this
    · intro e; simp
    · intro e p; exact p.2
    · rintro ⟨L, hL, hLe⟩
      obtain ⟨e0⟩ := (inferInstance : Nonempty E)
      let γ : ℂ → Cut := fun w => ⟨((1 : ℂ), 1 - exp w), by simp [Complex.exp_ne_zero]⟩
      have hγ : Continuous γ := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      have hcont : Continuous fun w : ℂ => L (e0, γ w) - w := by
        refine Continuous.sub ?_ continuous_id
        exact hL.comp (continuous_const.prodMk hγ)
      have key := OMA_Helpers.const_of_exp _ hcont (fun w => by
        rw [Complex.exp_sub, hLe]
        simp [γ])
        (2 * Real.pi * I)
      have hg : γ (2 * Real.pi * I) = γ 0 := by
        apply Subtype.ext
        simp [γ]
      rw [hg] at key
      have : (2 * Real.pi * I : ℂ) = 0 := by linear_combination -key
      simp [Real.pi_ne_zero, Complex.I_ne_zero] at this
