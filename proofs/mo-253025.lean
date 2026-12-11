import OMAStatements.S_mo_253025

namespace OMA.Mo253025Helper

open OMA.S_mo_253025

private noncomputable def ratio : Reg :=
  ⟨res (MvPolynomial.X 1) * (fun p : U => (p.val 0)⁻¹),
    Reg.mul_mem
      ((show res.range ≤ Reg from le_sup_left
        (b := Algebra.adjoin ℂ {fun p : U => (p.val 0)⁻¹})) ⟨_, rfl⟩)
      ((show Algebra.adjoin ℂ {fun p : U => (p.val 0)⁻¹} ≤ Reg from
        le_sup_right (a := res.range)) (Algebra.subset_adjoin (by simp)))⟩

private theorem ratio_apply (p : U) : ratio.val p = p.val 1 * (p.val 0)⁻¹ := by
  change res (MvPolynomial.X 1) p * (p.val 0)⁻¹ = _
  rw [res, MvPolynomial.aeval_X]

private theorem ratio_invariant (t : ℂˣ) (p : U) : ratio.val (actU t p) = ratio.val p := by
  rw [ratio_apply, ratio_apply]
  change ((t : ℂ) * p.val 1) * ((t : ℂ) * p.val 0)⁻¹ = _
  field_simp [t.ne_zero, p.property]

private theorem inv_constant (f : Inv) (p : Plane) :
    MvPolynomial.eval p f.val = MvPolynomial.eval (0 : Plane) f.val := by
  have hf : ∀ t p, MvPolynomial.eval (act t p) f.val = MvPolynomial.eval p f.val :=
    f.property
  have h : Set.EqOn (fun z : ℂ => MvPolynomial.eval (fun i => z * p i) f.val)
      (fun _ => MvPolynomial.eval p f.val) ({0}ᶜ : Set ℂ) := by
    intro z hz
    have hz' : z ≠ 0 := by simpa using hz
    exact hf (Units.mk0 z hz') p
  have hc : Continuous (fun z : ℂ => MvPolynomial.eval (fun i => z * p i) f.val) :=
    (MvPolynomial.continuous_eval f.val).comp (continuous_pi fun i =>
      continuous_id.mul continuous_const)
  have hz := h.closure hc continuous_const
    (show (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) by simp)
  simpa using hz.symm

private theorem res_apply (f : Pol) (p : U) : res f p = MvPolynomial.eval p.val f := by
  change ((Pi.evalAlgHom ℂ (fun _ : U => ℂ) p).comp res) f = _
  rw [res, MvPolynomial.comp_aeval]
  rfl

end OMA.Mo253025Helper

open OMA.S_mo_253025 OMA.Mo253025Helper

theorem OMA.solution : type_of% @OMA.S_mo_253025.main := by
  refine ⟨Polynomial.aeval ratio, ?_, ?_⟩
  · intro r t p
    let atPoint (q : U) : Reg →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ (fun _ : U => ℂ) q).comp Reg.val
    change ((atPoint (actU t p)).comp (Polynomial.aeval ratio)) r =
      ((atPoint p).comp (Polynomial.aeval ratio)) r
    rw [← Polynomial.aeval_algHom, ← Polynomial.aeval_algHom]
    exact congrArg (fun z : ℂ => Polynomial.aeval z r) (ratio_invariant t p)
  · rintro ⟨ψ, hψ⟩
    have hX : restriction (ψ Polynomial.X) = ratio := by
      simpa only [AlgHom.comp_apply, Polynomial.aeval_X] using
        congrArg (fun f : Polynomial ℂ →ₐ[ℂ] Reg => f Polynomial.X) hψ
    let p : U := ⟨fun i => if i = 0 then 1 else 0, by simp⟩
    let q : U := ⟨fun _ => 1, by simp⟩
    have hp : res (ψ Polynomial.X).val p = ratio.val p :=
      congrArg (fun f : Reg => f.val p) hX
    have hq : res (ψ Polynomial.X).val q = ratio.val q :=
      congrArg (fun f : Reg => f.val q) hX
    have he : ratio.val p = ratio.val q := by
      rw [← hp, ← hq, res_apply, res_apply,
        inv_constant (ψ Polynomial.X) p.val, inv_constant (ψ Polynomial.X) q.val]
    rw [ratio_apply, ratio_apply] at he
    have h01 : (0 : ℂ) = 1 := by
      simpa [p, q] using he
    exact zero_ne_one h01
