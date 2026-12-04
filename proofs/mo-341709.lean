import OMAStatements.S_mo_341709
open OMA.S_mo_341709
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_341709.main := by
  classical
  intro G X _ _ _ μ _ pres m q a coord
  let K (g : G) : Lp ℂ ∞ μ →ₗᵢ[ℂ] Lp ℂ ∞ μ :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun x : X => g⁻¹ • x) (pres g⁻¹)
  have hK (g : G) (f : Lp ℂ ∞ μ) :
      (K g f : X → ℂ) =ᵐ[μ] fun x => f (g⁻¹ • x) :=
    Lp.coeFn_compMeasurePreserving f (pres g⁻¹)
  have pull (g : G) {u v : X → ℂ} (h : u =ᵐ[μ] v) :
      (fun x => u (g⁻¹ • x)) =ᵐ[μ] fun x => v (g⁻¹ • x) :=
    h.comp_tendsto (pres g⁻¹).quasiMeasurePreserving.tendsto_ae
  have hOne (f : Lp ℂ ∞ μ) : K 1 f = f := by
    apply Lp.ext
    simpa only [inv_one, one_smul] using hK 1 f
  have hMul (g h : G) (f : Lp ℂ ∞ μ) : K (g * h) f = K g (K h f) := by
    apply Lp.ext
    have hr := (hK g (K h f)).trans (pull g (hK h f))
    exact (hK (g * h) f).trans (by
      simpa only [mul_inv_rev, mul_smul] using hr.symm)
  have hSurj (g : G) : Function.Surjective (K g) := by
    intro f
    refine ⟨K g⁻¹ f, ?_⟩
    rw [← hMul, mul_inv_cancel]
    exact hOne f
  let α (g : G) : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ μ :=
    LinearIsometryEquiv.ofSurjective (K g) (hSurj g)
  refine ⟨α, hK, hOne, hMul, ?_⟩
  intro g n b f hf
  change (K g f : X → ℂ) =ᵐ[μ] _
  refine ((hK g f).trans (pull g hf)).trans ?_
  apply Filter.Eventually.of_forall
  intro x
  have hc : q n (g⁻¹ • x) + a g n = q n x := by
    simpa only [smul_smul, mul_inv_cancel, one_smul] using
      (coord g n (g⁻¹ • x)).symm
  have hb : q n (g⁻¹ • x) = b ↔ q n x = b + a g n := by
    rw [← hc, add_right_cancel_iff]
  simp only [hb]
