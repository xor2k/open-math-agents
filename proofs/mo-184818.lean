import OMAStatements.S_mo_184818
import Mathlib

namespace OMA.P_mo_184818

open MeasureTheory ProbabilityTheory OMA.S_mo_184818
open scoped NNReal ENNReal

lemma measurable_sqVar : Measurable sqVar :=
  (measurable_id.pow_const 2).subtype_mk

lemma sqVar_ne_zero {s : ℝ} (hs : s ≠ 0) : sqVar s ≠ 0 := by
  intro h
  have h2 : ((sqVar s : ℝ≥0) : ℝ) = 0 := by rw [h]; rfl
  have h3 : s ^ 2 = 0 := h2
  exact hs (by simpa using h3)

/-- joint measurability of the conditional density -/
lemma measurable_F :
    Measurable (fun p : ℝ × ℝ × ℝ => gaussianPDF p.1 (sqVar p.2.1) p.2.2) :=
  measurable_uncurry_gaussianPDF.comp
    (measurable_fst.prodMk
      ((measurable_sqVar.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))

theorem mix (μ σ : ℝ) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (B : Set ℝ) :
    (∫⁻ m, ∫⁻ s, (gaussianReal m (sqVar s)) B ∂gaussianReal σ (b^2)
        ∂gaussianReal μ (a^2)) =
      ∫⁻ x in B, ∫⁻ m : ℝ, ∫⁻ s : ℝ,
        gaussianPDF m (sqVar s) x * gaussianPDF μ (a^2) m * gaussianPDF σ (b^2) s := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hpa : Measurable (gaussianPDF μ (a ^ 2)) := measurable_gaussianPDF _ _
  have hpb : Measurable (gaussianPDF σ (b ^ 2)) := measurable_gaussianPDF _ _
  -- the joint integrand
  have hH : Measurable (fun p : ℝ × ℝ × ℝ =>
      gaussianPDF p.1 (sqVar p.2.1) p.2.2 * gaussianPDF μ (a^2) p.1
        * gaussianPDF σ (b^2) p.2.1) :=
    (measurable_F.mul (hpa.comp measurable_fst)).mul
      (hpb.comp (measurable_fst.comp measurable_snd))
  -- inner integral in s
  have hne : ∀ᵐ s ∂gaussianReal σ (b ^ 2), s ≠ 0 := by
    have : NullSingletonClass (gaussianReal σ (b ^ 2)) := nullSingletonClass_gaussianReal hb2
    have h0 : gaussianReal σ (b ^ 2) {(0 : ℝ)} = 0 := measure_singleton 0
    rw [ae_iff]
    simp
  have hG : Measurable (fun p : ℝ × ℝ =>
      ∫⁻ x in B, gaussianPDF p.1 (sqVar p.2) x) := by
    have : Measurable (fun q : (ℝ × ℝ) × ℝ => gaussianPDF q.1.1 (sqVar q.1.2) q.2) :=
      Measurable.comp (g := fun p : ℝ × ℝ × ℝ => gaussianPDF p.1 (sqVar p.2.1) p.2.2)
        (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) measurable_F (by fun_prop)
    exact Measurable.lintegral_prod_right' (ν := volume.restrict B)
      (f := fun q : (ℝ × ℝ) × ℝ => gaussianPDF q.1.1 (sqVar q.1.2) q.2) this
  have hGm : ∀ m : ℝ, Measurable (fun s : ℝ => ∫⁻ x in B, gaussianPDF m (sqVar s) x) :=
    fun m => Measurable.comp (g := fun p : ℝ × ℝ =>
      ∫⁻ x in B, gaussianPDF p.1 (sqVar p.2) x) (f := fun s : ℝ => (m, s)) hG (by fun_prop)
  have hinner : ∀ m : ℝ, ∫⁻ s, (gaussianReal m (sqVar s)) B ∂gaussianReal σ (b^2)
      = ∫⁻ s, gaussianPDF σ (b^2) s * ∫⁻ x in B, gaussianPDF m (sqVar s) x := by
    intro m
    have h1 : ∫⁻ s, (gaussianReal m (sqVar s)) B ∂gaussianReal σ (b^2)
        = ∫⁻ s, (∫⁻ x in B, gaussianPDF m (sqVar s) x) ∂gaussianReal σ (b^2) := by
      apply lintegral_congr_ae
      filter_upwards [hne] with s hs
      exact gaussianReal_apply m (sqVar_ne_zero hs) B
    rw [h1, gaussianReal_of_var_ne_zero σ hb2,
      lintegral_withDensity_eq_lintegral_mul _ hpb (hGm m)]
    rfl
  have hK : Measurable (fun m : ℝ =>
      ∫⁻ s, gaussianPDF σ (b^2) s * ∫⁻ x in B, gaussianPDF m (sqVar s) x) := by
    have : Measurable (fun p : ℝ × ℝ =>
        gaussianPDF σ (b^2) p.2 * ∫⁻ x in B, gaussianPDF p.1 (sqVar p.2) x) :=
      (hpb.comp measurable_snd).mul hG
    exact Measurable.lintegral_prod_right' (ν := volume)
      (f := fun p : ℝ × ℝ =>
        gaussianPDF σ (b^2) p.2 * ∫⁻ x in B, gaussianPDF p.1 (sqVar p.2) x) this
  simp_rw [hinner]
  rw [gaussianReal_of_var_ne_zero μ ha2, lintegral_withDensity_eq_lintegral_mul _ hpa hK]
  -- now a pure Tonelli computation
  have e1 : ∀ m : ℝ, (gaussianPDF μ (a ^ 2) * fun m : ℝ =>
      ∫⁻ s, gaussianPDF σ (b^2) s * ∫⁻ x in B, gaussianPDF m (sqVar s) x) m
      = ∫⁻ x in B, ∫⁻ s, gaussianPDF m (sqVar s) x * gaussianPDF μ (a^2) m
          * gaussianPDF σ (b^2) s := by
    intro m
    have hHm : Measurable (fun q : ℝ × ℝ =>
        gaussianPDF m (sqVar q.1) q.2 * gaussianPDF μ (a^2) m * gaussianPDF σ (b^2) q.1) :=
      Measurable.comp (g := fun p : ℝ × ℝ × ℝ =>
          gaussianPDF p.1 (sqVar p.2.1) p.2.2 * gaussianPDF μ (a^2) p.1
            * gaussianPDF σ (b^2) p.2.1)
        (f := fun q : ℝ × ℝ => (m, q.1, q.2)) hH (by fun_prop)
    rw [← lintegral_lintegral_swap (μ := volume) (ν := volume.restrict B)
      (f := fun s x => gaussianPDF m (sqVar s) x * gaussianPDF μ (a^2) m
          * gaussianPDF σ (b^2) s) hHm.aemeasurable]
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul (gaussianPDF μ (a^2) m)
      (f := fun s => gaussianPDF σ (b ^ 2) s * ∫⁻ x in B, gaussianPDF m (sqVar s) x)
      (hpb.mul (hGm m))]
    apply lintegral_congr
    intro s
    rw [lintegral_mul_const _ ((measurable_gaussianPDF m (sqVar s)).mul_const _),
      lintegral_mul_const _ (measurable_gaussianPDF m (sqVar s))]
    ring
  rw [lintegral_congr e1]
  have hH2 : Measurable (fun q : ℝ × ℝ => ∫⁻ s, gaussianPDF q.1 (sqVar s) q.2
      * gaussianPDF μ (a^2) q.1 * gaussianPDF σ (b^2) s) := by
    have : Measurable (fun r : (ℝ × ℝ) × ℝ => gaussianPDF r.1.1 (sqVar r.2) r.1.2
        * gaussianPDF μ (a^2) r.1.1 * gaussianPDF σ (b^2) r.2) :=
      Measurable.comp (g := fun p : ℝ × ℝ × ℝ =>
          gaussianPDF p.1 (sqVar p.2.1) p.2.2 * gaussianPDF μ (a^2) p.1
            * gaussianPDF σ (b^2) p.2.1)
        (f := fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2, r.1.2)) hH (by fun_prop)
    exact Measurable.lintegral_prod_right' (ν := volume)
      (f := fun r : (ℝ × ℝ) × ℝ => gaussianPDF r.1.1 (sqVar r.2) r.1.2
        * gaussianPDF μ (a^2) r.1.1 * gaussianPDF σ (b^2) r.2) this
  exact lintegral_lintegral_swap (μ := volume) (ν := volume.restrict B)
    (f := fun m x => ∫⁻ s, gaussianPDF m (sqVar s) x
      * gaussianPDF μ (a^2) m * gaussianPDF σ (b^2) s) hH2.aemeasurable

end OMA.P_mo_184818

theorem OMA.solution : type_of% @OMA.S_mo_184818.main :=
  fun μ σ a b ha hb B _ => OMA.P_mo_184818.mix μ σ a b ha hb B

