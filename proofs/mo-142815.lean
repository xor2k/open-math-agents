import OMAStatements.S_mo_142815

open OMA.S_mo_142815
open MeasureTheory ProbabilityTheory

theorem OMA.path_meas (g : ℝ → ℝ) (hg : Measurable g) :
    ∀ n, Measurable (fun z : ℝ × (Fin n → ℝ) => path g n z.1 z.2) := by
  intro n
  induction n with
  | zero =>
    refine measurable_pi_lambda _ (fun i => Fin.elim0 i)
  | succ n ih =>
    have h0 : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => g z.1 + z.2 0) :=
      (hg.comp measurable_fst).add ((measurable_pi_apply 0).comp measurable_snd)
    have ht : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => Fin.tail z.2) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    refine measurable_pi_lambda _ (fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [path, Fin.cons_zero] using h0
    · simp only [path, Fin.cons_succ]
      exact (measurable_pi_apply j).comp (ih.comp (h0.prodMk ht))

theorem OMA.weight_meas (g : ℝ → ℝ) (hg : Measurable g) (v : NNReal) :
    ∀ n, Measurable (fun z : ℝ × (Fin n → ℝ) => weight g v n z.1 z.2) := by
  intro n
  induction n with
  | zero => simp only [weight]; exact measurable_const
  | succ n ih =>
    simp only [weight]
    have h0 : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have ht : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => Fin.tail z.2) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    refine Measurable.mul ?_ (ih.comp (h0.prodMk ht))
    have : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => gaussianPDFReal (g z.1) v (z.2 0)) := by
      unfold gaussianPDFReal
      have hg' : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => g z.1) := hg.comp measurable_fst
      fun_prop
    exact this.ennreal_ofReal

theorem OMA.cons_meas (n : ℕ) : Measurable (fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

theorem OMA.split (n : ℕ) (μ : Fin (n+1) → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (H : (Fin (n+1) → ℝ) → ENNReal) (hH : Measurable H) :
    ∫⁻ p, H p ∂(Measure.pi μ)
      = ∫⁻ a, ∫⁻ b, H (Fin.cons a b) ∂(Measure.pi fun j : Fin n => μ j.succ) ∂(μ 0) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  rw [← h.lintegral_comp hH]
  rw [lintegral_prod]
  · simp only [Fin.zero_succAbove]
    refine lintegral_congr (fun a => lintegral_congr (fun b => ?_))
    congr 1
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  · exact (hH.comp (MeasurableEquiv.measurable _)).aemeasurable

theorem OMA.paths (g : ℝ → ℝ) (hg : Measurable g) (v : NNReal) (hv : v ≠ 0) :
    ∀ (n : ℕ) (x₀ : ℝ) (F : (Fin n → ℝ) → ENNReal), Measurable F →
      ∫⁻ ξ, F (path g n x₀ ξ) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v)
        = ∫⁻ p, weight g v n x₀ p * F p := by
  intro n
  induction n with
  | zero =>
    intro x₀ F hF
    have e1 : ∀ ξ : Fin 0 → ℝ, path g 0 x₀ ξ = Fin.elim0 := fun ξ => rfl
    have e2 : ∀ p : Fin 0 → ℝ, weight g v 0 x₀ p * F p = F Fin.elim0 := by
      intro p
      have : p = Fin.elim0 := Subsingleton.elim _ _
      rw [this]; simp [weight]
    simp only [e1, e2, lintegral_const, volume_pi, Measure.pi_univ, Finset.univ_eq_empty,
      Finset.prod_empty]
  | succ n ih =>
    intro x₀ F hF
    have hm1 : Measurable (fun ξ : Fin (n+1) → ℝ => F (path g (n+1) x₀ ξ)) :=
      hF.comp ((OMA.path_meas g hg (n+1)).comp (measurable_const.prodMk measurable_id))
    have hm2 : Measurable (fun p : Fin (n+1) → ℝ => weight g v (n+1) x₀ p * F p) :=
      ((OMA.weight_meas g hg v (n+1)).comp (measurable_const.prodMk measurable_id)).mul hF
    rw [OMA.split n _ _ hm1, volume_pi, OMA.split n _ _ hm2]
    let G : ℝ → ENNReal := fun y => ∫⁻ b, weight g v n y b * F (Fin.cons y b)
    have hG : Measurable G := by
      refine Measurable.lintegral_prod_right'
        (f := fun z : ℝ × (Fin n → ℝ) => weight g v n z.1 z.2 * F (Fin.cons z.1 z.2)) ?_
      exact (OMA.weight_meas g hg v n).mul (hF.comp (OMA.cons_meas n))
    have hL : ∀ a : ℝ, (∫⁻ b, F (path g (n+1) x₀ (Fin.cons a b))
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v)) = G (g x₀ + a) := by
      intro a
      simp only [path, Fin.cons_zero, Fin.tail_cons]
      exact ih (g x₀ + a) (fun q => F (Fin.cons (g x₀ + a) q))
        (hF.comp ((OMA.cons_meas n).comp (measurable_const.prodMk measurable_id)))
    have hR : ∀ a : ℝ, (∫⁻ b, weight g v (n+1) x₀ (Fin.cons a b) * F (Fin.cons a b)
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) = gaussianPDF (g x₀) v a * G a := by
      intro a
      simp only [weight, Fin.cons_zero, Fin.tail_cons, mul_assoc, G, volume_pi]
      rw [lintegral_const_mul]
      exact ((OMA.weight_meas g hg v n).comp (measurable_const.prodMk measurable_id)).mul
        (hF.comp ((OMA.cons_meas n).comp (measurable_const.prodMk measurable_id)))
    simp only [hL, hR]
    have hmap : Measure.map (fun a => g x₀ + a) (gaussianReal 0 v) = gaussianReal (g x₀) v := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [← lintegral_map hG (measurable_const_add (g x₀)), hmap, gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hG]
    rfl

theorem OMA.response (m y : ℝ) (v : NNReal) (hv : v ≠ 0) :
    (gaussianPDFReal m v y : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ q : ℝ, Complex.exp (Complex.I * q * (y - m)) * Complex.exp (-(v / 2 : ℂ) * q ^ 2) := by
  have hv' : (0:ℝ) < v := by
    have : 0 < v := pos_iff_ne_zero.mpr hv
    exact_mod_cast this
  have hb : 0 < ((v:ℂ) / 2).re := by
    have : ((v:ℂ) / 2) = (((v:ℝ)/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb ((y:ℂ) - m)
  have h' : (∫ q : ℝ, Complex.exp (Complex.I * q * (y - m)) * Complex.exp (-(v / 2 : ℂ) * q ^ 2))
      = ∫ x : ℝ, Complex.exp (Complex.I * ((y:ℂ) - m) * x) * Complex.exp (-(v / 2 : ℂ) * x ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun q => ?_))
    simp only
    congr 2
    ring
  rw [h', h]
  have h1 : ((Real.pi : ℂ) / ((v:ℂ)/2)) ^ (1/2 : ℂ) = ((Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) := by
    have e : (Real.pi : ℂ) / ((v:ℂ)/2) = ((2 * Real.pi / v : ℝ) : ℂ) := by
      push_cast; field_simp
    have e2 : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
    rw [e, e2, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  have h2 : -((y:ℂ) - m) ^ 2 / (4 * ((v:ℂ)/2)) = ((-(y - m) ^ 2 / (2 * v) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, ← Complex.ofReal_exp]
  unfold gaussianPDFReal
  have h3 : (Real.sqrt (2 * Real.pi * v))⁻¹ = (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / v) := by
    have hpi := Real.pi_pos
    have a : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
      Real.sqrt_mul (by positivity) _
    have b : Real.sqrt (2 * Real.pi / v) = Real.sqrt (2 * Real.pi) / Real.sqrt v :=
      Real.sqrt_div (by positivity) _
    have c : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have d : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv'
    have f : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [a, b]
    generalize Real.sqrt (2 * Real.pi) = s at c f
    rw [← c]
    field_simp
  rw [h3]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_142815.main :=
  ⟨fun g hg v hv n x₀ F hF => OMA.paths g hg v hv n x₀ F hF, fun m y v hv => OMA.response m y v hv⟩
