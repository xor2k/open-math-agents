import OMAStatements.S_mo_406523
open OMA.S_mo_406523
open MeasureTheory Filter Set
noncomputable def counter406523 (z : ℝ × Space) : ℝ :=
  z.1⁻¹ * z.2 0

lemma counter406523_smooth :
    ContDiffOn ℝ ⊤ counter406523 {z | 0 < z.1} := by
  unfold counter406523
  have h₁ : ContDiffOn ℝ ⊤ (fun z : ℝ × Space => z.1⁻¹) {z | 0 < z.1} :=
    contDiff_fst.contDiffOn.inv (fun z hz => ne_of_gt hz)
  have h₂ : ContDiff ℝ ⊤ (fun z : ℝ × Space => z.2 0) := by
    fun_prop
  exact h₁.mul h₂.contDiffOn

lemma counter406523_dt (t : ℝ) (ht : 0 < t) (x : Space) :
    dt counter406523 t x = -(t⁻¹ ^ 2) * x 0 := by
  have hd := ((hasDerivAt_id t).inv (ne_of_gt ht)).mul_const (x 0)
  simpa [dt, counter406523, div_eq_mul_inv, inv_pow] using hd.deriv

lemma counter406523_lap (t : ℝ) (x : Space) : lap counter406523 t x = 0 := by
  unfold lap
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · subst i
    have h : (fun s : ℝ => deriv (fun r : ℝ => counter406523 (t, Function.update x 0 r)) s) =
        fun _ => t⁻¹ := by
      funext s
      simpa [counter406523] using ((hasDerivAt_id s).const_mul t⁻¹).deriv
    rw [h, deriv_const]
  · simp [counter406523, Function.update_of_ne (Ne.symm hi)]

lemma counter406523_wave (t : ℝ) (ht : 0 < t) (x : Space) :
    deriv (fun s => dt counter406523 s x) t + (2 / t) * dt counter406523 t x -
      t ^ (-4 / 3 : ℝ) * lap counter406523 t x = 0 := by
  have he : (fun s => dt counter406523 s x) =ᶠ[nhds t]
      (fun s : ℝ => -(s⁻¹ ^ 2) * x 0) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact counter406523_dt s hs x
  have hd₁ : HasDerivAt (fun s : ℝ => s⁻¹) (-1 / t ^ 2) t :=
    (hasDerivAt_id t).inv (ne_of_gt ht)
  have hd : HasDerivAt (fun s : ℝ => -(s⁻¹ ^ 2) * x 0) _ t :=
    ((hd₁.pow 2).neg).mul_const (x 0)
  rw [he.deriv_eq, hd.deriv, counter406523_dt t ht x, counter406523_lap]
  norm_num
  field_simp [ne_of_gt ht] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406523.main) := by
  intro h
  obtain ⟨C, hC, T, hT, hbound⟩ :=
    h counter406523 counter406523_smooth counter406523_wave
  let K : ℝ := C * T ^ (-4 / 3 : ℝ)
  have hK : 0 ≤ K := mul_nonneg hC (Real.rpow_nonneg hT.le _)
  have hb : eLpNormEssSup (dt counter406523 T) volume ≤ ENNReal.ofReal K :=
    hbound T le_rfl
  have ha : ∀ᵐ x : Space ∂volume,
      ‖dt counter406523 T x‖ₑ ≤ ENNReal.ofReal K := by
    rw [eLpNormEssSup_eq_essSup_enorm] at hb
    filter_upwards [ae_le_essSup (μ := (volume : Measure Space))
      (f := fun x => ‖dt counter406523 T x‖ₑ)] with x hx
    exact hx.trans hb
  have hc : Continuous (fun x : Space => dt counter406523 T x) := by
    simp only [counter406523_dt T hT]
    exact (continuous_apply (0 : Fin 3)).const_mul _
  have ho : IsOpen {x : Space | ENNReal.ofReal K < ‖dt counter406523 T x‖ₑ} :=
    isOpen_lt continuous_const hc.enorm
  let x : Space := fun _ => -(K + 1) * T ^ 2
  have hx : dt counter406523 T x = K + 1 := by
    rw [counter406523_dt T hT]
    dsimp [x]
    field_simp [ne_of_gt hT] <;> ring
  have hp : x ∈ {y : Space | ENNReal.ofReal K < ‖dt counter406523 T y‖ₑ} := by
    change ENNReal.ofReal K < ‖dt counter406523 T x‖ₑ
    rw [hx, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by linarith : 0 ≤ K + 1)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < K + 1)).2 (by linarith)
  have hz : volume {x : Space | ENNReal.ofReal K < ‖dt counter406523 T x‖ₑ} = 0 := by
    simpa only [not_le] using (ae_iff.mp ha)
  exact (ne_of_gt (ho.measure_pos volume ⟨x, hp⟩)) hz
