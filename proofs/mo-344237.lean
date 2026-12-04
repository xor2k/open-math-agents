import OMAStatements.S_mo_344237
open OMA.S_mo_344237
open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344237.main) := by
  intro h
  let A : M 1 := fun _ _ => Complex.I
  let v : Module.Basis (Fin 1) ℂ (V 1) := Pi.basisFun ℂ (Fin 1)
  have hA : A.conjTranspose = -A := by
    ext i j
    change star Complex.I = -Complex.I
    exact Complex.conj_I
  have hS : ∀ t ∈ Ioo (-(1 : ℝ)) 1, ((fun _ : ℝ => (0 : M 1)) t).conjTranspose =
      -((fun _ : ℝ => (0 : M 1)) t) := by
    simp
  have ha : AnalyticOnNhd ℝ (fun _ : ℝ => (0 : M 1)) (Ioo (-(1 : ℝ)) 1) :=
    fun _ _ => analyticAt_const
  have he : ∀ j, A.mulVec (v j) = Complex.I • v j := by
    intro j
    ext i
    simp [A, Matrix.mulVec, dotProduct, Subsingleton.elim i (0 : Fin 1)]
  obtain ⟨x, _, hd, hl⟩ :=
    h 1 1 zero_lt_one A (fun _ => 0) hA hS ha (fun _ => Complex.I) v
      (fun _ _ _ => Subsingleton.elim _ _) he
  let f : ℝ → ℂ := fun t => x 0 t 0
  have hf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f (-(f t) / (t : ℂ)) t := by
    have hh := (hasDerivAt_pi.mp (hd 0 t ht)) 0
    simp [A, Matrix.mulVec, dotProduct] at hh
    have hval : (Complex.I / (t : ℂ)) * (Complex.I * f t) = -(f t) / (t : ℂ) := by
      rw [div_mul_eq_mul_div, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [← hval]
    exact hh
  let g : ℝ → ℂ := fun t => (t : ℂ) * f t
  have hg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt g 0 t := by
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      exact Complex.ofRealCLM.hasDerivAt (x := t)
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
    have hval : (1 : ℂ) * f t + (t : ℂ) * (-(f t) / (t : ℂ)) = 0 := by
      field_simp
      <;> ring
    rw [← hval]
    exact hc.mul (hf t ht)
  have hconst (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : g t = g (1 / 2) := by
    have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hg t ht).differentiableAt)
      (C := 0) (fun t ht => by rw [(hg t ht).deriv, norm_zero])
      (convex_Ioo (0 : ℝ) 1) hm ht
    simpa [sub_eq_zero] using hh
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    exact hpos.and hlt
  have hnorm : Tendsto (fun t => ‖f t‖) (𝓝[>] 0) (𝓝 1) := by
    have hv : v 0 0 = 1 := by simp [v, Pi.basisFun_apply]
    have hh := ((continuous_apply (0 : Fin 1)).tendsto (v 0)).comp (hl 0)
    have hh' : Tendsto (fun t : ℝ => ‖(t : ℂ) ^ (-Complex.I) * f t‖)
        (𝓝[>] 0) (𝓝 1) := by simpa [Function.comp_def, hv, f] using hh.norm
    apply hh'.congr'
    filter_upwards [hevent] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp
  have htend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hzero : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hgn : Tendsto (fun t => ‖g t‖) (𝓝[>] 0) (𝓝 0) := by
      simpa [g, norm_mul] using hzero.norm.mul hnorm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hgn
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot _
  have hgc : Tendsto g (𝓝[>] 0) (𝓝 (g (1 / 2))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with t ht
    exact (hconst t ht).symm
  have hz : g (1 / 2) = 0 := tendsto_nhds_unique hgc htend
  have hfn : Tendsto (fun t => ‖f t‖) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
    have hp : (t : ℂ) * f t = 0 := (hconst t ht).trans hz
    simp [(mul_eq_zero.mp hp).resolve_left ht']
  exact one_ne_zero (tendsto_nhds_unique hnorm hfn)
