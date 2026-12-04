import OMAStatements.S_mo_316932
open OMA.S_mo_316932

lemma mo316932_path (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => g (z + (r : ℂ) * v))
      (deriv g (z + (t : ℂ) * v) * v) t := by
  have hp : HasDerivAt (fun r : ℝ => z + (r : ℂ) * v) v t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z
  have hd := (hg (z + (t : ℂ) * v)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have he := hd.comp_hasDerivAt t hp
  change HasDerivAt (fun r : ℝ => g (z + (r : ℂ) * v))
    (v * deriv g (z + (t : ℂ) * v)) t at he
  rw [mul_comm] at he
  exact he

lemma mo316932_im (f : ℝ → ℂ) (d : ℂ) (x : ℝ) (h : HasDerivAt f d x) :
    HasDerivAt (fun r => (f r).im) d.im x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

lemma mo316932_const (f : ℝ → ℂ) (hf : Differentiable ℝ f)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv f t = 0) : f 0 = f 1 := by
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf t) (C := 0)
    (fun t ht => by rw [hd t ht, norm_zero]) (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
  have he : ‖f 1 - f 0‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp he)).symm

lemma mo316932_real (z : ℂ) : z ∈ realAxis ↔ z.im = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro h
    refine ⟨z.re, ?_⟩
    apply Complex.ext <;> simp [h]

lemma mo316932_deriv (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hreal : ∀ z ∈ strip, g z ∈ realAxis) (z : ℂ) (hz : z ∈ strip) :
    deriv g z = 0 := by
  have hv (v : ℂ) : (deriv g z * v).im = 0 := by
    have hp : HasDerivAt (fun r : ℝ => g (z + (r : ℂ) * v)) (deriv g z * v) 0 := by
      simpa using mo316932_path g hg z v 0
    have hc : Continuous (fun r : ℝ => z + (r : ℂ) * v) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hopen : IsOpen strip := isOpen_lt Complex.continuous_im.abs continuous_const
    have hpre := hopen.preimage hc
    have hz0 : (0 : ℝ) ∈ (fun r : ℝ => z + (r : ℂ) * v) ⁻¹' strip := by
      simpa using hz
    have he : (fun r : ℝ => (g (z + (r : ℂ) * v)).im) =ᶠ[nhds 0] (fun _ => 0) := by
      filter_upwards [hpre.mem_nhds hz0] with r hr
      exact (mo316932_real _).mp (hreal _ hr)
    exact (mo316932_im _ _ _ hp).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
  apply Complex.ext
  · simpa [Complex.mul_im] using hv Complex.I
  · simpa using hv 1

lemma mo316932_on_strip (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hreal : ∀ z ∈ strip, g z ∈ realAxis) (z : ℂ) (hz : z ∈ strip) :
    g z = g 0 := by
  have hp (t : ℝ) : HasDerivAt (fun r : ℝ => g ((r : ℂ) * z))
      (deriv g ((t : ℂ) * z) * z) t := by
    simpa using mo316932_path g hg 0 z t
  have he := mo316932_const (fun r : ℝ => g ((r : ℂ) * z))
    (fun t => (hp t).differentiableAt) (fun t ht => by
      rw [(hp t).deriv, mo316932_deriv g hg hreal, zero_mul]
      change |((t : ℂ) * z).im| < 1
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        abs_mul, abs_of_nonneg ht.1]
      change |z.im| < 1 at hz
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg z.im)])
  simpa using he.symm

theorem OMA.solution : type_of% @OMA.S_mo_316932.main := by
  constructor
  · intro f hf
    refine ⟨fun _ => 0, differentiable_const 0,
      fun p => (1 - (p.2.val : ℂ)) * f p.1, ?_, ?_, ?_⟩
    · exact (continuous_const.sub (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_snd))).mul (hf.comp continuous_fst)
    · intro x
      simp
    · intro x
      simp
  · refine ⟨fun z => (z.re : ℂ), Complex.continuous_ofReal.comp Complex.continuous_re, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.re, rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨(r : ℂ), by simp [strip], by simp⟩
    · rintro ⟨g, hg, H, hj, hs⟩
      have himage : g '' strip = realAxis := by
        simpa only [hj.2.2] using hs (⟨1, by simp⟩ : Set.Icc (0 : ℝ) 1)
      have hreal (z : ℂ) (hz : z ∈ strip) : g z ∈ realAxis :=
        himage ▸ Set.mem_image_of_mem g hz
      have hzero : (0 : ℂ) ∈ g '' strip := by
        rw [himage]
        exact ⟨0, by simp⟩
      have hone : (1 : ℂ) ∈ g '' strip := by
        rw [himage]
        exact ⟨1, by simp⟩
      obtain ⟨x, hx, hx0⟩ := hzero
      obtain ⟨y, hy, hy1⟩ := hone
      have h : (0 : ℂ) = 1 :=
        hx0.symm.trans ((mo316932_on_strip g hg hreal x hx).trans
          ((mo316932_on_strip g hg hreal y hy).symm.trans hy1))
      exact zero_ne_one h
