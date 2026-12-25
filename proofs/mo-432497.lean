import OMAStatements.S_mo_432497

open OMA.S_mo_432497

namespace OMA.P432497

theorem norm_sub_one_le (w : ℂ) (h : 0 ≤ w.re) : ‖w - 1‖ ≤ ‖w + 1‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.one_im]
  nlinarith

theorem norm_sub_one_eq (w : ℂ) (h : w.re = 0) : ‖w - 1‖ = ‖w + 1‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.one_im, h]
  ring

theorem add_one_ne (w : ℂ) (h : 0 ≤ w.re) : w + 1 ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
  linarith

theorem part1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E) (f : E → ℂ) (c : E)
    (ho : IsOpen U) (hc : IsPreconnected U) (hd : DifferentiableOn ℂ f U) (hre : ∀ z ∈ U, 0 ≤ (f z).re)
    (hcU : c ∈ U) (h0 : (f c).re = 0) : ∀ z ∈ U, f z = f c := by
  set g : E → ℂ := fun z => (f z - 1) / (f z + 1) with hg
  have hgd : DifferentiableOn ℂ g U := by
    have h1 := (hd.sub_const (1 : ℂ)).mul ((hd.add_const (1 : ℂ)).inv (fun z hz => add_one_ne _ (hre z hz)))
    refine h1.congr ?_
    intro z hz
    simp only [hg, div_eq_mul_inv, Pi.inv_apply, Pi.mul_apply]
  have hgc : ‖g c‖ = 1 := by
    simp only [hg, norm_div]
    rw [norm_sub_one_eq _ h0, div_self]
    exact norm_ne_zero_iff.2 (add_one_ne _ (hre c hcU))
  have hmax : IsMaxOn (norm ∘ g) U c := by
    intro z hz
    have hgc' : ‖f c - 1‖ / ‖f c + 1‖ = 1 := by simpa only [hg, norm_div] using hgc
    simp only [Set.mem_setOf_eq, Function.comp_apply, hg, norm_div]
    rw [hgc', div_le_one (norm_pos_iff.2 (add_one_ne _ (hre z hz)))]
    exact norm_sub_one_le _ (hre z hz)
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc ho hgd hcU hmax
  intro z hz
  have h := heq hz
  simp only [hg, Function.const_apply] at h
  rw [div_eq_div_iff (add_one_ne _ (hre z hz)) (add_one_ne _ (hre c hcU))] at h
  linear_combination h / 2

theorem part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (U : Set E) (φ : E → (Fin n → ℂ))
    (c : E) (ho : IsOpen U) (hc : IsPreconnected U) (hd : DifferentiableOn ℂ φ U)
    (hre : ∀ z ∈ U, ∀ i, 0 ≤ (φ z i).re) (hcU : c ∈ U) (i : Fin n) (h0 : (φ c i).re = 0) :
    (∀ z ∈ U, φ z i = φ c i) ∧ φ c ∉ interior (φ '' U) := by
  have hconst : ∀ z ∈ U, φ z i = φ c i :=
    part1 E U (fun z => φ z i) c ho hc (differentiableOn_pi.1 hd i) (fun z hz => hre z hz i) hcU h0
  refine ⟨hconst, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  set w : Fin n → ℂ := fun j => if j = i then φ c j + ((ε / 2 : ℝ) : ℂ) else φ c j with hw
  have hwb : w ∈ Metric.ball (φ c) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    by_cases hj : j = i
    · simp only [hw, hj, if_true, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [hw, hj, if_false, dist_self]
      exact hε
  obtain ⟨z, hz, hzw⟩ := hball hwb
  have h1 := hconst z hz
  have h2 : φ z i = φ c i + ((ε / 2 : ℝ) : ℂ) := by rw [hzw]; simp [hw]
  rw [h1] at h2
  have h3 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination -h2
  have h4 : ε / 2 = 0 := by exact_mod_cast h3
  linarith

end OMA.P432497

theorem OMA.solution : type_of% @OMA.S_mo_432497.main :=
  ⟨OMA.P432497.part1, OMA.P432497.part2⟩
