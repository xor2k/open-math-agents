import OMAStatements.S_mo_134011

open OMA.S_mo_134011
open Set Real Polynomial Filter Topology

lemma oma_dx_coeff (P : Bivar) (k : ℕ) :
    (dx P).coeff k = (P.coeff k).derivative := by
  simp [dx, Polynomial.coeff]

lemma oma_degree_dx (P : Bivar) : (dx P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [oma_dx_coeff, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

lemma oma_top_derivative (P : Bivar) (d : ℕ) (hd : P.natDegree = d + 1) :
    P.derivative.natDegree = d ∧
      P.derivative.leadingCoeff = P.leadingCoeff * (d + 1 : ℕ) := by
  have hp : P ≠ 0 := by
    intro he
    simp [he] at hd
  have hc : P.derivative.coeff d = P.leadingCoeff * (d + 1 : ℕ) := by
    rw [coeff_derivative, ← hd, coeff_natDegree, hd, Nat.cast_add, Nat.cast_one]
  have hn : P.derivative.coeff d ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr (by omega))
  have hle : P.derivative.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have he := le_antisymm hle (le_natDegree_of_ne_zero hn)
  exact ⟨he, by rw [← coeff_natDegree, he, hc]⟩

lemma oma_analytic (h L : ℝ × ℝ → ℝ) (hh : ContDiff ℝ 1 h) (hL : ContDiff ℝ 1 L)
    (y : ℝ → ℝ) (hy : Continuous y) (a b : ℝ) (hab : a < b)
    (hdy : ∀ t ∈ Ioo a b, HasDerivAt y (h (t,y t)) t) :
    (∀ t ∈ Ioo a b, fderiv ℝ L (t,y t) (1,h (t,y t)) =
      L (t,y t) * vertical h (t,y t)) ↔
    (∀ t ∈ Icc a b, L (t,y t) = L (a,y a) *
      exp (∫ s in a..t, vertical h (s,y s))) := by
  let z : ℝ → ℝ × ℝ := fun t => (t, y t)
  let F : ℝ → ℝ := L ∘ z
  let g : ℝ → ℝ := vertical h ∘ z
  let A : ℝ → ℝ := fun t => ∫ s in a..t, g s
  change (∀ t ∈ Ioo a b, fderiv ℝ L (z t) (1,h (z t)) = F t * g t) ↔
    (∀ t ∈ Icc a b, F t = F a * exp (A t))
  have hz : Continuous z := continuous_id.prodMk hy
  have hF : Continuous F := hL.continuous.comp hz
  have hg : Continuous g := by
    exact ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).comp hz
  have hA (t : ℝ) : HasDerivAt A (g t) t := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable a t) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hDF (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt F (fderiv ℝ L (z t) (1,h (z t))) t := by
    exact ((hL.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hdy t ht))
  constructor
  · intro hEq t ht
    let B : ℝ → ℝ := fun s => F s * exp (-A s)
    have hB (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt B 0 s := by
      have hd := ((hDF s hs).mul ((hA s).neg.exp))
      rw [hEq s hs] at hd
      have hzero : F s * g s * exp (-A s) + F s * (exp (-A s) * -g s) = 0 := by ring
      change HasDerivAt B (F s * g s * exp (-A s) + F s * (exp (-A s) * -g s)) s at hd
      rw [hzero] at hd
      exact hd
    have hcont : Continuous B := hF.mul (Real.continuous_exp.comp
      (continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt).neg)
    have he : B t = B a := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]
      · obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope B h hcont.continuousOn
          (fun s hs => (hB s ⟨hs.1, hs.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
        rw [(hB c ⟨hc.1, hc.2.trans_le ht.2⟩).deriv] at hcs
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hcs.symm).resolve_right (by linarith))
    change F t * exp (-A t) = F a * exp (-A a) at he
    have haa : A a = 0 := intervalIntegral.integral_same
    rw [haa, neg_zero, exp_zero, mul_one, exp_neg] at he
    exact (div_eq_iff (exp_ne_zero (A t))).mp (by simpa [div_eq_mul_inv] using he)
  · intro hEq t ht
    have hE : HasDerivAt (fun s => F a * exp (A s)) (F a * (exp (A t) * g t)) t :=
      (hA t).exp.const_mul _
    have hev : F =ᶠ[𝓝 t] (fun s => F a * exp (A s)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hEq s ⟨hs.1.le, hs.2.le⟩
    rw [← (hDF t ht).deriv, (hE.congr_of_eventuallyEq hev).deriv, hEq t ⟨ht.1.le, ht.2.le⟩]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_134011.main := by
  refine ⟨oma_analytic, ?_, ?_, ?_⟩
  · intro H P
    constructor
    · intro he k
      have hk := congrArg (fun Q : Bivar => Q.coeff k) he
      simpa only [coeff_add, oma_dx_coeff, coeff_mul, coeff_derivative] using hk
    · intro he
      apply Polynomial.ext
      intro k
      simpa only [coeff_add, oma_dx_coeff, coeff_mul, coeff_derivative] using he k
  · intro H P hH hP he
    obtain ⟨d, hd⟩ : ∃ d : ℕ, H.natDegree = d + 1 := ⟨H.natDegree - 1, by omega⟩
    obtain ⟨hdd, hdl⟩ := oma_top_derivative H d hd
    have hH0 : H ≠ 0 := by
      intro hh
      simp [hh] at hH
    have hHd0 : H.derivative ≠ 0 := by
      intro hh
      simp [hh] at hdd
      omega
    have hr : (P * H.derivative).natDegree = P.natDegree + d := by
      rw [natDegree_mul hP hHd0, hdd]
    have hdx : (dx P).coeff (P.natDegree + d) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := oma_degree_dx P; omega)
    have hk := congrArg (fun Q : Bivar => Q.coeff (P.natDegree + d)) he
    simp only [coeff_add, hdx, zero_add] at hk
    rw [← hr, coeff_natDegree, leadingCoeff_mul, hdl, hr] at hk
    by_cases h0 : P.natDegree = 0
    · have hp0 : P.derivative = 0 := by
        ext n
        simp [coeff_derivative, coeff_eq_zero_of_natDegree_lt (p := P) (n := n+1) (by omega)]
      rw [hp0, mul_zero] at hk
      simp only [coeff_zero] at hk
      exact False.elim ((mul_ne_zero (leadingCoeff_ne_zero.mpr hP)
        (mul_ne_zero (leadingCoeff_ne_zero.mpr hH0) (Nat.cast_ne_zero.mpr (by omega)))) hk.symm)
    · obtain ⟨e, heP⟩ : ∃ e : ℕ, P.natDegree = e + 1 := ⟨P.natDegree - 1, by omega⟩
      obtain ⟨hed, hel⟩ := oma_top_derivative P e heP
      have hpD : P.derivative ≠ 0 := by
        intro hh
        rw [hh, leadingCoeff_zero] at hel
        exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (Nat.cast_ne_zero.mpr (by omega))) hel.symm
      have hdeg : (H * P.derivative).natDegree = P.natDegree + d := by
        rw [natDegree_mul hH0 hpD, hed]
        omega
      rw [← hdeg, coeff_natDegree, leadingCoeff_mul, hel] at hk
      have hcancel : (H.leadingCoeff * P.leadingCoeff) * ((e + 1 : ℕ) : Polynomial ℝ) =
          (H.leadingCoeff * P.leadingCoeff) * ((d + 1 : ℕ) : Polynomial ℝ) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hk
      have hn := mul_left_cancel₀
        (mul_ne_zero (leadingCoeff_ne_zero.mpr hH0) (leadingCoeff_ne_zero.mpr hP)) hcancel
      have hn' := Nat.cast_injective (R := Polynomial ℝ) hn
      omega
  · intro N
    let Q : Bivar := X ^ (N + 1)
    have hd : Q.natDegree = N + 1 := natDegree_X_pow _
    have hdx : dx Q = 0 := by
      apply Polynomial.ext
      intro k
      rw [oma_dx_coeff, coeff_zero]
      by_cases hk : k = N + 1 <;> simp [Q, coeff_X_pow, hk]
    refine ⟨Q, Q, ?_, by omega, ?_⟩
    · intro h
      simp [h] at hd
    · rw [hdx, zero_add]
