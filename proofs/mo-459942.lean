import OMAStatements.S_mo_459942
import Mathlib

namespace OMA.P_mo_459942

/-- the first integral: its derivative is the operator applied to u -/
noncomputable def g (u : ℝ → ℝ) (x : ℝ) : ℝ := x * u x + (1 + x ^ 2) * deriv u x

/-- u in the variable t with x = sinh t, times cosh t -/
noncomputable def psi (u : ℝ → ℝ) (t : ℝ) : ℝ := Real.cosh t * u (Real.sinh t)

lemma key (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u)
    (hL : ∀ x : ℝ, (1 + x ^ 2) * deriv (deriv u) x + 3 * x * deriv u x + u x ≤ 0)
    (C : ℝ) (hC : 0 < C)
    (hb : ∀ x : ℝ, (1 / C) * u x ≤ 1 / (x ^ 2 + 1) ∧ 1 / (x ^ 2 + 1) ≤ C * u x) : False := by
  have hpos : ∀ x, 0 < u x := by
    intro x
    have h1 : 0 < 1 / (x ^ 2 + 1) := by positivity
    have h2 := (hb x).2
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hd1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv u) := by
    have h : ContDiff ℝ 1 (deriv u) := by
      have h2 : ContDiff ℝ (1 + 1) u := by
        have e : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
        rw [e]; exact hu
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    exact h.differentiable (by norm_num)
  have du : ∀ x, HasDerivAt u (deriv u x) x := fun x => (hd1 x).hasDerivAt
  have ddu : ∀ x, HasDerivAt (deriv u) (deriv (deriv u) x) x := fun x => (hd2 x).hasDerivAt
  have hg : ∀ x, HasDerivAt (g u)
      ((1 + x ^ 2) * deriv (deriv u) x + 3 * x * deriv u x + u x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y * u y) (1 * u x + x * deriv u x) x :=
      (hasDerivAt_id x).mul (du x)
    have h2 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      have := ((hasDerivAt_id x).pow 2).const_add 1
      simpa using this
    have h3 := h2.mul (ddu x)
    have h4 := h1.add h3
    have e : (1 * u x + x * deriv u x + (2 * x * deriv u x + (1 + x ^ 2) * deriv (deriv u) x))
        = (1 + x ^ 2) * deriv (deriv u) x + 3 * x * deriv u x + u x := by ring
    rw [e] at h4
    exact h4
  have hganti : Antitone (g u) := by
    apply antitone_of_deriv_nonpos (fun x => (hg x).differentiableAt)
    intro x
    rw [(hg x).deriv]
    exact hL x
  have hpsi : ∀ t, HasDerivAt (psi u) (g u (Real.sinh t)) t := by
    intro t
    have h1 : HasDerivAt (fun s => u (Real.sinh s)) (deriv u (Real.sinh t) * Real.cosh t) t :=
      (du (Real.sinh t)).comp t (Real.hasDerivAt_sinh t)
    have h2 := (Real.hasDerivAt_cosh t).mul h1
    have e : Real.sinh t * u (Real.sinh t) + Real.cosh t * (deriv u (Real.sinh t) * Real.cosh t)
        = g u (Real.sinh t) := by
      have hc := Real.cosh_sq t
      unfold g
      linear_combination (deriv u (Real.sinh t)) * hc
    rw [e] at h2
    exact h2
  have hpsipos : ∀ t, 0 < psi u t := fun t => mul_pos (Real.cosh_pos t) (hpos _)
  have hdiff : Differentiable ℝ (psi u) := fun t => (hpsi t).differentiableAt
  have hderiv : ∀ t, deriv (psi u) t = g u (Real.sinh t) := fun t => (hpsi t).deriv
  have hzero : ∀ t0, g u (Real.sinh t0) = 0 := by
    intro t0
    by_contra hne
    rcases lt_or_gt_of_ne hne with ha | ha
    · -- negative slope: go right
      set a := g u (Real.sinh t0) with hadef
      have hbound : ∀ t, t0 ≤ t → psi u t - psi u t0 ≤ a * (t - t0) := by
        intro t ht
        refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici t0)
          hdiff.continuous.continuousOn hdiff.differentiableOn ?_ t0 Set.self_mem_Ici t ht ht
        intro x hx
        rw [interior_Ici] at hx
        rw [hderiv x]
        exact hganti (Real.sinh_le_sinh.mpr hx.le)
      have hq : 0 ≤ psi u t0 / (-a) := div_nonneg (hpsipos t0).le (by linarith)
      have h1 := hbound (t0 + psi u t0 / (-a)) (by linarith)
      have h2 := hpsipos (t0 + psi u t0 / (-a))
      have e : a * (t0 + psi u t0 / (-a) - t0) = -psi u t0 := by
        field_simp
        ring
      rw [e] at h1
      linarith
    · set a := g u (Real.sinh t0) with hadef
      have hbound : ∀ t, t ≤ t0 → a * (t0 - t) ≤ psi u t0 - psi u t := by
        intro t ht
        refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Iic t0)
          hdiff.continuous.continuousOn hdiff.differentiableOn ?_ t ht t0 Set.self_mem_Iic ht
        intro x hx
        rw [interior_Iic] at hx
        rw [hderiv x]
        exact hganti (Real.sinh_le_sinh.mpr hx.le)
      have hq : 0 ≤ psi u t0 / a := div_nonneg (hpsipos t0).le ha.le
      have h1 := hbound (t0 - psi u t0 / a) (by linarith)
      have h2 := hpsipos (t0 - psi u t0 / a)
      have e : a * (t0 - (t0 - psi u t0 / a)) = psi u t0 := by
        field_simp
        ring
      rw [e] at h1
      linarith
  have hconst : ∀ t, psi u t = psi u 0 := by
    intro t
    apply is_const_of_deriv_eq_zero hdiff
    intro s
    rw [hderiv s, hzero s]
  have h0 : psi u 0 = u 0 := by simp [psi]
  -- upper bound: psi t * cosh t ≤ C
  have hup : ∀ t, psi u t * Real.cosh t ≤ C := by
    intro t
    have h1 := (hb (Real.sinh t)).1
    have hc := Real.cosh_sq t
    have hcp : 0 < Real.cosh t ^ 2 := by positivity
    have e : Real.sinh t ^ 2 + 1 = Real.cosh t ^ 2 := by linarith
    rw [e, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hC hcp] at h1
    unfold psi
    nlinarith
  have hu0 := hpos 0
  set T := 2 * C / u 0 with hT
  have hcosh : T / 2 < Real.cosh T := by
    have h1 := Real.add_one_le_exp T
    have h2 := Real.exp_pos (-T)
    rw [Real.cosh_eq]
    linarith
  have h3 := hup T
  rw [hconst T, h0] at h3
  have h4 : u 0 * (T / 2) = C := by
    rw [hT]; field_simp
  have h5 : u 0 * (T / 2) < u 0 * Real.cosh T := mul_lt_mul_of_pos_left hcosh hu0
  linarith

end OMA.P_mo_459942

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459942.main) := by
  rintro ⟨u, hu, hL, C, hC, hb⟩
  exact OMA.P_mo_459942.key u hu hL C hC hb
