import OMAStatements.S_arxiv_2407_11739

open OMA.S_arxiv_2407_11739

namespace OMA.GradientLowerBound

noncomputable def axis (d : ℕ) : Vec d :=
  EuclideanSpace.basisFun (Fin (d + 1)) ℝ 0

lemma axis_norm (d : ℕ) : ‖axis d‖ = 1 :=
  (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).norm_eq_one 0

noncomputable def coord (d : ℕ) : Vec d →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (Vec d)) (axis d)

lemma coord_axis (d : ℕ) : coord d (axis d) = 1 := by
  simp only [coord, InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq, axis_norm, one_pow]

noncomputable def liftObjective (d : ℕ) (f : ℝ → ℝ) : Vec d → ℝ :=
  fun x => f (coord d x)

lemma lift_gradient (d : ℕ) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (x : Vec d) :
    HasGradientAt (liftObjective d f) (g (coord d x) • axis d) x := by
  have he :
      (InnerProductSpace.toDual ℝ (Vec d)) (g (coord d x) • axis d) =
        g (coord d x) • coord d := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.smul_apply, coord,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [hasGradientAt_iff_hasFDerivAt, he]
  exact (hf (coord d x)).comp_hasFDerivAt x (coord d).hasFDerivAt

lemma lift_iterate_succ (d : ℕ) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (h : ℝ) (k : ℕ) :
    coord d (iterate (liftObjective d f) h (axis d) (k + 1)) =
      coord d (iterate (liftObjective d f) h (axis d) k) -
        h * g (coord d (iterate (liftObjective d f) h (axis d) k)) := by
  let z := iterate (liftObjective d f) h (axis d) k
  have hz : iterate (liftObjective d f) h (axis d) (k + 1) =
      z - h • gradient (liftObjective d f) z := by
    dsimp only [z, iterate]
    exact Function.iterate_succ_apply' _ _ _
  rw [hz, (lift_gradient d hf z).gradient, smul_smul]
  simp only [map_sub, map_smul, coord_axis, smul_eq_mul, mul_one, z]

lemma lift_iterate (d : ℕ) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (h : ℝ)
    (u : ℕ → ℝ) (hu0 : u 0 = 1) (n : ℕ)
    (hu : ∀ k < n, u (k + 1) = u k - h * g (u k)) :
    coord d (iterate (liftObjective d f) h (axis d) n) = u n := by
  induction n with
  | zero =>
      change coord d (axis d) = u 0
      exact (coord_axis d).trans hu0.symm
  | succ k ih =>
      have hk := ih (fun i hi => hu i (lt_trans hi (Nat.lt_succ_self k)))
      rw [lift_iterate_succ d hf h k, hk]
      exact (hu k (Nat.lt_succ_self k)).symm

set_option maxHeartbeats 1000000 in
lemma certify (d n : ℕ) (h rate : ℝ) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hm : Monotone g)
    (hg : ∀ a b, |g a - g b| ≤ |a - b|) (hmin : ∀ t, f 0 ≤ f t)
    (u : ℕ → ℝ) (hu0 : u 0 = 1)
    (hu : ∀ k < n, u (k + 1) = u k - h * g (u k))
    (hgap : rate ≤ f (u n) - f 0) :
    ∃ (F : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ F ∧ ConvexOn ℝ Set.univ F ∧
        LipschitzWith 1 (gradient F) ∧ (∀ y, F minimizer ≤ F y) ∧
        ‖x - minimizer‖ ≤ 1 ∧ rate ≤ F (iterate F h x n) - F minimizer := by
  refine ⟨liftObjective d f, axis d, 0,
    fun x => (lift_gradient d hf x).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
    have hc : ConvexOn ℝ Set.univ f := by
      refine MonotoneOn.convexOn_of_deriv convex_univ hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro a _ b _ hab
      rw [(hf a).deriv, (hf b).deriv]
      exact hm hab
    have hc' := hc.comp_linearMap (coord d).toLinearMap
    rw [Set.preimage_univ] at hc'
    exact hc'
  · apply LipschitzWith.mk_one
    intro x y
    simp only [dist_eq_norm, (lift_gradient d hf x).gradient,
      (lift_gradient d hf y).gradient, ← sub_smul, norm_smul, axis_norm,
      mul_one, Real.norm_eq_abs]
    calc
      _ ≤ |coord d x - coord d y| := hg _ _
      _ = |coord d (x - y)| := by rw [map_sub]
      _ ≤ ‖x - y‖ := by
        simpa only [coord, InnerProductSpace.toDual_apply_apply, axis_norm, one_mul]
          using abs_real_inner_le_norm (axis d) (x - y)
  · intro y
    simpa only [liftObjective, map_zero] using hmin (coord d y)
  · simpa only [sub_zero, axis_norm] using (le_rfl : (1 : ℝ) ≤ 1)
  · simpa only [liftObjective, map_zero, lift_iterate d hf h u hu0 n hu] using hgap

noncomputable def quad (t : ℝ) : ℝ := t ^ 2 / 2

lemma quad_deriv (t : ℝ) : HasDerivAt quad t t := by
  have he : (((2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ)) / 2 = t := by
    change (2 * t ^ (1 : ℕ)) / 2 = t
    rw [pow_one]
    ring
  have hd : HasDerivAt quad ((((2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ)) / 2) t :=
    (hasDerivAt_pow 2 t).div_const (2 : ℝ)
  rw [he] at hd
  exact hd

lemma quad_zero : quad 0 = 0 := by
  norm_num [quad]

lemma quad_min (t : ℝ) : quad 0 ≤ quad t := by
  rw [quad_zero]
  exact div_nonneg (sq_nonneg t) (by norm_num)

noncomputable def huber (τ t : ℝ) : ℝ :=
  if t ≤ τ then quad t else τ * t - τ ^ 2 / 2

lemma huber_left {τ t : ℝ} (ht : t ≤ τ) : huber τ t = quad t := by
  simp only [huber, if_pos ht]

lemma huber_right {τ t : ℝ} (ht : τ ≤ t) :
    huber τ t = τ * t - τ ^ 2 / 2 := by
  by_cases h : t ≤ τ
  · have he : t = τ := le_antisymm h ht
    subst t
    rw [huber_left le_rfl]
    unfold quad
    ring
  · simp only [huber, if_neg h]

lemma huber_zero {τ : ℝ} (hτ : 0 ≤ τ) : huber τ 0 = 0 :=
  (huber_left hτ).trans quad_zero

lemma huber_min {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) : huber τ 0 ≤ huber τ t := by
  rw [huber_zero hτ]
  by_cases ht : t ≤ τ
  · rw [huber_left ht]
    exact div_nonneg (sq_nonneg t) (by norm_num)
  · have ht' : τ ≤ t := (lt_of_not_ge ht).le
    rw [huber_right ht']
    have hm := mul_le_mul_of_nonneg_left ht' hτ
    nlinarith only [hm, sq_nonneg τ]

lemma huber_deriv (τ t : ℝ) : HasDerivAt (huber τ) (min t τ) t := by
  have hl (x : ℝ) (hx : x ≤ τ) : HasDerivWithinAt (huber τ) x (Set.Iic τ) x := by
    refine ((quad_deriv x).hasDerivWithinAt (s := Set.Iic τ)).congr_of_mem ?_ hx
    intro y hy
    exact huber_left hy
  have hr (x : ℝ) (hx : τ ≤ x) : HasDerivWithinAt (huber τ) τ (Set.Ici τ) x := by
    have hd : HasDerivAt (fun y : ℝ => τ * y - τ ^ 2 / 2) τ x :=
      (hasDerivAt_const_mul (x := x) τ).sub_const (τ ^ 2 / 2)
    refine (hd.hasDerivWithinAt (s := Set.Ici τ)).congr_of_mem ?_ hx
    intro y hy
    exact huber_right hy
  rcases lt_trichotomy t τ with h | he | h
  · rw [min_eq_left h.le]
    exact (hl t h.le).hasDerivAt (Iic_mem_nhds h)
  · subst t
    simpa only [min_self, Set.Iic_union_Ici, hasDerivWithinAt_univ] using
      (hl τ le_rfl).union (hr τ le_rfl)
  · rw [min_eq_right h.le]
    exact (hr t h.le).hasDerivAt (Ici_mem_nhds h)

lemma min_lipschitz (τ a b : ℝ) : |min a τ - min b τ| ≤ |a - b| := by
  by_cases ha : a ≤ τ <;> by_cases hb : b ≤ τ
  · simp only [min_eq_left ha, min_eq_left hb, le_refl]
  · have hb' : τ ≤ b := (lt_of_not_ge hb).le
    rw [min_eq_left ha, min_eq_right hb', abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb'))]
    linarith only [hb']
  · have ha' : τ ≤ a := (lt_of_not_ge ha).le
    rw [min_eq_right ha', min_eq_left hb, abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha'))]
    linarith only [ha']
  · have ha' : τ ≤ a := (lt_of_not_ge ha).le
    have hb' : τ ≤ b := (lt_of_not_ge hb).le
    simpa only [min_eq_right ha', min_eq_right hb', sub_self, abs_zero] using
      abs_nonneg (a - b)

end OMA.GradientLowerBound

open OMA.GradientLowerBound

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h hα hcross
  by_cases hh : h ≤ α
  · have hα0 : 0 ≤ α := le_trans (by norm_num) hα
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hna : 0 ≤ (n : ℝ) * α := mul_nonneg hn0 hα0
    have hden : 0 < 2 * (n : ℝ) * α + 1 := by nlinarith only [hna]
    let τ : ℝ := 1 / (2 * (n : ℝ) * α + 1)
    have hτ : 0 ≤ τ := (div_pos (by norm_num : (0 : ℝ) < 1) hden).le
    have hτeq : (2 * (n : ℝ) * α + 1) * τ = 1 :=
      mul_one_div_cancel (ne_of_gt hden)
    have hsteps (k : ℕ) (hk : k ≤ n) : (k : ℝ) * h ≤ (n : ℝ) * α := by
      have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k)).trans
        (mul_le_mul_of_nonneg_right hk' hα0)
    have hregion (k : ℕ) (hk : k ≤ n) : τ ≤ 1 - (k : ℝ) * h * τ := by
      have hb : (k : ℝ) * h + 1 ≤ 2 * (n : ℝ) * α + 1 := by
        nlinarith only [hsteps k hk, hna]
      have hp := mul_le_mul_of_nonneg_right hb hτ
      rw [hτeq] at hp
      nlinarith only [hp]
    have hm : Monotone (fun t : ℝ => min t τ) := by
      intro a b hab
      exact min_le_min hab le_rfl
    refine certify d n h _ (huber_deriv τ) hm (min_lipschitz τ) (huber_min hτ)
      (fun k => 1 - (k : ℝ) * h * τ) (by norm_num) ?_ ?_
    · intro k hk
      rw [min_eq_right (hregion k (Nat.le_of_lt hk)), Nat.cast_add, Nat.cast_one]
      ring
    · have hrate : 1 / (2 * (2 * (n : ℝ) * α + 1)) = τ / 2 := by
        dsimp only [τ]
        rw [div_div, mul_comm (2 * (n : ℝ) * α + 1) 2]
      change 1 / (2 * (2 * (n : ℝ) * α + 1)) ≤
        huber τ (1 - (n : ℝ) * h * τ) - huber τ 0
      rw [hrate, huber_right (hregion n le_rfl), huber_zero hτ, sub_zero]
      have hb : 2 * (n : ℝ) * h + 1 ≤ 2 * (n : ℝ) * α + 1 := by
        nlinarith only [hsteps n le_rfl]
      have hp := mul_le_mul_of_nonneg_right hb hτ
      rw [hτeq] at hp
      have hpp := mul_le_mul_of_nonneg_right hp hτ
      nlinarith only [hpp]
  · have hha : α ≤ h := (lt_of_not_ge hh).le
    have hm : Monotone (fun t : ℝ => t) := by
      intro a b hab
      exact hab
    refine certify d n h _ (g := fun t => t) quad_deriv hm
      (fun _ _ => le_rfl) quad_min (fun k => (1 - h) ^ k) (pow_zero _) ?_ ?_
    · intro k hk
      rw [pow_succ]
      ring
    · have hs : 0 ≤ h + α - 2 := by linarith only [hα, hha]
      have hsq : (1 - α) ^ 2 ≤ (1 - h) ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hha) hs]
      have hp := pow_le_pow_left₀ (sq_nonneg (1 - α)) hsq n
      have he : ((1 - h) ^ 2) ^ n = ((1 - h) ^ n) ^ 2 := by
        calc
          ((1 - h) ^ 2) ^ n = (1 - h) ^ (2 * n) := (pow_mul _ _ _).symm
          _ = (1 - h) ^ (n * 2) := by rw [Nat.mul_comm 2 n]
          _ = ((1 - h) ^ n) ^ 2 := pow_mul _ _ _
      calc
        1 / (2 * (2 * (n : ℝ) * α + 1)) = (1 - α) ^ (2 * n) / 2 := hcross.symm
        _ = ((1 - α) ^ 2) ^ n / 2 := by rw [pow_mul]
        _ ≤ ((1 - h) ^ 2) ^ n / 2 := div_le_div_of_nonneg_right hp (by norm_num)
        _ = quad ((1 - h) ^ n) - quad 0 := by rw [he, quad_zero, sub_zero, quad]
