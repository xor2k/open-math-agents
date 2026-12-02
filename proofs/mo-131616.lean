import OMAStatements.S_mo_131616

open OMA.S_mo_131616

private lemma diagonal_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    b * |x| ≤ a * Real.exp (x + x) / 2 - b * x + 2 * b ^ 2 / a := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have hexp : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hsq : x ^ 2 ≤ Real.exp (x + x) := by
      rw [Real.exp_add, ← pow_two]
      exact pow_le_pow_left₀ hx hexp 2
    have hquad := mul_le_mul_of_nonneg_left hsq ha.le
    apply (le_of_mul_le_mul_right _ ha)
    have hc : (2 * b ^ 2 / a) * a = 2 * b ^ 2 := div_mul_cancel₀ _ ha.ne'
    rw [add_mul, hc]
    nlinarith only [sq_nonneg (a * x - 2 * b),
      mul_le_mul_of_nonneg_right hquad ha.le]
  · rw [abs_of_neg (lt_of_not_ge hx)]
    have hc : 0 ≤ 2 * b ^ 2 / a := by positivity
    have he : 0 ≤ a * Real.exp (x + x) / 2 := by positivity
    nlinarith only [hc, he]

private lemma energy_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i)
    (y : Fin n → ℝ) :
    ∑ i, b i * |y i| ≤ energy A b y + ∑ i, 2 * b i ^ 2 / A i i := by
  have hdiag : ∑ i, A i i * Real.exp (y i + y i) ≤
      ∑ i, ∑ j, A i j * Real.exp (y i + y j) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hA i j).le (Real.exp_pos (y i + y j)).le) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, (A i i * Real.exp (y i + y i) / 2 - b i * y i + 2 * b i ^ 2 / A i i) :=
      Finset.sum_le_sum fun i _ ↦ diagonal_bound (hA i i) (hb i) (y i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, energy]
      linarith only [hdiag]

/- The compact-box argument is adapted from `potential_minimum` in Erdos101.erdos_101.R20.H1.lean. -/
private lemma energy_minimum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) :
    ∃ y : Fin n → ℝ, ∀ z, energy A b y ≤ energy A b z := by
  let f := energy A b
  have hf : Continuous f := by
    unfold f energy
    fun_prop
  let S : Set (Fin n → ℝ) := {z | f z ≤ f 0}
  let C := f 0 + ∑ i, 2 * b i ^ 2 / A i i
  let R (i : Fin n) := C / b i
  have hbox : S ⊆ Set.Icc (fun i ↦ -R i) R := by
    intro z hz
    have hbound (i : Fin n) : |z i| ≤ R i := by
      apply (le_div_iff₀ (hb i)).mpr
      rw [mul_comm]
      calc
        _ ≤ ∑ j, b j * |z j| :=
          Finset.single_le_sum
            (fun j _ ↦ mul_nonneg (hb j).le (abs_nonneg _)) (Finset.mem_univ i)
        _ ≤ _ := (energy_bound hA hb z).trans (add_le_add (show f z ≤ f 0 from hz) le_rfl)
    exact ⟨fun i ↦ (abs_le.mp (hbound i)).1, fun i ↦ (abs_le.mp (hbound i)).2⟩
  have hS : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (isClosed_le hf continuous_const) hbox
  have h0 : (0 : Fin n → ℝ) ∈ S := by change f 0 ≤ f 0; rfl
  obtain ⟨y, _, hy⟩ := hS.exists_isMinOn ⟨0, h0⟩ hf.continuousOn
  refine ⟨y, fun z ↦ ?_⟩
  by_cases hz : z ∈ S
  · exact hy hz
  · exact (hy h0).trans (le_of_not_ge hz)

/- The affine derivative is adapted from `affine_deriv` in arxiv-2606.14687.lean. -/
private lemma affine_deriv (u v : ℝ) : HasDerivAt (fun t : ℝ ↦ u + t * v) v 0 := by
  simpa only [Pi.add_def, zero_add, one_mul, id_eq] using
    (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).mul_const v)

private lemma stationary {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b y : Fin n → ℝ} (hsym : ∀ j k, A j k = A k j)
    (hy : ∀ z, energy A b y ≤ energy A b z) (i : Fin n) :
    (∑ j, A i j * Real.exp (y i) * Real.exp (y j)) = b i := by
  let d (j : Fin n) : ℝ := if j = i then 1 else 0
  let p (t : ℝ) (j : Fin n) := y j + t * d j
  let w (j k : Fin n) := A j k * Real.exp (y j + y k)
  have hp (j : Fin n) : HasDerivAt (fun t ↦ p t j) (d j) 0 :=
    affine_deriv (y j) (d j)
  have hw (j k : Fin n) : w j k = w k j := by
    dsimp [w]
    rw [hsym j k, add_comm (y j) (y k)]
  have hterm (j k : Fin n) :
      HasDerivAt (fun t ↦ A j k * Real.exp (p t j + p t k))
        (w j k * (d j + d k)) 0 := by
    simpa only [p, w, Pi.add_apply, zero_mul, add_zero, mul_assoc] using
      (((hp j).add (hp k)).exp.const_mul (A j k))
  have hquad := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm j k
  have hlin := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hp j).const_mul (b j)
  have hmin : IsLocalMin (fun t ↦ energy A b (p t)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa only [p, zero_mul, add_zero] using hy (p t)
  have hzero := hmin.hasDerivAt_eq_zero ((hquad.div_const 2).sub hlin)
  have hrow : (∑ j, ∑ k, w j k * d j) = ∑ k, w i k := by
    simp [d, mul_ite]
  have hcol : (∑ j, ∑ k, w j k * d k) = ∑ j, w i j := by
    calc
      _ = ∑ j, w j i := by
        rw [Finset.sum_comm]
        simp [d, mul_ite]
      _ = _ := Finset.sum_congr rfl fun j _ ↦ hw j i
  have hbi : (∑ j, b j * d j) = b i := by simp [d, mul_ite]
  rw [show (∑ j, ∑ k, w j k * (d j + d k)) =
      (∑ j, ∑ k, w j k * d j) + ∑ j, ∑ k, w j k * d k by
    simp only [mul_add, Finset.sum_add_distrib], hrow, hcol, hbi] at hzero
  have hresult : (∑ j, w i j) = b i := by linarith only [hzero]
  simpa only [w, Real.exp_add, mul_assoc] using hresult

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hsym hb
  obtain ⟨y, hy⟩ := energy_minimum hA hb
  exact ⟨y, hy, stationary hsym hy⟩
