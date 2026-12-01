import OMAStatements.S_mo_290645

/-!
For the centered symmetric matrix, the fourth trace moment controls its operator norm,
and the squared row sums give the second-order correction to the Rayleigh quotient
of the constant unit vector. The first-order term has a Gaussian limit by the
central limit theorem for the independent upper-triangular entries.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal NNReal Real RealInnerProductSpace

namespace OMA.MO290645

open OMA.S_mo_290645

noncomputable section

private def intervalLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

private instance : IsProbabilityMeasure intervalLaw :=
  ⟨by simp [intervalLaw, Real.volume_Icc]⟩

private abbrev Sample (n : ℕ) := UpperPair n → ℝ
private abbrev cube (n : ℕ) : Set (Sample n) :=
  Set.pi Set.univ (fun _ => Set.Icc 0 1)

private def law (n : ℕ) : Measure (Sample n) :=
  Measure.pi (fun _ => intervalLaw)

private instance (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

private theorem law_eq (n : ℕ) : law n = volume.restrict (cube n) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

private theorem ae_cube (n : ℕ) : ∀ᵐ u ∂law n, u ∈ cube n := by
  rw [law_eq]
  exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

private def center (x : ℝ) : ℝ := x - 1 / 2

private theorem continuous_center : Continuous center := by
  unfold center
  fun_prop

private theorem integral_interval {f : ℝ → ℝ} :
    ∫ x, f x ∂intervalLaw = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rfl

private theorem integral_center : ∫ x, center x ∂intervalLaw = 0 := by
  rw [integral_interval]
  unfold center
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
    intervalIntegral.integral_const]
  norm_num

private theorem integral_center_sq : ∫ x, center x ^ 2 ∂intervalLaw = 1 / 12 := by
  rw [integral_interval]
  have h (x : ℝ) : center x ^ 2 = x ^ 2 - x + 1 / 4 := by unfold center; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow,
    integral_id, intervalIntegral.integral_const]
  norm_num

private theorem abs_center_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |center x| ≤ 1 / 2 := by
  exact abs_le.2 ⟨by unfold center; linarith [hx.1], by unfold center; linarith [hx.2]⟩

private def standard (x : ℝ) : ℝ := √(12 : ℝ) * center x

private theorem continuous_standard : Continuous standard := by
  unfold standard
  let h := continuous_center
  fun_prop

private theorem integral_standard : ∫ x, standard x ∂intervalLaw = 0 := by
  simp [standard, integral_const_mul, integral_center]

private theorem integral_standard_sq : ∫ x, standard x ^ 2 ∂intervalLaw = 1 := by
  simp_rw [standard, mul_pow, integral_const_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12),
    integral_center_sq]
  norm_num

private def edgeCount (n : ℕ) : ℕ := Fintype.card (UpperPair n)

private def normalSum (n : ℕ) (u : Sample n) : ℝ :=
  (√(edgeCount n : ℝ))⁻¹ * ∑ e, standard (u e)

private theorem measurable_normalSum (n : ℕ) : Measurable (normalSum n) := by
  unfold normalSum
  have h := continuous_standard.measurable
  fun_prop

private def normalLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(law n).map (normalSum n), Measure.isProbabilityMeasure_map (measurable_normalSum n).aemeasurable⟩

private def standardGaussian : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

private theorem normalLaw_tendsto (hcard : Tendsto edgeCount atTop atTop) :
    Tendsto normalLaw atTop (𝓝 standardGaussian) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
  intro t
  change Tendsto (fun n => charFun ((law n).map (normalSum n)) t) atTop
    (𝓝 (charFun (gaussianReal 0 1) t))
  have hs : Measurable standard := continuous_standard.measurable
  have hchar (n : ℕ) :
      charFun ((law n).map (normalSum n)) t =
        charFun (intervalLaw.map standard) ((√(edgeCount n : ℝ))⁻¹ * t) ^ edgeCount n := by
    unfold normalSum
    have he (e : UpperPair n) : Measurable (fun u : Sample n => standard (u e)) :=
      hs.comp (measurable_pi_apply e)
    rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun e _ => (he e).aemeasurable)]
    unfold law
    have hi := iIndepFun_pi (μ := fun _ : UpperPair n => intervalLaw)
      (X := fun _ => standard) (fun _ => hs.aemeasurable)
    rw [hi.charFun_map_fun_sum_eq_prod (fun e => (he e).aemeasurable)]
    simp only [Finset.prod_apply]
    have hm (e : UpperPair n) : (law n).map (fun u => standard (u e)) =
        intervalLaw.map standard := by
      unfold law
      change (Measure.pi (fun _ : UpperPair n => intervalLaw)).map
        (standard ∘ Function.eval e) = intervalLaw.map standard
      rw [← Measure.map_map hs (measurable_pi_apply (X := fun _ : UpperPair n => ℝ) e), (measurePreserving_eval _ e).map_eq]
    change (∏ e : UpperPair n, charFun ((law n).map (fun u => standard (u e)))
         ((√(edgeCount n : ℝ))⁻¹ * t)) = _
    simp [hm, edgeCount]
  simp_rw [hchar]
  have h := (tendsto_charFun_inv_sqrt_mul_pow hs.aemeasurable
    integral_standard integral_standard_sq t).comp hcard
  simpa [Function.comp_def, charFun_gaussianReal, neg_div] using h

private theorem edge_sum {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ e : UpperPair n, f e.val.1 e.val.2 := by
  classical
  rw [← Fintype.sum_prod_type']
  let g : Fin n × Fin n → ℝ := fun p => f p.1 p.2
  change ∑ p, g p = _
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun p : Fin n × Fin n => p.1 < p.2)]
  have he : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p =
      ∑ e : UpperPair n, g e := by
    exact Finset.sum_subtype _ (fun p => Finset.mem_filter.trans (by simp)) g
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), g p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p := by
    simp only [Finset.sum_filter]
    rw [← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [g, h, h.not_gt, hs]
    · simp [g, h, hd]
    · simp [g, h, h.not_gt]
  rw [hswap, he]
  ring

private theorem edgeCount_cast (n : ℕ) :
    2 * (edgeCount n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  classical
  have h := edge_sum (fun i j : Fin n => if i = j then 0 else 1)
    (fun i j => by simp [eq_comm]) (fun i => by simp)
  have he (e : UpperPair n) : e.val.1 ≠ e.val.2 := e.property.ne
  simp only [he, if_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hi (i : Fin n) : (∑ j : Fin n, if i = j then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
    simp_rw [show ∀ j : Fin n, (if i = j then (0 : ℝ) else 1) = 1 - (if i = j then 1 else 0)
      from fun j => by split <;> norm_num]
    rw [Finset.sum_sub_distrib]
    simp
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.symm

private theorem edgeCount_tendsto : Tendsto edgeCount atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2 * k + 2)] with n hn
  have hc : (2 * k + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp := edgeCount_cast n
  have hk : (0 : ℝ) ≤ k := by positivity
  have hn' : 1 ≤ (n : ℝ) - 1 := by linarith
  have h := le_mul_of_one_le_right (show (0 : ℝ) ≤ n by positivity) hn'
  exact_mod_cast (show (k : ℝ) ≤ edgeCount n by linarith)

private def W {n : ℕ} (u : Sample n) : Matrix (Fin n) (Fin n) ℝ :=
  symmetricMatrix (fun e => center (u e))

private def edge {n : ℕ} (i j : Fin n) (h : i ≠ j) : UpperPair n :=
  ⟨(min i j, max i j), by
    rcases h.lt_or_gt with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le]
    · simpa [min_eq_right h.le, max_eq_left h.le]⟩

private theorem edge_eq_iff {n : ℕ} {i j k l : Fin n} {hij : i ≠ j} {hkl : k ≠ l} :
    edge i j hij = edge k l hkl ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases hij.lt_or_gt with h | h <;> rcases hkl.lt_or_gt with h' | h'
  all_goals
    simp only [edge, Subtype.mk.injEq, Prod.mk.injEq,
      min_eq_left h.le, min_eq_right h.le, max_eq_left h.le, max_eq_right h.le,
      min_eq_left h'.le, min_eq_right h'.le, max_eq_left h'.le, max_eq_right h'.le]
    grind

@[simp] private theorem W_diag {n : ℕ} (u : Sample n) (i : Fin n) : W u i i = 0 := by
  simp [W, symmetricMatrix]

private theorem W_apply {n : ℕ} (u : Sample n) {i j : Fin n} (h : i ≠ j) :
    W u i j = center (u (edge i j h)) := by
  rcases h.lt_or_gt with hij | hij
  · simp [W, symmetricMatrix, edge, hij, min_eq_left hij.le, max_eq_right hij.le]
  · simp [W, symmetricMatrix, edge, hij, hij.not_gt, min_eq_right hij.le, max_eq_left hij.le]

private theorem W_symm {n : ℕ} (u : Sample n) (i j : Fin n) : W u i j = W u j i := by
  by_cases h : i = j
  · subst j; rfl
  rw [W_apply u h, W_apply u (Ne.symm h), edge_eq_iff.2 (Or.inr ⟨rfl, rfl⟩)]

private theorem W_upper {n : ℕ} (u : Sample n) (e : UpperPair n) :
    W u e.val.1 e.val.2 = center (u e) := by
  simp [W, symmetricMatrix, e.property]

private theorem continuous_W {n : ℕ} (i j : Fin n) :
    Continuous (fun u : Sample n => W u i j) := by
  by_cases h : i = j
  · subst j; simpa only [W_diag] using (continuous_const : Continuous (fun _ : Sample n => (0 : ℝ)))
  · simp_rw [W_apply _ h]
    exact continuous_center.comp (continuous_apply _)

private theorem abs_W_le {n : ℕ} {u : Sample n} (hu : u ∈ cube n) (i j : Fin n) :
    |W u i j| ≤ 1 / 2 := by
  by_cases h : i = j
  · subst j; simp
  · rw [W_apply u h]
    exact abs_center_le (hu _ (Set.mem_univ _))

private theorem integral_cont {n : ℕ} {f : Sample n → ℝ} (hf : Continuous f) :
    Integrable f (law n) := by
  rw [law_eq]
  exact hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

private def pick {ι : Type*} [DecidableEq ι] (e q : ι) (x : ℝ) : ℝ :=
  if q = e then center x else 1

private theorem prod_pick {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (e : ι) :
    ∏ q, pick e q (u q) = center (u e) := by
  rw [Finset.prod_eq_single e]
  · simp [pick]
  · intro q _ h
    simp [pick, h]
  · simp

private theorem integral_four_zero {n : ℕ} (a b c d : UpperPair n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ u, (center (u a) * center (u b)) * (center (u c) * center (u d)) ∂law n = 0 := by
  simp_rw [← prod_pick, ← Finset.prod_mul_distrib]
  unfold law
  rw [integral_fintype_prod_eq_prod (fun q x => pick a q x * pick b q x * (pick c q x * pick d q x))]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simpa [pick, hab, hac, had] using integral_center

private theorem integral_two_zero {n : ℕ} (a b : UpperPair n) (hab : a ≠ b) :
    ∫ u, center (u a) * center (u b) ∂law n = 0 := by
  simp_rw [← prod_pick, ← Finset.prod_mul_distrib]
  unfold law
  rw [integral_fintype_prod_eq_prod (fun q x => pick a q x * pick b q x)]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simpa [pick, hab] using integral_center

private theorem integral_four_match {n : ℕ} (a b c d : UpperPair n) (hab : a ≠ b)
    (_hcd : c ≠ d) (h : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ∫ u, (center (u a) * center (u b)) * (center (u c) * center (u d)) ∂law n = 0 := by
  by_cases ha : a ≠ c ∧ a ≠ d
  · exact integral_four_zero a b c d hab ha.1 ha.2
  have hb : b ≠ c ∧ b ≠ d := by grind
  rw [← integral_four_zero b a c d hab.symm hb.1 hb.2]
  congr 1
  funext u
  ring

private theorem integral_W_four_le {n : ℕ} (i j k l i' j' k' l' : Fin n) :
    ∫ u, (W u i j * W u k l) * (W u i' j' * W u k' l') ∂law n ≤ 1 := by
  have hW := continuous_W (n := n)
  have hf : Integrable (fun u => (W u i j * W u k l) * (W u i' j' * W u k' l')) (law n) :=
    integral_cont (by fun_prop)
  have he : ∀ᵐ u ∂law n, (W u i j * W u k l) * (W u i' j' * W u k' l') ≤ 1 := by
    filter_upwards [ae_cube n] with u hu
    apply (le_abs_self _).trans
    simp only [abs_mul]
    have h (s t : Fin n) : |W u s t| ≤ 1 := (abs_W_le hu s t).trans (by norm_num)
    calc
      _ ≤ (1 : ℝ) * 1 * (1 * 1) := by gcongr <;> apply h
      _ = 1 := by ring
  simpa using integral_mono_ae hf (integrable_const (1 : ℝ)) he

/-- Two length-two paths with distinct edges contribute only when their unordered edge sets agree. -/
private theorem integral_paths_zero {n : ℕ} {i j k i' j' k' : Fin n}
    (h : ¬ (i = i' ∧ ((j = j' ∧ k = k') ∨ (j = k' ∧ k = j')))) (hj : j ≠ k)
    (hj' : j' ≠ k') :
    ∫ u, (W u i j * W u i k) * (W u i' j' * W u i' k') ∂law n = 0 := by
  by_cases hij : i = j
  · subst j; simp
  by_cases hik : i = k
  · subst k; simp
  by_cases hij' : i' = j'
  · subst j'; simp
  by_cases hik' : i' = k'
  · subst k'; simp
  simp_rw [W_apply _ hij, W_apply _ hik, W_apply _ hij', W_apply _ hik']
  apply integral_four_match
  · simp only [ne_eq, edge_eq_iff]
    grind
  · simp only [ne_eq, edge_eq_iff]
    grind
  · simp only [edge_eq_iff]
    grind

private theorem integral_two_paths_zero {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    ∫ u, (W u k i * W u k j) * (W u l i * W u l j) ∂law n = 0 := by
  exact integral_paths_zero (fun h => hkl h.1) hij hij

private theorem integral_sum_cont {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → Sample n → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    ∫ u, ∑ i, f i u ∂law n = ∑ i, ∫ u, f i u ∂law n :=
  integral_finsetSum _ fun i _ => integral_cont (hf i)

private theorem integral_sum_sq {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → Sample n → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    ∫ u, (∑ i, f i u) ^ 2 ∂law n = ∑ i, ∑ j, ∫ u, f i u * f j u ∂law n := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_sum_cont (fun i u => ∑ j, f i u * f j u) (fun _ => by fun_prop)]
  exact Finset.sum_congr rfl fun i _ =>
    integral_sum_cont (fun j u => f i u * f j u) (fun _ => by fun_prop)

/-- The fourth trace moment of the symmetric matrix is the squared Frobenius norm of its square. -/
private def fourth {n : ℕ} (u : Sample n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, W u k i * W u k j) ^ 2

private theorem continuous_fourth (n : ℕ) : Continuous (@fourth n) := by
  have hW := continuous_W (n := n)
  unfold fourth
  fun_prop

private theorem fourth_nonneg {n : ℕ} (u : Sample n) : 0 ≤ fourth u := by
  unfold fourth
  positivity

private theorem integral_fourth {n : ℕ} : ∫ u, fourth u ∂law n ≤ 2 * (n : ℝ) ^ 3 := by
  have hW := continuous_W (n := n)
  have hoff (i j : Fin n) (hij : i ≠ j) :
      ∫ u, (∑ k : Fin n, W u k i * W u k j) ^ 2 ∂law n ≤ (n : ℝ) := by
    rw [integral_sum_sq (fun k u => W u k i * W u k j) (fun _ => by fun_prop)]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        rw [Finset.sum_eq_single k (fun l _ hl => integral_two_paths_zero hij (Ne.symm hl))
          (by simp)]
        exact integral_W_four_le k i k j k i k j
      _ = _ := by simp
  have hdiag (i : Fin n) : ∫ u, (∑ k : Fin n, W u k i * W u k i) ^ 2 ∂law n ≤ (n : ℝ) ^ 2 := by
    rw [integral_sum_sq (fun k u => W u k i * W u k i) (fun _ => by fun_prop)]
    calc
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
          integral_W_four_le k i k i l i l i
      _ = _ := by simp [pow_two]
  unfold fourth
  rw [integral_sum_cont (fun i u => ∑ j : Fin n, (∑ k : Fin n, W u k i * W u k j) ^ 2)
    (fun _ => by fun_prop)]
  have hsum (i : Fin n) :=
    integral_sum_cont (fun j u => (∑ k : Fin n, W u k i * W u k j) ^ 2) (fun _ => by fun_prop)
  simp_rw [hsum]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((n : ℝ) + if i = j then (n : ℝ) ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · subst j
        linarith [hdiag i, Nat.cast_nonneg (α := ℝ) n]
      · simpa using hoff i j h
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

private def path {n : ℕ} (p : Triple n) (u : Sample n) : ℝ :=
  if p.2.1 = p.2.2 then 0 else W u p.1 p.2.1 * W u p.1 p.2.2

private theorem continuous_path {n : ℕ} (p : Triple n) : Continuous (path p) := by
  have hW := continuous_W (n := n)
  unfold path
  split <;> fun_prop

private def crossSum {n : ℕ} (u : Sample n) : ℝ := ∑ p : Triple n, path p u

private theorem continuous_crossSum (n : ℕ) : Continuous (@crossSum n) := by
  unfold crossSum
  exact continuous_finsetSum _ fun p _ => continuous_path p

private theorem integral_path_le {n : ℕ} (p q : Triple n) :
    ∫ u, path p u * path q u ∂law n ≤
      (if q = p then 1 else 0) + (if q = (p.1, p.2.2, p.2.1) then 1 else 0) := by
  unfold path
  by_cases hp : p.2.1 = p.2.2
  · simp [hp]; positivity
  by_cases hq : q.2.1 = q.2.2
  · simp [hq]; positivity
  simp only [hp, hq, if_false]
  split_ifs with h₁ h₂ h₂
  · linarith [integral_W_four_le p.1 p.2.1 p.1 p.2.2 q.1 q.2.1 q.1 q.2.2]
  · simpa using integral_W_four_le p.1 p.2.1 p.1 p.2.2 q.1 q.2.1 q.1 q.2.2
  · simpa using integral_W_four_le p.1 p.2.1 p.1 p.2.2 q.1 q.2.1 q.1 q.2.2
  · rw [integral_paths_zero _ hp hq]
    · norm_num
    · rcases p with ⟨i, j, k⟩
      rcases q with ⟨i', j', k'⟩
      simp only [Prod.mk.injEq] at h₁ h₂ ⊢
      grind

private theorem integral_cross_sq {n : ℕ} :
    ∫ u, crossSum u ^ 2 ∂law n ≤ 2 * (n : ℝ) ^ 3 := by
  unfold crossSum
  rw [integral_sum_sq path continuous_path]
  calc
    _ ≤ ∑ p : Triple n, ∑ q : Triple n,
        ((if q = p then (1 : ℝ) else 0) + (if q = (p.1, p.2.2, p.2.1) then 1 else 0)) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => integral_path_le p q
    _ = _ := by
      simp [Finset.sum_add_distrib, Fintype.card_prod]
      ring

private def rowSq {n : ℕ} (u : Sample n) : ℝ := ∑ i : Fin n, (∑ j : Fin n, W u i j) ^ 2

private theorem continuous_rowSq (n : ℕ) : Continuous (@rowSq n) := by
  have hW := continuous_W (n := n)
  unfold rowSq
  fun_prop

private def diagSq {n : ℕ} (u : Sample n) : ℝ := ∑ e : UpperPair n, center (u e) ^ 2

private theorem continuous_diagSq (n : ℕ) : Continuous (@diagSq n) := by
  unfold diagSq
  exact continuous_finsetSum _ (fun e _ => (continuous_center.comp (continuous_apply e)).pow 2)

private theorem rowSq_split {n : ℕ} (u : Sample n) :
    rowSq u = 2 * diagSq u + crossSum u := by
  have hid (i : Fin n) :
      (∑ j : Fin n, W u i j) ^ 2 =
        (∑ j : Fin n, W u i j ^ 2) + ∑ j : Fin n, ∑ k : Fin n, path (i, j, k) u := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hsingle : (∑ k : Fin n, if j = k then W u i j * W u i j else 0) = W u i j * W u i j := by
      simp
    rw [← hsingle, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : j = k
    · subst k
      simp [path]
    · simp [path, h]
  unfold rowSq crossSum diagSq
  simp_rw [hid, Finset.sum_add_distrib]
  rw [edge_sum (fun i j => W u i j ^ 2)
    (fun i j => by rw [W_symm u i j]) (fun i => by simp)]
  simp_rw [W_upper]
  congr 1
  rw [Fintype.sum_prod_type (f := fun p : Triple n => path p u)]
  apply Finset.sum_congr rfl
  intro i _
  exact (Fintype.sum_prod_type (f := fun p : Fin n × Fin n => path (i, p.1, p.2) u)).symm

private theorem square_center_memLp : MemLp (fun x => center x ^ 2) 2 intervalLaw := by
  apply MemLp.of_bound (continuous_center.pow 2).aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := 0) (b := 1))]
    with x hx
  change ‖center x ^ 2‖ ≤ 1
  rw [Real.norm_eq_abs, abs_pow]
  nlinarith [abs_center_le hx, abs_nonneg (center x)]

private theorem integral_diag_deviation (n : ℕ) :
    ∫ u, (diagSq u - (edgeCount n : ℝ) / 12) ^ 2 ∂law n ≤ (edgeCount n : ℝ) := by
  have hmean : ∫ u, diagSq u ∂law n = (edgeCount n : ℝ) / 12 := by
    unfold diagSq
    rw [integral_sum_cont (fun e u => center (u e) ^ 2) (fun e => (continuous_center.comp (continuous_apply e)).pow 2)]
    have he (e : UpperPair n) : ∫ u : Sample n, center (u e) ^ 2 ∂law n = 1 / 12 := by
      rw [← integral_center_sq]
      exact integral_comp_eval (μ := fun _ : UpperPair n => intervalLaw) (i := e)
        (continuous_center.pow 2).aestronglyMeasurable
    simp [he, edgeCount, div_eq_mul_inv]
  rw [← hmean, ← variance_eq_integral (continuous_diagSq n).measurable.aemeasurable]
  have hv : variance (diagSq (n := n)) (law n) =
      ∑ _e : UpperPair n, variance (fun x => center x ^ 2) intervalLaw := by
    unfold law diagSq
    convert variance_sum_pi (X := fun _ : UpperPair n => fun x => center x ^ 2)
      (μ := fun _ => intervalLaw) (fun _ => square_center_memLp) using 2
    funext u
    simp only [Finset.sum_apply]
  rw [hv]
  calc
    _ ≤ ∑ _ : UpperPair n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      exact (variance_le_sq_of_bounded (a := 0) (b := 1)
        (X := fun x => center x ^ 2) (by
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
            (measurableSet_Icc (a := 0) (b := 1))] with x hx
          exact ⟨sq_nonneg _, by have h := abs_center_le hx; rw [← sq_abs]; nlinarith [abs_nonneg (center x)]⟩)
        (continuous_center.pow 2).measurable.aemeasurable).trans (by norm_num)
    _ = _ := by simp [edgeCount]

private def linearSum {n : ℕ} (u : Sample n) : ℝ :=
  2 / (n : ℝ) * ∑ e, center (u e)

private theorem continuous_linearSum (n : ℕ) : Continuous (@linearSum n) := by
  unfold linearSum
  exact continuous_const.mul (continuous_finsetSum _
    fun e _ => continuous_center.comp (continuous_apply e))

private theorem integral_linearSq (n : ℕ) : ∫ u, linearSum u ^ 2 ∂law n ≤ 1 := by
  unfold linearSum
  simp_rw [mul_pow, integral_const_mul]
  rw [integral_sum_sq (fun e u => center (u e))
    (fun e => continuous_center.comp (continuous_apply e))]
  have hh (e : UpperPair n) :
      ∑ f : UpperPair n, ∫ u : Sample n, center (u e) * center (u f) ∂law n = 1 / 12 := by
    rw [Finset.sum_eq_single e (fun f _ hf => integral_two_zero e f (Ne.symm hf)) (by simp)]
    simp_rw [← pow_two, ← integral_center_sq]
    exact integral_comp_eval (μ := fun _ : UpperPair n => intervalLaw) (i := e)
      (continuous_center.pow 2).aestronglyMeasurable
  simp_rw [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : n = 0
  · subst n; norm_num
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
  have hc := edgeCount_cast n
  change (2 / (n : ℝ)) ^ 2 * ((edgeCount n : ℝ) * (1 / 12)) ≤ 1
  have he : (2 / (n : ℝ)) ^ 2 * ((edgeCount n : ℝ) * (1 / 12)) =
      (4 * ((edgeCount n : ℝ) * (1 / 12))) / (n : ℝ) ^ 2 := by
    field_simp
    ring
  rw [he, div_le_iff₀ (show 0 < (n : ℝ) ^ 2 by positivity)]
  nlinarith

section Perturbation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def rayleigh (a : ℝ) (e : E) (T : E →ₗ[ℝ] E) (v : E) : ℝ :=
  a * ⟪e, v⟫ ^ 2 + ⟪v, T v⟫

private theorem perp_decomposition (e v : E) (he : ‖e‖ = 1) :
    ⟪e, v - ⟪e, v⟫ • e⟫ = 0 ∧
    ‖v - ⟪e, v⟫ • e‖ ^ 2 = ‖v‖ ^ 2 - ⟪e, v⟫ ^ 2 := by
  have he' : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  constructor
  · simp [inner_sub_right, real_inner_smul_right, he]
  · rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq v, he']
    rw [real_inner_comm e v]
    ring

private theorem rayleigh_upper (a d : ℝ) (e v : E) (T : E →ₗ[ℝ] E)
    (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hs : T.IsSymmetric)
    (hd : ∀ w, |⟪w, T w⟫| ≤ d * ‖w‖ ^ 2)
    (hgap : 0 < a + ⟪e, T e⟫ - d) :
    rayleigh a e T v ≤
      a + ⟪e, T e⟫ + ‖T e - ⟪e, T e⟫ • e‖ ^ 2 / (a + ⟪e, T e⟫ - d) := by
  let c := ⟪e, v⟫
  let y := v - c • e
  let z := ⟪e, T e⟫
  let b := T e - z • e
  have hg : 0 < a + z - d := hgap
  obtain ⟨hy, hy'⟩ : ⟪e, y⟫ = 0 ∧ ‖y‖ ^ 2 = ‖v‖ ^ 2 - c ^ 2 :=
    perp_decomposition e v he
  rw [hv, one_pow] at hy'
  have hc : |c| ≤ 1 := by
    simpa [c, he, hv] using abs_real_inner_le_norm e v
  have hv' : v = c • e + y := by dsimp [y]; abel
  have hb : ⟪b, y⟫ = ⟪T e, y⟫ := by simp [b, inner_sub_left, real_inner_smul_left, hy]
  have hcross : c * ⟪b, y⟫ ≤ ‖b‖ * ‖y‖ := by
    calc
      _ ≤ |c * ⟪b, y⟫| := le_abs_self _
      _ ≤ 1 * (‖b‖ * ‖y‖) := by
        rw [abs_mul]
        exact mul_le_mul hc (abs_real_inner_le_norm b y) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hbL : ⟪y, T e⟫ = ⟪b, y⟫ := by rw [hb, real_inner_comm]
  have hbR : ⟪e, T y⟫ = ⟪b, y⟫ := by rw [hb, hs e y]
  have hz : ⟪e, T e⟫ = z := rfl
  have hform : rayleigh a e T v = (a + z) * c ^ 2 + (2 * (c * ⟪b, y⟫) + ⟪y, T y⟫) := by
    unfold rayleigh
    change a * c ^ 2 + ⟪v, T v⟫ = _
    conv_lhs => arg 2; rw [hv']
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hbL, hbR, hz]
    ring
  change rayleigh a e T v ≤ a + z + ‖b‖ ^ 2 / (a + z - d)
  rw [hform]
  have hquad : 2 * (‖b‖ * ‖y‖) - (a + z - d) * ‖y‖ ^ 2 ≤ ‖b‖ ^ 2 / (a + z - d) := by
    apply (le_div_iff₀ hg).2
    nlinarith [sq_nonneg ((a + z - d) * ‖y‖ - ‖b‖)]
  have hyy := (le_abs_self _).trans (hd y)
  have heq : (a + z) * c ^ 2 + d * ‖y‖ ^ 2 =
      a + z - (a + z - d) * ‖y‖ ^ 2 := by rw [hy']; ring
  linarith

private theorem rayleigh_lower (a d : ℝ) (e : E) (T : E →ₗ[ℝ] E)
    (he : ‖e‖ = 1) (hs : T.IsSymmetric)
    (hd : ∀ w, |⟪w, T w⟫| ≤ d * ‖w‖ ^ 2)
    (ha : 0 < a) :
    ∃ v, ‖v‖ = 1 ∧ a + ⟪e, T e⟫ +
      ((a - ⟪e, T e⟫ - d) / a) *
        (‖T e - ⟪e, T e⟫ • e‖ ^ 2 / a) /
        (1 + ‖T e - ⟪e, T e⟫ • e‖ ^ 2 / a ^ 2) ≤ rayleigh a e T v := by
  let z := ⟪e, T e⟫
  let b := T e - z • e
  let w := e + a⁻¹ • b
  obtain ⟨hb, hb'⟩ : ⟪e, b⟫ = 0 ∧ ‖b‖ ^ 2 = ‖T e‖ ^ 2 - z ^ 2 :=
    perp_decomposition e (T e) he
  have heb : ⟪b, e⟫ = 0 := by rwa [real_inner_comm]
  have he' : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hw : ‖w‖ ^ 2 = 1 + ‖b‖ ^ 2 / a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [w]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he', hb, heb, mul_zero, add_zero, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    field_simp
    ring
  have hwpos : 0 < ‖w‖ := by
    have hh : 0 < 1 + ‖b‖ ^ 2 / a ^ 2 := by positivity
    by_contra! h
    have hz : ‖w‖ = 0 := le_antisymm h (norm_nonneg _)
    simp [hz] at hw
    linarith
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hwpos.ne'], ?_⟩
  have hTb : ⟪b, T e⟫ = ‖b‖ ^ 2 := by
    have hTe : T e = b + z • e := by dsimp [b]; abel
    calc
      ⟪b, T e⟫ = ⟪b, b + z • e⟫ := congrArg (fun v => ⟪b, v⟫) hTe
      _ = _ := by simp [inner_add_right, real_inner_smul_right, heb]
  have hform : rayleigh a e T w = a + z + 2 / a * ‖b‖ ^ 2 + ⟪b, T b⟫ / a ^ 2 := by
    unfold rayleigh
    dsimp [w]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he', hb, mul_zero, add_zero, one_pow]
    have h1 : ⟪e, T b⟫ = ‖b‖ ^ 2 := by rw [← hs e b, real_inner_comm, hTb]
    have h2 : ⟪b, T e⟫ = ‖b‖ ^ 2 := hTb
    rw [h1, h2]
    change a * 1 + (z + a⁻¹ * ‖b‖ ^ 2 + (a⁻¹ * ‖b‖ ^ 2 + a⁻¹ * (a⁻¹ * ⟪b, T b⟫))) = _
    field_simp
    ring
  have hscale : rayleigh a e T (‖w‖⁻¹ • w) = rayleigh a e T w / ‖w‖ ^ 2 := by
    unfold rayleigh
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  change a + z + ((a - z - d) / a) * (‖b‖ ^ 2 / a) / (1 + ‖b‖ ^ 2 / a ^ 2) ≤ _
  rw [hscale, hform, hw]
  apply (le_div_iff₀ (by positivity : 0 < 1 + ‖b‖ ^ 2 / a ^ 2)).2
  have hbb : -(d * ‖b‖ ^ 2) ≤ ⟪b, T b⟫ := (abs_le.1 (hd b)).1
  have hdiv := div_le_div_of_nonneg_right hbb (show 0 ≤ a ^ 2 by positivity)
  have hid : (a + z + (a - z - d) / a * (‖b‖ ^ 2 / a) /
      (1 + ‖b‖ ^ 2 / a ^ 2)) * (1 + ‖b‖ ^ 2 / a ^ 2) =
      a + z + 2 / a * ‖b‖ ^ 2 + (-(d * ‖b‖ ^ 2)) / a ^ 2 := by
    field_simp
    ring
  linarith

end Perturbation
private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def unitConst (n : ℕ) : Vec n :=
  WithLp.toLp 2 (fun _ => (√(n : ℝ))⁻¹)

private theorem norm_unitConst {n : ℕ} (hn : 0 < n) : ‖unitConst n‖ = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : ‖unitConst n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ _ : Fin n, ((√(n : ℝ))⁻¹) ^ 2) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hn'.le, mul_inv_cancel₀ hn'.ne']
  nlinarith [norm_nonneg (unitConst n)]

private theorem innerMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v w : Vec n) :
    ⟪v, A.toEuclideanLin w⟫ = ∑ i, ∑ j, v.ofLp i * A i j * w.ofLp j := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem W_symmetric {n : ℕ} (u : Sample n) :
    (W u).toEuclideanLin.IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.2
  ext i j
  simpa [Matrix.conjTranspose_apply] using W_symm u j i

private theorem eig_rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    largestEigenvalue A = sSup ((fun v : Vec n => ⟪v, A.toEuclideanLin v⟫) '' Metric.sphere 0 1) := by
  unfold largestEigenvalue
  congr 1
  ext x
  constructor
  · rintro ⟨v, hnorm, rfl⟩
    refine ⟨WithLp.toLp 2 v, ?_, ?_⟩
    · simp only [Metric.mem_sphere, dist_zero_right]
      have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
      change ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, (v i) ^ 2 at h
      rw [hnorm] at h
      nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    · exact innerMat A (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v.ofLp, ?_, (innerMat A v v)⟩
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 hv, one_pow]

private theorem bdd_rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove ((fun v : Vec n => ⟪v, A.toEuclideanLin v⟫) '' Metric.sphere 0 1) :=
  (isCompact_sphere _ _ |>.image
    (continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional)).bddAbove

private def fluctuation {n : ℕ} (u : Sample n) : ℝ :=
  largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3)

private theorem measurable_fluctuation (n : ℕ) : Measurable (@fluctuation n) := by
  unfold fluctuation
  apply Measurable.sub_const
  by_cases hn : n = 0
  · subst n
    have h (u : Sample 0) : symmetricMatrix u = (0 : Matrix (Fin 0) (Fin 0) ℝ) :=
      Subsingleton.elim _ _
    simp_rw [h]
    exact measurable_const
  apply measurable_of_Iic
  intro a
  have hnonempty : (Metric.sphere (0 : Vec n) 1).Nonempty :=
    ⟨unitConst n, mem_sphere_zero_iff_norm.2 (norm_unitConst (Nat.pos_of_ne_zero hn))⟩
  have hcont (i j : Fin n) : Continuous (fun u : Sample n => symmetricMatrix u i j) := by
    unfold symmetricMatrix
    split
    · exact continuous_apply _
    · split
      · exact continuous_apply _
      · exact continuous_const
  have heq : (fun u : Sample n => largestEigenvalue (symmetricMatrix u)) ⁻¹' Set.Iic a =
      ⋂ v : Metric.sphere (0 : Vec n) 1,
        {u : Sample n | ⟪v.val, (symmetricMatrix u).toEuclideanLin v.val⟫ ≤ a} := by
    ext u
    rw [Set.mem_preimage, Set.mem_Iic, eig_rayleigh, csSup_le_iff (bdd_rayleigh _) (hnonempty.image _)]
    simp
  rw [heq]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro v
  simp_rw [innerMat]
  exact isClosed_le (by fun_prop) continuous_const

private theorem inner_unitConst {n : ℕ} {u : Sample n} (hn : 0 < n) :
    ⟪unitConst n, (W u).toEuclideanLin (unitConst n)⟫ = linearSum u := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [innerMat]
  have hterm (i j : Fin n) : (unitConst n).ofLp i * W u i j * (unitConst n).ofLp j =
      (n : ℝ)⁻¹ * W u i j := by
    change (√(n : ℝ))⁻¹ * W u i j * (√(n : ℝ))⁻¹ = _
    calc
      _ = ((√(n : ℝ)) ^ 2)⁻¹ * W u i j := by rw [← inv_pow]; ring
      _ = _ := by rw [Real.sq_sqrt hn'.le]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [edge_sum (W u) (W_symm u) (W_diag u)]
  simp_rw [W_upper]
  unfold linearSum
  ring

private theorem norm_W_unitConst {n : ℕ} {u : Sample n} (hn : 0 < n) :
    ‖(W u).toEuclideanLin (unitConst n)‖ ^ 2 = rowSq u / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  change ∑ i : Fin n, (∑ j, W u i j * (√(n : ℝ))⁻¹) ^ 2 = _
  simp_rw [← Finset.sum_mul, mul_pow, inv_pow, Real.sq_sqrt hn'.le, ← Finset.sum_mul]
  simp [rowSq, div_eq_mul_inv]

private theorem inner_comparison {n : ℕ} (u : Sample n) (v : Vec n) (hn : 0 < n) (hv : ‖v‖ = 1) :
    ⟪v, (symmetricMatrix u).toEuclideanLin v⟫ =
      rayleigh ((n : ℝ) / 2) (unitConst n) (W u).toEuclideanLin v - 1 / 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnm : (∑ i, (v.ofLp i) ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow]
  have hA (i j : Fin n) : symmetricMatrix u i j =
      W u i j + 1 / 2 - (if i = j then 1 / 2 else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [W, symmetricMatrix, h, h.ne, center]
    · subst j; norm_num [symmetricMatrix]
    · simp [W, symmetricMatrix, h, h.ne.symm, h.not_gt, center]
  have hc : ⟪unitConst n, v⟫ = (√(n : ℝ))⁻¹ * ∑ i, v.ofLp i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change v.ofLp i * (√(n : ℝ))⁻¹ = _
    ring
  unfold rayleigh
  rw [innerMat (symmetricMatrix u), innerMat (W u), hc]
  simp only [hA, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hhalf : (∑ i : Fin n, ∑ j : Fin n, v.ofLp i * (1 / 2) * v.ofLp j) =
      (∑ i, v.ofLp i) ^ 2 / 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
    ring
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, v.ofLp i * (if i = j then 1 / 2 else 0) * v.ofLp j) =
      1 / 2 := by
    have h (i j : Fin n) :
        v.ofLp i * (if i = j then 1 / 2 else 0) * v.ofLp j =
          if i = j then (v.ofLp i) ^ 2 / 2 else 0 := by split <;> (subst_vars; ring)
    simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_div, hnm]
  rw [hhalf, hdiag, mul_pow, inv_pow, Real.sq_sqrt hn'.le]
  field_simp
  ring

private def noiseBound {n : ℕ} (u : Sample n) : ℝ := √(√(fourth u))

private theorem continuous_noiseBound (n : ℕ) : Continuous (@noiseBound n) := by
  exact Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (continuous_fourth n))

private theorem op_bound {n : ℕ} (u : Sample n) (v : Vec n) :
    |⟪v, (W u).toEuclideanLin v⟫| ≤ noiseBound u * ‖v‖ ^ 2 := by
  let T := (W u).toEuclideanLin
  let f := fourth u
  have hf : 0 ≤ f := fourth_nonneg u
  have hTv : ‖T (T v)‖ ^ 2 ≤ f * ‖v‖ ^ 2 := by
    have hcomp (i : Fin n) :
        (T (T v)).ofLp i = ∑ j, (∑ k, W u k i * W u k j) * v.ofLp j := by
      change ((W u).toEuclideanLin ((W u).toEuclideanLin v)).ofLp i = _
      simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, W_symm u i]
      exact Finset.sum_comm
    rw [EuclideanSpace.real_norm_sq_eq (T (T v)), EuclideanSpace.real_norm_sq_eq v]
    simp_rw [hcomp]
    unfold f fourth
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ∑ k, W u k i * W u k j) v.ofLp
  have hr : ‖T (T v)‖ ≤ √f * ‖v‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
    rwa [mul_pow, Real.sq_sqrt hf]
  have hnorm : ‖T v‖ ^ 2 ≤ √f * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, (W_symmetric u) v (T v)]
    calc
      _ ≤ ‖v‖ * ‖T (T v)‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖v‖ * (√f * ‖v‖) := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = _ := by ring
  have hroot : ‖T v‖ ≤ noiseBound u * ‖v‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by unfold noiseBound; positivity)
    rwa [mul_pow, noiseBound, Real.sq_sqrt (Real.sqrt_nonneg _)]
  calc
    _ ≤ ‖v‖ * ‖T v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (noiseBound u * ‖v‖) := mul_le_mul_of_nonneg_left hroot (norm_nonneg _)
    _ = _ := by ring

private def correction {n : ℕ} (u : Sample n) : ℝ := rowSq u / n ^ 2 - linearSum u ^ 2 / n

/-- The constant vector and its orthogonal complement give two bounds for the eigenvalue correction. -/
private theorem spectral_bounds {n : ℕ} (u : Sample n) (hn : 0 < n)
    (hgap : 0 < 1 / 2 + linearSum u / n - noiseBound u / n) :
    (1 - 2 * (linearSum u / n + noiseBound u / n)) * (2 * correction u) /
        (1 + 4 * (correction u / n)) - 1 / 6 ≤ fluctuation u - linearSum u ∧
    fluctuation u - linearSum u ≤
      correction u / (1 / 2 + linearSum u / n - noiseBound u / n) - 1 / 6 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let a := (n : ℝ) / 2
  let e := unitConst n
  let T := (W u).toEuclideanLin
  let z := linearSum u
  let d := noiseBound u
  let q := correction u
  have he : ‖e‖ = 1 := norm_unitConst hn
  have hz : ⟪e, T e⟫ = z := inner_unitConst hn
  have hb : ‖T e - z • e‖ ^ 2 = (n : ℝ) * q := by
    rw [← hz, (perp_decomposition e (T e) he).2, hz, norm_W_unitConst hn]
    unfold q correction
    field_simp
    ring
  have hg : 0 < a + z - d := by
    have hh := mul_pos hn' hgap
    have heq : a + z - d = (n : ℝ) * (1 / 2 + linearSum u / n - noiseBound u / n) := by
      dsimp [a, z, d]
      field_simp
    rwa [heq]
  have hne : (Metric.sphere (0 : Vec n) 1).Nonempty := ⟨e, mem_sphere_zero_iff_norm.2 he⟩
  have hu : largestEigenvalue (symmetricMatrix u) ≤ a + z + (n : ℝ) * q / (a + z - d) - 1 / 2 := by
    rw [eig_rayleigh]
    apply csSup_le (hne.image _)
    rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_sphere_zero_iff_norm.1 hv
    dsimp only
    rw [inner_comparison u v hn hv']
    have h := rayleigh_upper a d e v T he hv' (W_symmetric u) (op_bound u) (by rwa [hz])
    rw [hz, hb] at h
    exact sub_le_sub_right h _
  have hl : a + z + ((a - z - d) / a) * ((n : ℝ) * q / a) /
      (1 + (n : ℝ) * q / a ^ 2) - 1 / 2 ≤ largestEigenvalue (symmetricMatrix u) := by
    obtain ⟨v, hv, hh⟩ := rayleigh_lower a d e T he (W_symmetric u) (op_bound u) (by dsimp [a]; positivity)
    rw [hz, hb] at hh
    rw [eig_rayleigh]
    apply (sub_le_sub_right hh _).trans
    rw [← inner_comparison u v hn hv]
    exact le_csSup (bdd_rayleigh _) ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩
  have heU : (n : ℝ) * q / (a + z - d) = q / (1 / 2 + z / n - d / n) := by
    have hh : a + z - d = n * (1 / 2 + z / n - d / n) := by
      dsimp [a]; field_simp
    rw [hh, mul_div_mul_left _ _ hn'.ne']
  have heL₁ : (a - z - d) / a = 1 - 2 * (z / n + d / n) := by
    dsimp [a]; field_simp; ring
  have heL₂ : (n : ℝ) * q / a = 2 * q := by
    dsimp [a]; field_simp
  have heL₃ : (n : ℝ) * q / a ^ 2 = 4 * (q / n) := by
    dsimp [a]; field_simp; ring
  rw [heU] at hu
  rw [heL₁, heL₂, heL₃] at hl
  change _ ≤ largestEigenvalue (symmetricMatrix u) - (a - 1 / 3) - z ∧
    largestEigenvalue (symmetricMatrix u) - (a - 1 / 3) - z ≤ _
  constructor <;> linarith

/-- The squared row sums concentrate around twice the sum of the entry variances. -/
private theorem integral_row_deviation (n : ℕ) (hn : 0 < n) :
    ∫ u, (rowSq u - 2 * ((edgeCount n : ℝ) / 12)) ^ 2 ∂law n ≤ 12 * (n : ℝ) ^ 3 := by
  let f : Sample n → ℝ := fun u => (diagSq u - (edgeCount n : ℝ) / 12) ^ 2
  let g : Sample n → ℝ := fun u => crossSum u ^ 2
  have hrow := continuous_rowSq n
  have hf : Continuous f := ((continuous_diagSq n).sub continuous_const).pow 2
  have hg : Continuous g := (continuous_crossSum n).pow 2
  have hh (u : Sample n) :
      (rowSq u - 2 * ((edgeCount n : ℝ) / 12)) ^ 2 ≤ 8 * f u + 2 * g u := by
    rw [rowSq_split]
    dsimp [f, g]
    nlinarith [sq_nonneg (2 * (diagSq u - (edgeCount n : ℝ) / 12) - crossSum u)]
  calc
    _ ≤ ∫ u, 8 * f u + 2 * g u ∂law n :=
      integral_mono (integral_cont (by fun_prop)) (integral_cont (by fun_prop)) hh
    _ = 8 * (∫ u, f u ∂law n) + 2 * (∫ u, g u ∂law n) := by
      rw [integral_add (by exact (integral_cont hf).const_mul _) (by exact (integral_cont hg).const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ 8 * (edgeCount n : ℝ) + 2 * (2 * (n : ℝ) ^ 3) := by
      gcongr
      · exact integral_diag_deviation n
      · exact integral_cross_sq
    _ ≤ _ := by
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hc := edgeCount_cast n
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) ^ 2 by positivity) (sub_nonneg.2 hn')]

private abbrev Samples := (n : ℕ) → Sample n

private def productLaw : Measure Samples := Measure.infinitePi law

private instance : IsProbabilityMeasure productLaw := by
  unfold productLaw
  infer_instance

private theorem eval_law (n : ℕ) : productLaw.map (Function.eval n) = law n :=
  (measurePreserving_eval_infinitePi law n).map_eq

private theorem moment_to_measure (f : (n : ℕ) → Sample n → ℝ)
    (hf : ∀ n, Continuous (f n)) (p : ℕ) (C : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∫ u, |f n u| ^ p ∂law n ≤ C / n) :
    TendstoInMeasure productLaw (fun n (ω : Samples) => f n (ω n)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [sub_zero, Real.norm_eq_abs]
  have hεp : 0 < ε ^ p := pow_pos hε _
  have he (n : ℕ) : productLaw {ω : Samples | ε ≤ |f n (ω n)|} = law n {u | ε ≤ |f n u|} := by
    rw [← eval_law n, Measure.map_apply (measurable_pi_apply n)
      (measurableSet_le measurable_const (hf n).abs.measurable)]
    rfl
  have hbound : ∀ᶠ n : ℕ in atTop, productLaw {ω : Samples | ε ≤ |f n (ω n)|} ≤
      ENNReal.ofReal ((C / n) / ε ^ p) := by
    filter_upwards [h] with n hn
    rw [he n]
    have hi : Integrable (fun u => |f n u| ^ p / ε ^ p) (law n) :=
      integral_cont (((hf n).abs.pow p).div_const _)
    apply (hi.measure_le_integral (ae_of_all _ (by intro u; positivity)) ?_).trans
    · rw [integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hn hεp.le)
    · intro u hu
      exact (le_div_iff₀ hεp).2 (by simpa using pow_le_pow_left₀ hε.le hu p)
  have hc : Tendsto (fun n : ℕ => (C / (n : ℝ)) / ε ^ p) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C).div_const (ε ^ p))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc)
    (.of_forall fun _ => zero_le) hbound

private theorem noise_in_measure :
    TendstoInMeasure productLaw (fun n (ω : Samples) => noiseBound (ω n) / n) atTop (fun _ => 0) := by
  apply moment_to_measure (fun n u => noiseBound u / n)
    (fun n => (continuous_noiseBound n).div_const _) 4 2
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh (u : Sample n) : |noiseBound u / n| ^ 4 = fourth u / (n : ℝ) ^ 4 := by
    rw [abs_of_nonneg (by unfold noiseBound; positivity), div_pow, noiseBound]
    congr 1
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (fourth_nonneg u)]
  simp_rw [hh, integral_div]
  apply (div_le_div_of_nonneg_right integral_fourth (by positivity)).trans_eq
  field_simp

private theorem linearSq_in_measure :
    TendstoInMeasure productLaw (fun n (ω : Samples) => linearSum (ω n) ^ 2 / n) atTop
      (fun _ => 0) := by
  apply moment_to_measure (fun n u => linearSum u ^ 2 / n)
    (fun n => ((continuous_linearSum n).pow 2).div_const _) 1 1
  apply Eventually.of_forall
  intro n
  have hh (u : Sample n) : |linearSum u ^ 2 / n| ^ 1 = linearSum u ^ 2 / n := by
    rw [pow_one, abs_of_nonneg (by positivity)]
  simp_rw [hh, integral_div]
  exact div_le_div_of_nonneg_right (integral_linearSq n) (by positivity)

private def rowDeviation {n : ℕ} (u : Sample n) : ℝ :=
  (rowSq u - 2 * ((edgeCount n : ℝ) / 12)) / (n : ℝ) ^ 2

private theorem continuous_rowDeviation (n : ℕ) : Continuous (@rowDeviation n) := by
  exact ((continuous_rowSq n).sub continuous_const).div_const _

private theorem rowDeviation_in_measure :
    TendstoInMeasure productLaw (fun n (ω : Samples) => rowDeviation (ω n)) atTop (fun _ => 0) := by
  apply moment_to_measure (fun _ u => rowDeviation u) continuous_rowDeviation 2 12
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp_rw [sq_abs, rowDeviation, div_pow, integral_div]
  apply (div_le_div_of_nonneg_right (integral_row_deviation n hn) (by positivity)).trans_eq
  field_simp

private theorem nat_inv_tendsto : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem expectation_correction_limit :
    Tendsto (fun n : ℕ => 2 * ((edgeCount n : ℝ) / 12) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 12)) := by
  have he : (fun n : ℕ => 2 * ((edgeCount n : ℝ) / 12) / (n : ℝ) ^ 2) =ᶠ[atTop]
      (fun n => (1 - (n : ℝ)⁻¹) / 12) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      _ = (2 * (edgeCount n : ℝ)) / (12 * (n : ℝ) ^ 2) := by ring
      _ = _ := by rw [edgeCount_cast]; field_simp
  apply Tendsto.congr' he.symm
  simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub nat_inv_tendsto).div_const 12

private theorem scalar_error_tendsto {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ω : Samples)
    (hd : Tendsto (fun k => noiseBound (ω (s k)) / (s k)) atTop (𝓝 0))
    (hz : Tendsto (fun k => linearSum (ω (s k)) ^ 2 / (s k)) atTop (𝓝 0))
    (hr : Tendsto (fun k => rowDeviation (ω (s k))) atTop (𝓝 0)) :
    Tendsto (fun k => fluctuation (ω (s k)) - linearSum (ω (s k))) atTop (𝓝 0) := by
  have hinv := nat_inv_tendsto.comp hs
  have hn : ∀ᶠ k in atTop, 0 < s k := hs.eventually (eventually_gt_atTop 0)
  have hq : Tendsto (fun k => correction (ω (s k))) atTop (𝓝 (1 / 12)) := by
    have hh := (hr.add (expectation_correction_limit.comp hs)).sub hz
    simp only [zero_add, sub_zero, Function.comp_def] at hh
    apply Tendsto.congr' _ hh
    exact .of_forall fun k => by unfold rowDeviation correction; ring
  have hz' : Tendsto (fun k => linearSum (ω (s k)) / (s k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hz.mul hinv)
    have he (k : ℕ) : √((linearSum (ω (s k)) ^ 2 / (s k)) * (s k : ℝ)⁻¹) =
        |linearSum (ω (s k)) / (s k)| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      ring
    simpa only [zero_mul, Real.sqrt_zero, Function.comp_def, he] using hh
  have hq' : Tendsto (fun k => correction (ω (s k)) / (s k)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using hq.mul hinv
  have hgap : Tendsto (fun k => 1 / 2 + linearSum (ω (s k)) / (s k) -
      noiseBound (ω (s k)) / (s k)) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds.add hz').sub hd
  have hUpper := (hq.div hgap (by norm_num)).sub_const (1 / 6)
  have hLeft : Tendsto (fun k => 1 - 2 * (linearSum (ω (s k)) / (s k) +
      noiseBound (ω (s k)) / (s k))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((hz'.add hd).const_mul (2 : ℝ))
  have hDen : Tendsto (fun k => 1 + 4 * (correction (ω (s k)) / (s k))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hq'.const_mul (4 : ℝ))
  have hLower := ((hLeft.mul (hq.const_mul (2 : ℝ))).div hDen (by norm_num)).sub_const (1 / 6)
  have hb : ∀ᶠ k : ℕ in atTop, _ := hgap.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hb' := hn.and hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by convert hLower using 1; norm_num) (by convert hUpper using 1; norm_num)
  · filter_upwards [hb'] with k hk
    exact (spectral_bounds (ω (s k)) hk.1 hk.2).1
  · filter_upwards [hb'] with k hk
    exact (spectral_bounds (ω (s k)) hk.1 hk.2).2

private theorem error_in_measure :
    TendstoInMeasure productLaw
      (fun n (ω : Samples) => fluctuation (ω n) - linearSum (ω n)) atTop 0 := by
  apply (exists_seq_tendstoInMeasure_atTop_iff ?_).2
  · intro s hs
    obtain ⟨s₁, hs₁, h₁⟩ := (noise_in_measure.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨s₂, hs₂, h₂⟩ :=
      (linearSq_in_measure.comp (hs.comp hs₁).tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨s₃, hs₃, h₃⟩ :=
      (rowDeviation_in_measure.comp ((hs.comp hs₁).comp hs₂).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨s₁ ∘ s₂ ∘ s₃, hs₁.comp (hs₂.comp hs₃), ?_⟩
    filter_upwards [h₁, h₂, h₃] with ω hω₁ hω₂ hω₃
    exact scalar_error_tendsto (hs.comp (hs₁.comp (hs₂.comp hs₃))).tendsto_atTop ω
      (hω₁.comp (hs₂.comp hs₃).tendsto_atTop) (hω₂.comp hs₃.tendsto_atTop) hω₃
  · intro n
    exact ((measurable_fluctuation n).comp (measurable_pi_apply n) |>.sub
      ((continuous_linearSum n).measurable.comp (measurable_pi_apply n))).aestronglyMeasurable

private def scale (n : ℕ) : ℝ := 2 * √(edgeCount n : ℝ) / ((n : ℝ) * √(12 : ℝ))

private theorem scale_tendsto : Tendsto scale atTop (𝓝 (√(1 / 6 : ℝ))) := by
  have he : scale =ᶠ[atTop] fun n : ℕ => √((1 - (n : ℝ)⁻¹) / 6) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsq : scale n ^ 2 = (1 - (n : ℝ)⁻¹) / 6 := by
      unfold scale
      simp only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (edgeCount n)),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      have hc := edgeCount_cast n
      field_simp
      nlinarith
    rw [← hsq, Real.sqrt_sq (by unfold scale; positivity)]
  apply Tendsto.congr' he.symm
  have h : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) / 6) atTop (𝓝 (1 / 6)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub nat_inv_tendsto).div_const 6
  exact Real.continuous_sqrt.continuousAt.tendsto.comp h

private theorem scale_mul_normal (n : ℕ) (u : Sample n) :
    scale n * normalSum n u = linearSum u := by
  by_cases hm : edgeCount n = 0
  · have : IsEmpty (UpperPair n) := Fintype.card_eq_zero_iff.1 hm
    simp [scale, normalSum, linearSum, hm]
  have hm' : 0 < (edgeCount n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hr : 0 < √(12 : ℝ) := by positivity
  have hr' : 0 < √(edgeCount n : ℝ) := Real.sqrt_pos.2 hm'
  have hn : n ≠ 0 := by
    intro h
    subst n
    have hc := edgeCount_cast 0
    norm_num at hc
    exact hm (by exact_mod_cast hc)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold scale normalSum linearSum standard
  rw [← Finset.mul_sum]
  field_simp

private theorem normal_distribution :
    TendstoInDistribution (fun n (ω : Samples) => normalSum n (ω n)) atTop id
      (fun _ => productLaw) (gaussianReal 0 1) := by
  refine ⟨fun n => ((measurable_normalSum n).comp (measurable_pi_apply n)).aemeasurable,
    measurable_id.aemeasurable, ?_⟩
  have he (n : ℕ) : productLaw.map (fun ω : Samples => normalSum n (ω n)) =
      (law n).map (normalSum n) := by
    change productLaw.map (normalSum n ∘ Function.eval n) = _
    rw [← Measure.map_map (measurable_normalSum n) (measurable_pi_apply n), eval_law]
  have hseq (n : ℕ) :
      (⟨productLaw.map (fun ω : Samples => normalSum n (ω n)),
          Measure.isProbabilityMeasure_map
            ((measurable_normalSum n).comp (measurable_pi_apply n)).aemeasurable⟩ :
        ProbabilityMeasure ℝ) = normalLaw n :=
    ProbabilityMeasure.toMeasure_injective (he n)
  have hlim :
      (⟨(gaussianReal 0 1).map id, Measure.isProbabilityMeasure_map measurable_id.aemeasurable⟩ :
        ProbabilityMeasure ℝ) = standardGaussian :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [hseq, hlim] using (show Tendsto normalLaw atTop (𝓝 standardGaussian) from
    normalLaw_tendsto edgeCount_tendsto)

private theorem scaled_distribution :
    TendstoInDistribution (fun n (ω : Samples) => linearSum (ω n)) atTop
      (fun x : ℝ => √(1 / 6 : ℝ) * x) (fun _ => productLaw) (gaussianReal 0 1) := by
  have hc : TendstoInMeasure productLaw (fun n (_ : Samples) => scale n) atTop
      (fun _ => √(1 / 6 : ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    exact ae_of_all _ fun _ => scale_tendsto
  simpa only [scale_mul_normal, id_eq] using
    normal_distribution.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun w : ℝ × ℝ => w.2 * w.1) (by fun_prop) hc (fun _ => aemeasurable_const)

private theorem fluctuation_distribution :
    TendstoInDistribution (fun n (ω : Samples) => fluctuation (ω n)) atTop
      (fun x : ℝ => √(1 / 6 : ℝ) * x) (fun _ => productLaw) (gaussianReal 0 1) :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ _ scaled_distribution error_in_measure
    (fun n => ((measurable_fluctuation n).comp (measurable_pi_apply n)).aemeasurable)

private def targetVariance : ℝ≥0 := 1 / 6

private theorem scaled_gaussian :
    (gaussianReal 0 1).map (fun x : ℝ => √(1 / 6 : ℝ) * x) =
      gaussianReal 0 targetVariance := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  norm_num [targetVariance, Real.sq_sqrt]

private theorem target_pdf (x : ℝ) :
    gaussianPDFReal 0 targetVariance x = √(3 / Real.pi) * Real.exp (-3 * x ^ 2) := by
  have hπ := Real.pi_pos
  have hv : (targetVariance : ℝ) = 1 / 6 := by norm_num [targetVariance]
  unfold gaussianPDFReal
  rw [hv, sub_zero]
  have hnorm : (√(2 * Real.pi * (1 / 6)))⁻¹ = √(3 / Real.pi) := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
    norm_num
  rw [hnorm]
  congr 2
  ring

private theorem target_cdf (x : ℝ) :
    (gaussianReal 0 targetVariance (Set.Iic x)).toReal = gaussianCDF x := by
  rw [gaussianReal_apply_eq_integral 0 (by norm_num [targetVariance]), ENNReal.toReal_ofReal]
  · unfold gaussianCDF
    simp_rw [target_pdf]
  · exact integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _

private theorem sample_cdf (n : ℕ) (x : ℝ) :
    ((productLaw.map (fun ω : Samples => fluctuation (ω n))) (Set.Iic x)).toReal =
      centeredCDF n x := by
  have he : productLaw.map (fun ω : Samples => fluctuation (ω n)) = (law n).map fluctuation := by
    change productLaw.map (fluctuation ∘ Function.eval n) = _
    rw [← Measure.map_map (measurable_fluctuation n) (measurable_pi_apply n), eval_law]
  rw [he, Measure.map_apply (measurable_fluctuation n) measurableSet_Iic, law_eq,
    Measure.restrict_apply ((measurable_fluctuation n) measurableSet_Iic)]
  unfold centeredCDF
  rw [Set.inter_comm]
  rfl

private theorem cdf_tendsto (x : ℝ) :
    Tendsto (fun n => centeredCDF n x) atTop (𝓝 (gaussianCDF x)) := by
  let μ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 targetVariance, inferInstance⟩
  let μs (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨productLaw.map (fun ω : Samples => fluctuation (ω n)),
      Measure.isProbabilityMeasure_map (fluctuation_distribution.forall_aemeasurable n)⟩
  have hlim :
      (⟨(gaussianReal 0 1).map (fun x : ℝ => √(1 / 6 : ℝ) * x),
        Measure.isProbabilityMeasure_map fluctuation_distribution.aemeasurable_limit⟩ :
        ProbabilityMeasure ℝ) = μ :=
    ProbabilityMeasure.toMeasure_injective scaled_gaussian
  have h : Tendsto μs atTop (𝓝 μ) := by
    simpa only [μs, hlim] using fluctuation_distribution.tendsto
  have : NullSingletonClass ((μ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    nullSingletonClass_gaussianReal (by norm_num [targetVariance])
  have hb : (μ : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic]
    exact measure_singleton x
  have hc := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hb
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure ℝ) (Set.Iic x))).tendsto.comp hc
  change Tendsto
    (fun n => ((productLaw.map (fun ω : Samples => fluctuation (ω n))) (Set.Iic x)).toReal)
    atTop (𝓝 ((gaussianReal 0 targetVariance) (Set.Iic x)).toReal) at ht
  simpa only [sample_cdf, target_cdf] using ht

end
end OMA.MO290645

theorem OMA.solution : type_of% @OMA.S_mo_290645.main := by
  exact OMA.MO290645.cdf_tendsto
