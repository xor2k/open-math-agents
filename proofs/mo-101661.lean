import OMAStatements.S_mo_101661

open OMA.S_mo_101661
open Filter Set

set_option maxHeartbeats 1000000 in
lemma mo101661_tangent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {μ : ℝ}
    (hf : Differentiable ℝ f) (hc : StrongConvexOn univ μ f) (u v : E) :
    inner ℝ (gradient f u) (v - u) ≤ f v - f u - μ / 2 * ‖v - u‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t => f (u + t • (v - u))
  let Q : ℝ := μ / 2 * ‖v - u‖ ^ 2
  have hφ : HasDerivAt φ (inner ℝ (gradient f u) (v - u)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => u + t • (v - u)) (v - u) 0 := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (v - u)).const_add u)
    have hf' : HasFDerivAt f (fderiv ℝ f u) (u + (0 : ℝ) • (v - u)) := by
      simpa only [zero_smul, add_zero] using (hf u).hasFDerivAt
    rw [inner_gradient_left]
    exact hf'.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ => (φ t - f u) / t) (nhdsWithin 0 (Ioi 0))
      (nhds (inner ℝ (gradient f u) (v - u))) := by
    have hz : φ 0 = f u := by simp [φ]
    simpa only [zero_add, hz, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hφ.tendsto_slope_zero_right
  have hlim : Tendsto (fun t : ℝ => f v - f u - (1 - t) * Q) (nhdsWithin 0 (Ioi 0))
      (nhds (f v - f u - Q)) := by
    have hcont : Continuous (fun t : ℝ => f v - f u - (1 - t) * Q) := by
      fun_prop
    have h0 : Tendsto (fun t : ℝ => f v - f u - (1 - t) * Q) (nhds 0)
        (nhds (f v - f u - (1 - 0) * Q)) :=
      hcont.continuousAt
    simpa only [sub_zero, one_mul] using
      h0.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine le_of_tendsto_of_tendsto hslope hlim ?_
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t :=
    self_mem_nhdsWithin
  have hupper : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  filter_upwards [hpos, hupper] with t ht ht₁
  have hvec : (1 - t) • u + t • v = u + t • (v - u) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  have hab : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hsegment := hc.2 (mem_univ u) (mem_univ v) ha ht.le hab
  have hsegment' : φ t ≤ (1 - t) * f u + t * f v - (1 - t) * t * Q := by
    simp only [hvec, smul_eq_mul, norm_sub_rev u v] at hsegment
    change φ t ≤ _ at hsegment
    dsimp only [Q]
    convert hsegment using 1 <;> ring
  apply (div_le_iff₀ ht).2
  calc
    φ t - f u ≤ ((1 - t) * f u + t * f v - (1 - t) * t * Q) - f u :=
      sub_le_sub_right hsegment' _
    _ = (f v - f u - (1 - t) * Q) * t := by ring

lemma mo101661_weighted {V D : ℝ → ℝ} {μ T B : ℝ}
    (hT : 0 < T) (hV : ∀ t, 0 < t → HasDerivAt V (D t) t)
    (hD : ∀ t, T ≤ t → t * D t ≤ μ * (B - V t)) :
    ∀ t, T ≤ t → t ^ μ * (V t - B) ≤ T ^ μ * (V T - B) := by
  let W : ℝ → ℝ := fun t => t ^ μ * (V t - B)
  have hW (t : ℝ) (ht : T ≤ t) :
      HasDerivAt W (t ^ (μ - 1) * (t * D t + μ * (V t - B))) t := by
    have ht₀ : 0 < t := hT.trans_le ht
    have hpow : t ^ μ = t ^ (μ - 1) * t := by
      calc
        t ^ μ = t ^ (μ - 1 + 1) := by rw [sub_add_cancel]
        _ = t ^ (μ - 1) * t ^ (1 : ℝ) := Real.rpow_add ht₀ _ _
        _ = t ^ (μ - 1) * t := by rw [Real.rpow_one]
    have hp : HasDerivAt (fun r : ℝ => r ^ μ) (μ * t ^ (μ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht₀.ne')
    have heq : t ^ (μ - 1) * (t * D t + μ * (V t - B)) =
        (μ * t ^ (μ - 1)) * (V t - B) + t ^ μ * D t := by
      rw [hpow]
      ring
    rw [heq]
    exact hp.mul ((hV t ht₀).sub_const B)
  have ha : AntitoneOn W (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T) ?_ ?_ ?_
    · intro t ht
      exact (hW t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hW t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : T ≤ t := interior_subset ht
      rw [(hW t ht').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hT.trans_le ht').le _)
      nlinarith only [hD t ht']
  intro t ht
  have hTT : T ∈ Ici T := by simp
  exact ha hTT (show t ∈ Ici T from ht) ht

lemma mo101661_penalty {E : Type*} [TopologicalSpace E]
    {f g : E → ℝ} {p : E} {K : Set E} {L ε : ℝ}
    (hK : IsCompact K) (hf : Continuous f) (hg : Continuous g)
    (hmin : ∀ y, g p ≤ g y)
    (hselect : ∀ y, (∀ w, g y ≤ g w) → f p ≤ f y)
    (hL : ∀ y, L ≤ f y) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t, T ≤ t → ∀ y ∈ K,
      f p - ε ≤ f y + t * (g y - g p) := by
  classical
  let S : Set E := K ∩ {y | f y ≤ f p - ε}
  have hS : IsCompact S := hK.inter_right (isClosed_le hf continuous_const)
  by_cases hne : S.Nonempty
  · obtain ⟨z, hz, hgz⟩ := hS.exists_isMinOn hne hg.continuousOn
    have hz' : f z ≤ f p - ε := hz.2
    have hgap : 0 < g z - g p := by
      apply sub_pos.mpr
      by_contra! hle
      have h := hselect z (fun w => hle.trans (hmin w))
      linarith only [hz', h, hε]
    let T : ℝ := max 1 ((f p - ε - L) / (g z - g p))
    have hT : 1 ≤ T := le_max_left _ _
    refine ⟨T, hT, ?_⟩
    intro t ht y hy
    have ht₀ : 0 ≤ t := zero_le_one.trans (hT.trans ht)
    by_cases hy' : f y ≤ f p - ε
    · have hgy : g z ≤ g y := isMinOn_iff.mp hgz y (show y ∈ S from ⟨hy, hy'⟩)
      have hle : (f p - ε - L) / (g z - g p) ≤ T := le_max_right _ _
      have htime : f p - ε - L ≤ t * (g z - g p) :=
        (div_le_iff₀ hgap).1 (hle.trans ht)
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hgy (g p)) ht₀
      linarith only [htime, hm, hL y]
    · have hm := mul_nonneg ht₀ (sub_nonneg.mpr (hmin y))
      linarith only [lt_of_not_ge hy', hm]
  · refine ⟨1, le_rfl, ?_⟩
    intro t ht y hy
    have hy' : f p - ε < f y :=
      lt_of_not_ge (fun h => hne ⟨y, ⟨hy, h⟩⟩)
    have hm := mul_nonneg (zero_le_one.trans ht) (sub_nonneg.mpr (hmin y))
    linarith only [hy', hm]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_101661.main := by
  intro n f g μ x xs hμ hf hg hfc hgc hmin hselect hx
  have hfs := mo101661_tangent hf hfc
  have hgs (u v : EuclideanSpace ℝ (Fin n)) :
      inner ℝ (gradient g u) (v - u) ≤ g v - g u := by
    have hc : StrongConvexOn univ 0 g := strongConvexOn_zero.mpr hgc
    simpa only [zero_div, zero_mul, sub_zero] using mo101661_tangent hg hc u v
  let V : ℝ → ℝ := fun t => ‖x t - xs‖ ^ 2 / 2
  let D : ℝ → ℝ := fun t =>
    (1 / t) * inner ℝ (gradient f (x t)) (xs - x t) +
      inner ℝ (gradient g (x t)) (xs - x t)
  have hV (t : ℝ) (ht : 0 < t) : HasDerivAt V (D t) t := by
    have hd : HasDerivAt V
        (2 * inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) / 2) t :=
      ((hx t ht).sub_const xs).norm_sq.div_const 2
    have hi (y : EuclideanSpace ℝ (Fin n)) :
        inner ℝ (x t - xs) y = -inner ℝ y (xs - x t) := by
      rw [real_inner_comm y (x t - xs)]
      simp only [inner_sub_right]
      ring
    have heq :
        2 * inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) / 2 =
          D t := by
      dsimp only [D]
      rw [inner_sub_right, inner_neg_right, real_inner_smul_right,
        hi (gradient f (x t)), hi (gradient g (x t))]
      ring
    rwa [heq] at hd
  have hD (t : ℝ) (ht : 0 < t) :
      t * D t ≤ f xs - f (x t) - t * (g (x t) - g xs) - μ * V t := by
    have hf' := hfs (x t) xs
    rw [norm_sub_rev xs (x t)] at hf'
    have hg' := mul_le_mul_of_nonneg_left (hgs (x t) xs) ht.le
    calc
      t * D t = inner ℝ (gradient f (x t)) (xs - x t) +
          t * inner ℝ (gradient g (x t)) (xs - x t) := by
        dsimp only [D]
        field_simp [ht.ne'] <;> ring
      _ ≤ _ := by
        dsimp only [V]
        nlinarith only [hf', hg']
  let c : ℝ := ‖gradient f xs‖
  let L : ℝ := f xs - c ^ 2 / (2 * μ)
  have hL (y : EuclideanSpace ℝ (Fin n)) : L ≤ f y := by
    have hf' := hfs xs y
    have hi : -(c * ‖y - xs‖) ≤ inner ℝ (gradient f xs) (y - xs) :=
      (abs_le.mp (abs_real_inner_le_norm (gradient f xs) (y - xs))).1
    have hquad : 0 ≤ μ / 2 * ‖y - xs‖ ^ 2 - c * ‖y - xs‖ + c ^ 2 / (2 * μ) := by
      calc
        0 ≤ (μ * ‖y - xs‖ - c) ^ 2 / (2 * μ) :=
          div_nonneg (sq_nonneg _) (by positivity)
        _ = _ := by field_simp [hμ.ne'] <;> ring
    dsimp only [L]
    nlinarith only [hf', hi, hquad]
  let B : ℝ := max (V 1) ((f xs - L) / μ)
  have hB : f xs - L ≤ μ * B := by
    rw [mul_comm μ B]
    exact (div_le_iff₀ hμ).1 (le_max_right _ _)
  have hbounded (t : ℝ) (ht : 1 ≤ t) : V t ≤ B := by
    have hw := mo101661_weighted (μ := μ) (T := 1) (B := B) zero_lt_one hV (by
      intro r hr
      have hr₀ : 0 < r := zero_lt_one.trans_le hr
      have hp := mul_nonneg hr₀.le (sub_nonneg.mpr (hmin (x r)))
      nlinarith only [hD r hr₀, hp, hL (x r), hB])
    have hw₀ : t ^ μ * (V t - B) ≤ 0 := by
      refine (hw t ht).trans ?_
      rw [Real.one_rpow, one_mul]
      exact sub_nonpos.mpr (le_max_left _ _)
    by_contra! hbad
    exact (not_lt_of_ge hw₀)
      (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) μ) (sub_pos.mpr hbad))
  let K := Metric.closedBall xs (B + 1)
  have hK : IsCompact K := isCompact_closedBall xs (B + 1)
  have hmem (t : ℝ) (ht : 1 ≤ t) : x t ∈ K := by
    change dist (x t) xs ≤ B + 1
    rw [dist_eq_norm]
    have hb : ‖x t - xs‖ ^ 2 / 2 ≤ B := hbounded t ht
    nlinarith only [hb, sq_nonneg (‖x t - xs‖ - 1)]
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  let b : ℝ := ε ^ 2 / 4
  have hb : 0 < b := by
    dsimp only [b]
    positivity
  obtain ⟨T, hT, hpen⟩ :=
    mo101661_penalty hK hf.continuous hg.continuous hmin hselect hL (mul_pos hμ hb)
  have hw := mo101661_weighted (μ := μ) (B := b) (zero_lt_one.trans_le hT) hV (by
    intro t ht
    have ht₁ := hT.trans ht
    have hp := hpen t ht (x t) (hmem t ht₁)
    nlinarith only [hD t (zero_lt_one.trans_le ht₁), hp])
  let C : ℝ := T ^ μ * (V T - b)
  have he : ∀ᶠ t : ℝ in atTop, C / b < t ^ μ :=
    (tendsto_rpow_atTop hμ).eventually (eventually_gt_atTop (C / b))
  obtain ⟨S, hS⟩ := eventually_atTop.1 he
  refine ⟨max T S, ?_⟩
  intro t ht
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htS : S ≤ t := (le_max_right _ _).trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le (hT.trans htT)
  have hc : C < t ^ μ * b := (div_lt_iff₀ hb).1 (hS t htS)
  have hw' : t ^ μ * (V t - b) ≤ C := hw t htT
  have hv : V t < 2 * b := by
    by_contra! hbad
    have hsub : b ≤ V t - b := by linarith only [hbad]
    have hmul : t ^ μ * b ≤ t ^ μ * (V t - b) :=
      mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg ht₀.le μ)
    exact (not_lt_of_ge hmul) (hw'.trans_lt hc)
  rw [dist_eq_norm]
  by_contra! hbad
  have hm := mul_nonneg (sub_nonneg.mpr hbad) (by positivity : 0 ≤ ‖x t - xs‖ + ε)
  have hv' : ‖x t - xs‖ ^ 2 / 2 < 2 * (ε ^ 2 / 4) := hv
  nlinarith only [hm, hv']
