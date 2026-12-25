import OMAStatements.S_mo_240373

open OMA.S_mo_240373

theorem OMA.aux_240373 (c d : ℝ) (h : ∀ T : ℝ, 1 ≤ T → 2 * T * |d| ≤ c) : d = 0 := by
  by_contra hd
  have hdpos : 0 < |d| := abs_pos.2 hd
  have hd0 : |d| ≠ 0 := hdpos.ne'
  have hk := h (|c| / |d| + 1) (by have := div_nonneg (abs_nonneg c) hdpos.le; linarith)
  have e1 : |c| / |d| * |d| = |c| := by field_simp
  have he : 2 * (|c| / |d| + 1) * |d| = 2 * |c| + 2 * |d| := by linear_combination 2 * e1
  rw [he] at hk
  have := le_abs_self c
  linarith [abs_nonneg c]

theorem OMA.scalar_240373 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E → ℝ)
    (hl : ∀ p q : E, |g p - g q| ≤ ‖p - q‖)
    (hlift : ∀ (p : E) (t : ℝ), ∃ q, g q = g p + t ∧ ‖q - p‖ = |t|) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x, g x = g 0 + inner ℝ u x := by
  obtain ⟨u, hu1, hu2⟩ := hlift 0 1
  rw [sub_zero, abs_one] at hu2
  have hnTu : ∀ T : ℝ, 1 ≤ T → ‖T • u‖ = T := by
    intro T hT
    rw [norm_smul, hu2, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_one]
  have hpos : ∀ T : ℝ, 1 ≤ T → g (T • u) = g 0 + T := by
    intro T hT
    obtain ⟨q, hq1, hq2⟩ := hlift u (T - 1)
    rw [abs_of_nonneg (by linarith)] at hq2
    have hgq : g q = g 0 + T := by rw [hq1, hu1]; ring
    have h1 : T ≤ ‖q‖ := by
      have h := hl q 0
      have e : g q - g 0 = T := by rw [hgq]; ring
      rw [e, sub_zero, abs_of_nonneg (by linarith)] at h
      exact h
    have h3 : ‖q‖ ≤ T := by
      have h := norm_add_le (q - u) u
      rw [sub_add_cancel, hq2, hu2] at h
      linarith
    have hqn : ‖q‖ = T := le_antisymm h3 h1
    have hin : inner ℝ q u = T := by
      have h := norm_sub_sq_real q u
      rw [hq2, hqn, hu2] at h
      nlinarith
    have hz : ‖q - T • u‖ ^ 2 = 0 := by
      have h := norm_sub_sq_real q (T • u)
      rw [real_inner_smul_right, hnTu T hT, hqn, hin] at h
      rw [h]; ring
    have h0 : ‖q - T • u‖ = 0 := (pow_eq_zero_iff (by norm_num)).1 hz
    have hq : q = T • u := sub_eq_zero.1 (norm_eq_zero.1 h0)
    rw [← hq, hgq]
  have hneg : ∀ T : ℝ, 1 ≤ T → g (-(T • u)) = g 0 - T := by
    intro T hT
    obtain ⟨q, hq1, hq2⟩ := hlift 0 (-T)
    rw [sub_zero, abs_neg, abs_of_nonneg (by linarith)] at hq2
    have hl2 := hl (T • u) q
    have e : g (T • u) - g q = 2 * T := by rw [hpos T hT, hq1]; ring
    rw [e, abs_of_nonneg (by linarith)] at hl2
    have hsq : (2 * T) ^ 2 ≤ ‖T • u - q‖ ^ 2 := pow_le_pow_left₀ (by linarith) hl2 2
    have h := norm_sub_sq_real (T • u) q
    rw [hnTu T hT, hq2] at h
    have h2 := norm_add_sq_real q (T • u)
    rw [hnTu T hT, hq2] at h2
    have hc := real_inner_comm q (T • u)
    have hz : ‖q + T • u‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have h0 : ‖q + T • u‖ = 0 := (pow_eq_zero_iff (by norm_num)).1 hz
    have hq : q = -(T • u) := eq_neg_of_add_eq_zero_left (norm_eq_zero.1 h0)
    rw [← hq, hq1]; ring
  refine ⟨u, hu2, fun x => ?_⟩
  have key : ∀ T : ℝ, 1 ≤ T →
      2 * T * |inner ℝ u x - (g x - g 0)| ≤ ‖x‖ ^ 2 - (g x - g 0) ^ 2 := by
    intro T hT
    have e1 := abs_le.1 (hl x (T • u))
    rw [hpos T hT] at e1
    have e2 := abs_le.1 (hl x (-(T • u)))
    rw [hneg T hT, sub_neg_eq_add] at e2
    have s1 : (g x - (g 0 + T)) ^ 2 ≤ ‖x - T • u‖ ^ 2 := sq_le_sq' e1.1 e1.2
    have s2 : (g x - (g 0 - T)) ^ 2 ≤ ‖x + T • u‖ ^ 2 := sq_le_sq' e2.1 e2.2
    have n1 := norm_sub_sq_real x (T • u)
    have n2 := norm_add_sq_real x (T • u)
    rw [real_inner_smul_right, hnTu T hT, real_inner_comm u x] at n1 n2
    rw [n1] at s1
    rw [n2] at s2
    rcases le_total 0 (inner ℝ u x - (g x - g 0)) with hd | hd
    · rw [abs_of_nonneg hd]; nlinarith
    · rw [abs_of_nonpos hd]; nlinarith
  have hd0 := OMA.aux_240373 _ _ key
  linarith

theorem OMA.zero_of_unit_240373 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v : F)
    (h : ∀ w : F, ‖w‖ = 1 → inner ℝ w v = 0) : v = 0 := by
  by_contra hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h2 := h _ h1
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  have h3 : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [h3] at h2
  exact hn h2

theorem OMA.lip_240373 {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (hf : Submetry f) :
    ∀ p q : E, dist (f p) (f q) ≤ dist p q := by
  intro p q
  have hq : f q ∈ f '' Metric.closedBall p (dist p q) :=
    ⟨q, Metric.mem_closedBall.2 (le_of_eq (dist_comm q p)), rfl⟩
  rw [hf p (dist p q)] at hq
  rw [dist_comm (f p) (f q)]
  exact Metric.mem_closedBall.1 hq

theorem OMA.linear_240373 {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (hf : Submetry f) :
    ∃ L : E →ₗ[ℝ] F, (∀ x, f x = f 0 + L x) ∧
      ∀ y : F, ∃ x : E, L x = y ∧ ∀ z : E, inner ℝ x z = inner ℝ y (L z) := by
  have hlip := OMA.lip_240373 f hf
  have hlift : ∀ (p : E) (y : F), ∃ q, f q = y ∧ dist q p = dist y (f p) := by
    intro p y
    have hy : y ∈ Metric.closedBall (f p) (dist y (f p)) := Metric.mem_closedBall.2 le_rfl
    rw [← hf p (dist y (f p))] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨q, rfl, le_antisymm (Metric.mem_closedBall.1 hq) (hlip q p)⟩
  have hw : ∀ w : F, ‖w‖ = 1 →
      ∃ u : E, ‖u‖ = 1 ∧ ∀ x, inner ℝ w (f x) = inner ℝ w (f 0) + inner ℝ u x := by
    intro w hw1
    refine OMA.scalar_240373 (fun x => inner ℝ w (f x)) ?_ ?_
    · intro p q
      show |inner ℝ w (f p) - inner ℝ w (f q)| ≤ ‖p - q‖
      rw [← inner_sub_right]
      calc |inner ℝ w (f p - f q)| ≤ ‖w‖ * ‖f p - f q‖ := abs_real_inner_le_norm _ _
        _ = dist (f p) (f q) := by rw [hw1, one_mul, dist_eq_norm]
        _ ≤ dist p q := hlip p q
        _ = ‖p - q‖ := dist_eq_norm p q
    · intro p t
      obtain ⟨q, hq1, hq2⟩ := hlift p (f p + t • w)
      refine ⟨q, ?_, ?_⟩
      · show inner ℝ w (f q) = inner ℝ w (f p) + t
        rw [hq1, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw1]
        ring
      · have e : f p + t • w - f p = t • w := by abel
        rw [← dist_eq_norm, hq2, dist_eq_norm, e, norm_smul, hw1, mul_one, Real.norm_eq_abs]
  have hadd : ∀ x y : E, f (x + y) - f 0 = (f x - f 0) + (f y - f 0) := by
    intro x y
    rw [← sub_eq_zero]
    apply OMA.zero_of_unit_240373
    intro w hw1
    obtain ⟨u, -, hu⟩ := hw w hw1
    have e1 := hu (x + y)
    have e2 := hu x
    have e3 := hu y
    have e4 : inner ℝ u (x + y) = inner ℝ u x + inner ℝ u y := inner_add_right _ _ _
    simp only [inner_sub_right, inner_add_right]
    linear_combination e1 - e2 - e3 + e4
  have hsmul : ∀ (c : ℝ) (x : E), f (c • x) - f 0 = c • (f x - f 0) := by
    intro c x
    rw [← sub_eq_zero]
    apply OMA.zero_of_unit_240373
    intro w hw1
    obtain ⟨u, -, hu⟩ := hw w hw1
    have e1 := hu (c • x)
    have e2 := hu x
    have e4 : inner ℝ u (c • x) = c * inner ℝ u x := real_inner_smul_right _ _ _
    simp only [inner_sub_right, real_inner_smul_right]
    linear_combination e1 - c * e2 + e4
  refine ⟨{ toFun := fun x => f x - f 0
            map_add' := hadd
            map_smul' := fun c x => hsmul c x }, ?_, ?_⟩
  · intro x
    show f x = f 0 + (f x - f 0)
    abel
  · intro y
    by_cases hy : y = 0
    · refine ⟨0, ?_, ?_⟩
      · show f 0 - f 0 = y
        rw [hy, sub_self]
      · intro z
        rw [hy, inner_zero_left, inner_zero_left]
    · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      have hw1 : ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      obtain ⟨u, hu1, hu⟩ := hw _ hw1
      have hadj : ∀ z, inner ℝ ((‖y‖⁻¹ : ℝ) • y) (f z - f 0) = inner ℝ u z := by
        intro z
        rw [inner_sub_right, hu z]
        ring
      have hLu : f u - f 0 = (‖y‖⁻¹ : ℝ) • y := by
        have h1 := norm_sub_sq_real (f u - f 0) ((‖y‖⁻¹ : ℝ) • y)
        have h2 := hadj u
        rw [real_inner_self_eq_norm_sq, hu1] at h2
        have h3 : ‖f u - f 0‖ ≤ 1 := by
          have h := hlip u 0
          rw [dist_eq_norm, dist_eq_norm, sub_zero, hu1] at h
          exact h
        have h4 := real_inner_comm (f u - f 0) ((‖y‖⁻¹ : ℝ) • y)
        rw [hw1] at h1
        have h5 : ‖f u - f 0 - (‖y‖⁻¹ : ℝ) • y‖ ^ 2 ≤ 0 := by
          nlinarith [norm_nonneg (f u - f 0), mul_nonneg (sub_nonneg.2 h3)
            (add_nonneg zero_le_one (norm_nonneg (f u - f 0)))]
        have h6 : ‖f u - f 0 - (‖y‖⁻¹ : ℝ) • y‖ = 0 :=
          (pow_eq_zero_iff (by norm_num)).1 (le_antisymm h5 (sq_nonneg _))
        exact sub_eq_zero.1 (norm_eq_zero.1 h6)
      refine ⟨‖y‖ • u, ?_, ?_⟩
      · show f (‖y‖ • u) - f 0 = y
        rw [hsmul, hLu, smul_smul, mul_inv_cancel₀ hn, one_smul]
      · intro z
        show inner ℝ (‖y‖ • u) z = inner ℝ y (f z - f 0)
        rw [real_inner_smul_left, ← hadj z, real_inner_smul_left, ← mul_assoc,
          mul_inv_cancel₀ hn, one_mul]

theorem OMA.bundle_240373 {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F)
    (hlip : ∀ p q : E, dist (f p) (f q) ≤ dist p q)
    (L : E →ₗ[ℝ] F) (hL1 : ∀ x, f x = f 0 + L x)
    (hL2 : ∀ y : F, ∃ x : E, L x = y ∧ ∀ z : E, inner ℝ x z = inner ℝ y (L z)) :
    IsHomeomorphicTrivialFiberBundle (f ⁻¹' {f 0}) f := by
  choose s hs1 hs2 using hL2
  have hLf : ∀ x, L x = f x - f 0 := by
    intro x
    have h := hL1 x
    rw [h]
    abel
  have hsub : ∀ y y2 : F, s y - s y2 = s (y - y2) := by
    intro y y2
    have h : ∀ z : E, inner ℝ (s y - s y2 - s (y - y2)) z = 0 := by
      intro z
      rw [inner_sub_left, inner_sub_left, hs2, hs2, hs2, inner_sub_left]
      ring
    have h0 := h (s y - s y2 - s (y - y2))
    rw [real_inner_self_eq_norm_sq] at h0
    have h1 : ‖s y - s y2 - s (y - y2)‖ = 0 := (pow_eq_zero_iff (by norm_num)).1 h0
    exact sub_eq_zero.1 (norm_eq_zero.1 h1)
  have hsn : ∀ y : F, ‖s y‖ = ‖y‖ := by
    intro y
    have h := hs2 y (s y)
    rw [hs1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hsd : ∀ y y2 : F, dist (s y) (s y2) = dist y y2 := by
    intro y y2
    rw [dist_eq_norm, hsub, hsn, dist_eq_norm]
  have hsc : Continuous s :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using (hsd x y).le)).continuous
  have hfc : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using hlip x y)).continuous
  have hmem : ∀ x : E, x - s (f x - f 0) ∈ f ⁻¹' {f 0} := by
    intro x
    show f (x - s (f x - f 0)) = f 0
    rw [hL1 (x - s (f x - f 0)), map_sub, hs1, hLf x, sub_self, add_zero]
  refine ⟨{ toFun := fun x => (f x, ⟨x - s (f x - f 0), hmem x⟩)
            invFun := fun p => s (p.1 - f 0) + p.2.1
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => rfl⟩
  · intro x
    show s (f x - f 0) + (x - s (f x - f 0)) = x
    abel
  · rintro ⟨y, k, hk⟩
    have hk2 : f k = f 0 := hk
    have hk0 : L k = 0 := by rw [hLf k, hk2, sub_self]
    have h1 : f (s (y - f 0) + k) = y := by
      rw [hL1 (s (y - f 0) + k), map_add, hs1, hk0]
      abel
    have h2 : s (y - f 0) + k - s (f (s (y - f 0) + k) - f 0) = k := by
      rw [h1]
      abel
    exact Prod.ext h1 (Subtype.ext h2)
  · exact hfc.prodMk (Continuous.subtype_mk
      (continuous_id.sub (hsc.comp (hfc.sub continuous_const))) hmem)
  · exact (hsc.comp (continuous_fst.sub continuous_const)).add
      (continuous_subtype_val.comp continuous_snd)

theorem OMA.angle_240373 {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F)
    (L : E →ₗ[ℝ] F) (hL1 : ∀ x, f x = f 0 + L x)
    (hL2 : ∀ y : F, ∃ x : E, L x = y ∧ ∀ z : E, inner ℝ x z = inner ℝ y (L z))
    (p q : E) (hpq : p ≠ q) :
    dist (f p) (f q) = dist p q * Real.sin (sInf
      ((fun x => InnerProductGeometry.angle (q - p) (x - p)) '' (f ⁻¹' {f p}))) := by
  obtain ⟨x0, hx1, hx2⟩ := hL2 (L (q - p))
  have hLf : ∀ x, L x = f x - f 0 := by
    intro x
    have h := hL1 x
    rw [h]
    abel
  have hv : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hpq))
  have hvpos : 0 < ‖q - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  have hLk : L (q - p - x0) = 0 := by rw [map_sub, hx1, sub_self]
  have horth : inner ℝ x0 (q - p - x0) = 0 := by rw [hx2, hLk, inner_zero_right]
  have hx0n : ‖x0‖ = ‖L (q - p)‖ := by
    have h := hx2 x0
    rw [hx1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hdec : x0 + (q - p - x0) = q - p := by abel
  have hpyth : ‖q - p‖ ^ 2 = ‖x0‖ ^ 2 + ‖q - p - x0‖ ^ 2 := by
    have h := norm_add_sq_real x0 (q - p - x0)
    rw [hdec, horth] at h
    linarith
  have hdist : dist (f p) (f q) = ‖x0‖ := by
    have e : f q - f p = L (q - p) := by rw [map_sub, hLf q, hLf p]; abel
    rw [dist_comm, dist_eq_norm, e, hx0n]
  have hin0 : inner ℝ (q - p) (q - p - x0) = ‖q - p - x0‖ ^ 2 := by
    have e : inner ℝ (q - p) (q - p - x0) =
        inner ℝ x0 (q - p - x0) + inner ℝ (q - p - x0) (q - p - x0) := by
      rw [← inner_add_left, hdec]
    rw [e, horth, zero_add, real_inner_self_eq_norm_sq]
  have hleast : IsLeast ((fun x => InnerProductGeometry.angle (q - p) (x - p)) '' (f ⁻¹' {f p}))
      (Real.arccos (‖q - p - x0‖ / ‖q - p‖)) := by
    constructor
    · refine ⟨p + (q - p - x0), ?_, ?_⟩
      · show f (p + (q - p - x0)) = f p
        rw [hL1 (p + (q - p - x0)), hL1 p, map_add, hLk, add_zero]
      · have e : p + (q - p - x0) - p = q - p - x0 := by abel
        show InnerProductGeometry.angle (q - p) (p + (q - p - x0) - p) =
          Real.arccos (‖q - p - x0‖ / ‖q - p‖)
        rw [e]
        unfold InnerProductGeometry.angle
        rw [hin0]
        by_cases hk : ‖q - p - x0‖ = 0
        · rw [hk]
          simp
        · have e2 : ‖q - p - x0‖ ^ 2 / (‖q - p‖ * ‖q - p - x0‖) = ‖q - p - x0‖ / ‖q - p‖ := by
            rw [div_eq_div_iff (mul_ne_zero hv hk) hv]
            ring
          rw [e2]
    · rintro _ ⟨x, hx, rfl⟩
      have hx2' : f x = f p := hx
      have hLw : L (x - p) = 0 := by rw [map_sub, hLf x, hLf p, hx2', sub_self]
      show Real.arccos (‖q - p - x0‖ / ‖q - p‖) ≤ InnerProductGeometry.angle (q - p) (x - p)
      unfold InnerProductGeometry.angle
      apply Real.arccos_le_arccos
      have e : inner ℝ (q - p - x0) (x - p) =
          inner ℝ (q - p) (x - p) - inner ℝ x0 (x - p) := inner_sub_left _ _ _
      have hin : inner ℝ (q - p) (x - p) = inner ℝ (q - p - x0) (x - p) := by
        rw [e, hx2, hLw, inner_zero_right, sub_zero]
      rw [hin]
      by_cases hw : ‖x - p‖ = 0
      · rw [hw, mul_zero, div_zero]
        exact div_nonneg (norm_nonneg _) (norm_nonneg _)
      · have hwpos : 0 < ‖x - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
        rw [div_le_div_iff₀ (mul_pos hvpos hwpos) hvpos]
        have h1 := real_inner_le_norm (q - p - x0) (x - p)
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (q - p))
        linarith
  have hone : (‖x0‖ / ‖q - p‖) ^ 2 + (‖q - p - x0‖ / ‖q - p‖) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hpyth, div_self (pow_ne_zero 2 hv)]
  have h1 : 1 - (‖q - p - x0‖ / ‖q - p‖) ^ 2 = (‖x0‖ / ‖q - p‖) ^ 2 := by linarith
  have hpq2 : dist p q = ‖q - p‖ := by rw [dist_comm, dist_eq_norm]
  rw [hleast.csInf_eq, Real.sin_arccos, hdist, hpq2, h1,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_240373.main := by
  intro E F _ _ _ _ f hf
  obtain ⟨L, hL1, hL2⟩ := OMA.linear_240373 f hf
  exact ⟨⟨L, hL1, hL2⟩, OMA.bundle_240373 f (OMA.lip_240373 f hf) L hL1 hL2,
    fun p q hpq => OMA.angle_240373 f L hL1 hL2 p q hpq⟩
