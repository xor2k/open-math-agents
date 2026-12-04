import OMAStatements.S_mo_455130
open OMA.S_mo_455130
open scoped lp
open Set Filter Topology

namespace OMA.Mo455130

private noncomputable def slope (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma slope_nonneg (n : ℕ) : 0 ≤ slope n := by
  unfold slope
  positivity

private lemma width_eq (n : ℕ) : width n = slope n * slope n := by
  simp [width, slope, pow_two]

private lemma width_nonneg (n : ℕ) : 0 ≤ width n := by
  rw [width_eq]
  exact mul_nonneg (slope_nonneg n) (slope_nonneg n)

private lemma width_le_slope (n : ℕ) : width n ≤ slope n := by
  rw [width_eq]
  have h : slope n ≤ 1 := by
    unfold slope
    exact (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2 (by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
  simpa using mul_le_mul_of_nonneg_right h (slope_nonneg n)

private noncomputable def majorant : ℓ²(ℕ, ℝ) :=
  ⟨slope, by
    apply memℓp_gen
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 1).2
      ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
    simpa [slope, Real.norm_eq_abs, abs_of_nonneg, slope_nonneg, Real.rpow_natCast,
      Real.rpow_two, div_pow] using h⟩

private lemma majorant_apply (n : ℕ) : majorant n = slope n := rfl

private lemma abs_sub_le_width {a b : ℝ} {n : ℕ}
    (ha : 0 ≤ a ∧ a ≤ width n) (hb : 0 ≤ b ∧ b ≤ width n) :
    |a - b| ≤ width n := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma bounds (y : pseudoBoundary) (n : ℕ) :
    0 ≤ y.val n ∧ y.val n ≤ width n := y.property.1 n

private noncomputable def coord (N : ℕ) (x y : pseudoBoundary) (t : unitInterval) (n : ℕ) : ℝ :=
  if n < N then (1 - (t : ℝ)) * y.val n + (t : ℝ) * x.val n
  else min (y.val n) (max 0 (width n - (t : ℝ) * slope n))

private lemma lerp_bounds (x y : pseudoBoundary) (t : unitInterval) (n : ℕ) :
    0 ≤ (1 - (t : ℝ)) * y.val n + (t : ℝ) * x.val n ∧
    (1 - (t : ℝ)) * y.val n + (t : ℝ) * x.val n ≤ width n := by
  have ht := t.property
  have h₀ : 0 ≤ (t : ℝ) := ht.1
  have h₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht.2
  constructor
  · exact add_nonneg (mul_nonneg h₁ (bounds y n).1) (mul_nonneg h₀ (bounds x n).1)
  · calc
      _ ≤ (1 - (t : ℝ)) * width n + (t : ℝ) * width n :=
        add_le_add (mul_le_mul_of_nonneg_left (bounds y n).2 h₁)
          (mul_le_mul_of_nonneg_left (bounds x n).2 h₀)
      _ = _ := by ring

private lemma coord_bounds (N : ℕ) (x y : pseudoBoundary) (t : unitInterval) (n : ℕ) :
    0 ≤ coord N x y t n ∧ coord N x y t n ≤ width n := by
  unfold coord
  split
  · exact lerp_bounds x y t n
  · exact ⟨le_min (bounds y n).1 (le_max_left _ _),
      (min_le_left _ _).trans (bounds y n).2⟩

private lemma coord_zero (N : ℕ) (x y : pseudoBoundary) (n : ℕ) :
    coord N x y 0 n = y.val n := by
  simp [coord, max_eq_right (width_nonneg n), min_eq_left (bounds y n).2]

private lemma coord_one (N : ℕ) (x y : pseudoBoundary) (n : ℕ) :
    coord N x y 1 n = if n < N then x.val n else 0 := by
  simp [coord, max_eq_left (sub_nonpos.mpr (width_le_slope n)),
    min_eq_right (bounds y n).1]

private noncomputable def deform (N : ℕ) (x : pseudoBoundary)
    (p : unitInterval × pseudoBoundary) : pseudoBoundary := by
  let f : ℓ²(ℕ, ℝ) := ⟨coord N x p.2 p.1, (lp.memℓp majorant).mono' (fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (coord_bounds N x p.2 p.1 n).1, majorant_apply,
      Real.norm_eq_abs, abs_of_nonneg (slope_nonneg n)]
    exact (coord_bounds N x p.2 p.1 n).2.trans (width_le_slope n))⟩
  refine ⟨f, fun n => coord_bounds N x p.2 p.1 n, ?_⟩
  by_cases ht : p.1 = 0
  · obtain ⟨n, hn⟩ := p.2.property.2
    exact ⟨n, by simpa [f, ht, coord_zero] using hn⟩
  · have hp : 0 < (p.1 : ℝ) := by
      refine lt_of_le_of_ne p.1.property.1 ?_
      intro h
      exact ht (Subtype.ext h.symm)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (p.1 : ℝ))
    let n := max N k
    have hn : ¬ n < N := not_lt.mpr (le_max_left _ _)
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N k
    have hs : slope n ≤ (p.1 : ℝ) := by
      unfold slope
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      have hh := (div_lt_iff₀ hp).1 hk
      nlinarith
    have hh : width n - (p.1 : ℝ) * slope n ≤ 0 := by
      rw [width_eq]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hs (slope_nonneg n))
    exact ⟨n, Or.inl (by
      change coord N x p.2 p.1 n = 0
      simp [coord, hn, max_eq_left hh, min_eq_right (bounds p.2 n).1])⟩

private lemma deform_apply (N : ℕ) (x : pseudoBoundary)
    (t : unitInterval) (y : pseudoBoundary) (n : ℕ) :
    (deform N x (t,y)).val n = coord N x y t n := rfl

private lemma deform_zero (N : ℕ) (x y : pseudoBoundary) :
    deform N x (0,y) = y := by
  apply Subtype.ext
  apply lp.ext
  funext n
  exact coord_zero N x y n

private lemma deform_one (N : ℕ) (x y z : pseudoBoundary) :
    deform N x (1,y) = deform N x (1,z) := by
  apply Subtype.ext
  apply lp.ext
  funext n
  rw [deform_apply, deform_apply, coord_one, coord_one]

private lemma coord_input (N : ℕ) (x y z : pseudoBoundary)
    (t : unitInterval) (n : ℕ) :
    |coord N x y t n - coord N x z t n| ≤ |y.val n - z.val n| := by
  by_cases hn : n < N
  · simp only [coord, if_pos hn]
    rw [show (1 - (t : ℝ)) * y.val n + (t : ℝ) * x.val n -
        ((1 - (t : ℝ)) * z.val n + (t : ℝ) * x.val n) =
        (1 - (t : ℝ)) * (y.val n - z.val n) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.property.1])
  · simp only [coord, if_neg hn]
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    simp

private lemma coord_time (N : ℕ) (x y : pseudoBoundary) (s t : unitInterval) (n : ℕ) :
    |coord N x y t n - coord N x y s n| ≤ |(t : ℝ) - (s : ℝ)| * slope n := by
  by_cases hn : n < N
  · simp only [coord, if_pos hn]
    rw [show (1 - (t : ℝ)) * y.val n + (t : ℝ) * x.val n -
        ((1 - (s : ℝ)) * y.val n + (s : ℝ) * x.val n) =
        ((t : ℝ) - (s : ℝ)) * (x.val n - y.val n) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub_le_width (bounds x n) (bounds y n)).trans (width_le_slope n)) (abs_nonneg _)
  · have h (a : ℝ) : max 0 |a| = |a| := max_eq_right (abs_nonneg a)
    simp only [coord, if_neg hn]
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    simp only [sub_self, abs_zero, h]
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    simp only [sub_self, abs_zero, h]
    rw [show width n - (t : ℝ) * slope n - (width n - (s : ℝ) * slope n) =
        -(((t : ℝ) - (s : ℝ)) * slope n) by ring,
      abs_neg, abs_mul, abs_of_nonneg (slope_nonneg n)]

private lemma deform_input (N : ℕ) (x y z : pseudoBoundary) (t : unitInterval) :
    dist (deform N x (t,y)) (deform N x (t,z)) ≤ dist y z := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  apply lp.norm_mono (by norm_num)
  intro n
  simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, deform_apply]
    using coord_input N x y z t n

private lemma deform_time (N : ℕ) (x y : pseudoBoundary) (s t : unitInterval) :
    dist (deform N x (t,y)) (deform N x (s,y)) ≤ dist t s * ‖majorant‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  calc
    _ ≤ ‖dist t s • majorant‖ := by
      apply lp.norm_mono (by norm_num)
      intro n
      simpa only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, deform_apply, majorant_apply, Subtype.dist_eq t s, Real.dist_eq,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (slope_nonneg n))]
        using coord_time N x y s t n
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]

private lemma deform_continuous (N : ℕ) (x : pseudoBoundary) : Continuous (deform N x) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  have hc : 0 < 1 + ‖majorant‖ := by positivity
  refine ⟨ε / (1 + ‖majorant‖), div_pos hε hc, ?_⟩
  intro a ha
  have hf : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hs : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
  calc
    dist (deform N x a) (deform N x b) ≤
        dist (deform N x a) (deform N x (a.1,b.2)) +
          dist (deform N x (a.1,b.2)) (deform N x b) := dist_triangle _ _ _
    _ ≤ dist a.2 b.2 + dist a.1 b.1 * ‖majorant‖ :=
      add_le_add (deform_input N x a.2 b.2 a.1) (deform_time N x b.2 b.1 a.1)
    _ ≤ dist a b + dist a b * ‖majorant‖ :=
      add_le_add hs (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    _ = dist a b * (1 + ‖majorant‖) := by ring
    _ < ε := (lt_div_iff₀ hc).1 ha

private noncomputable def segment (x y : pseudoBoundary) (t : unitInterval) : ℓ²(ℕ, ℝ) :=
  x.val + (1 - (t : ℝ)) • (y.val - x.val)

private lemma segment_apply (x y : pseudoBoundary) (t : unitInterval) (n : ℕ) :
    segment x y t n = (1 - (t : ℝ)) * y.val n + (t : ℝ) * x.val n := by
  simp only [segment, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private lemma segment_dist (x y : pseudoBoundary) (t : unitInterval) :
    dist (segment x y t) x.val ≤ dist y x := by
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  unfold segment
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.property.1])

private lemma deform_segment (N : ℕ) (x y : pseudoBoundary) (t : unitInterval) :
    dist (deform N x (t,y)).val (segment x y t) ≤ slope N * ‖majorant‖ := by
  rw [dist_eq_norm, ← Real.norm_of_nonneg (slope_nonneg N), ← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro n
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, deform_apply, majorant_apply,
    abs_of_nonneg (mul_nonneg (slope_nonneg N) (slope_nonneg n))]
  by_cases hn : n < N
  · rw [segment_apply, coord, if_pos hn, sub_self, abs_zero]
    exact mul_nonneg (slope_nonneg _) (slope_nonneg _)
  · rw [segment_apply]
    apply (abs_sub_le_width (coord_bounds N x y t n) (lerp_bounds x y t n)).trans
    rw [width_eq]
    apply mul_le_mul_of_nonneg_right _ (slope_nonneg n)
    unfold slope
    exact one_div_le_one_div_of_le (by positivity) (by
      have h : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_not_gt hn)
      linarith)

private lemma deform_dist (N : ℕ) (x y : pseudoBoundary) (t : unitInterval) :
    dist (deform N x (t,y)) x ≤ slope N * ‖majorant‖ + dist y x := by
  rw [Subtype.dist_eq (deform N x (t,y)) x]
  exact (dist_triangle _ (segment x y t) _).trans
    (add_le_add (deform_segment N x y t) (segment_dist x y t))

private lemma small_slope {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, slope N * ‖majorant‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖majorant‖ / ε)
  refine ⟨N, ?_⟩
  have h := (div_lt_iff₀ hε).1 hN
  unfold slope
  rw [one_div_mul_eq_div]
  apply (div_lt_iff₀ (by positivity : 0 < (N : ℝ) + 1)).2
  linarith

private noncomputable def origin : pseudoBoundary := by
  refine ⟨0, ?_, ?_⟩
  · intro n
    simpa only [lp.coeFn_zero, Pi.zero_apply] using
      (show (0 : ℝ) ≤ 0 ∧ 0 ≤ width n from ⟨le_rfl, width_nonneg n⟩)
  · exact ⟨0, Or.inl (by simp)⟩

private lemma global_contractible : ContractibleSpace pseudoBoundary := by
  let f : C(pseudoBoundary, Unit) := ContinuousMap.const _ ()
  let g : C(Unit, pseudoBoundary) := ContinuousMap.const _ (deform 0 origin (1,origin))
  refine ⟨⟨⟨f, g, ?_, ?_⟩⟩⟩
  · have h : (ContinuousMap.id pseudoBoundary).Homotopic (g.comp f) := by
      refine ⟨⟨⟨deform 0 origin, deform_continuous 0 origin⟩, ?_, ?_⟩⟩
      · exact deform_zero 0 origin
      · intro y
        exact deform_one 0 origin y origin
    exact h.symm
  · have h : f.comp g = ContinuousMap.id Unit := by
      ext z
    rw [h]

private lemma local_contractible : LocallyContractibleSpace pseudoBoundary := by
  intro x U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := small_slope (show 0 < ε / 2 by positivity)
  let V := Metric.ball x (ε / 2)
  have hVU : V ⊆ U := by
    intro y hy
    apply hball
    have h : dist y x < ε / 2 := hy
    exact Metric.mem_ball.mpr (by linarith)
  refine ⟨V, hVU, Metric.ball_mem_nhds x (by positivity), ?_⟩
  have hm (p : unitInterval × V) : deform N x (p.1,p.2.val) ∈ U := by
    apply hball
    have hv : dist p.2.val x < ε / 2 := p.2.property
    have hd := deform_dist N x p.2.val p.1
    exact Metric.mem_ball.mpr (by linarith)
  let F : C(unitInterval × V, U) :=
    ⟨fun p => ⟨deform N x (p.1,p.2.val), hm p⟩,
      ((deform_continuous N x).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let xV : V := ⟨x, Metric.mem_ball_self (by positivity)⟩
  refine ⟨F (1,xV), ⟨⟨F, ?_, ?_⟩⟩⟩
  · intro y
    apply Subtype.ext
    exact deform_zero N x y.val
  · intro y
    apply Subtype.ext
    exact deform_one N x y.val x

end OMA.Mo455130

open OMA.Mo455130

theorem OMA.solution : type_of% @OMA.S_mo_455130.main := by
  exact ⟨global_contractible, local_contractible⟩
