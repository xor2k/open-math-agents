import OMAStatements.S_mo_292215

namespace OMA.OrbitMetricProof

open OMA.S_mo_292215

variable {X : Type} [MetricSpace X]

private theorem orbit_term (f : X → X) (x y : X) (n : ℕ) :
    min 1 (dist ((f^[n]) x) ((f^[n]) y)) ≤ orbitDist f x y := by
  unfold orbitDist
  apply le_ciSup _ n
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact min_le_left _ _

private theorem orbit_zero (f : X → X) (x y : X) :
    min 1 (dist x y) ≤ orbitDist f x y := by
  simpa only [Function.iterate_zero_apply] using orbit_term f x y 0

private theorem trunc_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ a + b) : min 1 c ≤ min 1 a + min 1 b := by
  by_cases h₁ : 1 ≤ a
  · rw [min_eq_left h₁]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
  by_cases h₂ : 1 ≤ b
  · rw [min_eq_left h₂]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one ha))
  rw [min_eq_right (le_of_not_ge h₁), min_eq_right (le_of_not_ge h₂)]
  exact (min_le_right _ _).trans hc

private theorem lt_of_trunc_lt {a b : ℝ} (h : min 1 a < min 1 b) : a < b := by
  by_contra! hle
  exact (not_lt_of_ge (min_le_min le_rfl hle)) h

private theorem orbit_admissible {f : X → X} (hf : forwardEquicontinuous f) :
    admissible f (orbitDist f) := by
  have hnonneg (x y : X) : 0 ≤ orbitDist f x y :=
    (le_min zero_le_one dist_nonneg).trans (orbit_zero f x y)
  refine ⟨?_, hnonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply le_antisymm _ (hnonneg x x)
    unfold orbitDist
    apply ciSup_le
    intro n
    exact (min_le_right _ _).trans (dist_self _).le
  · intro x y heq
    by_contra hne
    have h := orbit_zero f x y
    rw [heq] at h
    exact (not_lt_of_ge h) (lt_min zero_lt_one (dist_pos.mpr hne))
  · intro x y
    unfold orbitDist
    simp only [dist_comm]
  · intro x y z
    unfold orbitDist at ⊢
    apply ciSup_le
    intro n
    exact (trunc_triangle dist_nonneg dist_nonneg
      (dist_triangle ((f^[n]) x) ((f^[n]) y) ((f^[n]) z))).trans
      (add_le_add (orbit_term f x y n) (orbit_term f y z n))
  · intro x ε hε
    obtain ⟨δ, hδ, h⟩ := hf x (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hy => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    unfold orbitDist
    apply ciSup_le
    intro n
    exact (min_le_right _ _).trans (h y hy n).le
  · intro x ε hε
    exact ⟨min 1 ε, lt_min zero_lt_one hε,
      fun y hy => lt_of_trunc_lt ((orbit_zero f x y).trans_lt hy)⟩
  · intro x y
    change (⨆ n : ℕ, min 1 (dist ((f^[n]) (f x)) ((f^[n]) (f y)))) ≤ orbitDist f x y
    apply ciSup_le
    intro n
    simpa only [Function.iterate_succ_apply] using orbit_term f x y (n + 1)

omit [MetricSpace X] in
private theorem iterate_nonexpanding {f : X → X} {D : X → X → ℝ}
    (hstep : ∀ x y, D (f x) (f y) ≤ D x y) (x y : X) (n : ℕ) :
    D ((f^[n]) x) ((f^[n]) y) ≤ D x y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (hstep _ _).trans ih

private theorem equicontinuous_of_orbit_admissible {f : X → X}
    (hD : admissible f (orbitDist f)) : forwardEquicontinuous f := by
  rcases hD with ⟨_, _, _, _, _, hupper, _, _⟩
  intro x ε hε
  obtain ⟨δ, hδ, hnear⟩ := hupper x (min 1 ε) (lt_min zero_lt_one hε)
  exact ⟨δ, hδ, fun y hy n => lt_of_trunc_lt ((orbit_term f x y n).trans_lt (hnear y hy))⟩

private theorem admissible_equicontinuous [CompactSpace X] {f : X → X} {D : X → X → ℝ}
    (hD : admissible f D) : forwardEquicontinuous f := by
  classical
  rcases hD with ⟨_, _, _, _, htriangle, hupper, hlower, hstep⟩
  intro x ε hε
  choose η hη hηdist using fun z : X => hlower z (ε / 2) (half_pos hε)
  choose r hr hrD using fun z : X => hupper z (η z / 2) (half_pos (hη z))
  have hcover : (Set.univ : Set X) ⊆ ⋃ z, Metric.ball z (r z) := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hr z)⟩
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcover
  have hcenter (a : X) : ∃ z ∈ s, a ∈ Metric.ball z (r z) := by
    obtain ⟨z, hz, ha⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ a))
    exact ⟨z, hz, ha⟩
  have hsne : s.Nonempty := by
    obtain ⟨z, hz, _⟩ := hcenter x
    exact ⟨z, hz⟩
  obtain ⟨z₀, _, hsmall⟩ := s.exists_min_image (fun z => η z / 2) hsne
  have hcompare (a b : X) (hab : D a b < η z₀ / 2) : dist a b < ε := by
    obtain ⟨z, hzs, hza⟩ := hcenter a
    have hzaD : D z a < η z / 2 := hrD z a (by
      rw [dist_comm]
      exact Metric.mem_ball.mp hza)
    have hzbD : D z b < η z := by
      linarith [htriangle z a b, hsmall z hzs]
    have hza' : dist z a < ε / 2 := hηdist z a (by linarith [hη z])
    linarith [dist_triangle a z b, dist_comm a z, hηdist z b hzbD]
  obtain ⟨δ, hδ, hnear⟩ := hupper x (η z₀ / 2) (half_pos (hη z₀))
  exact ⟨δ, hδ, fun y hy n =>
    hcompare _ _ ((iterate_nonexpanding hstep x y n).trans_lt (hnear y hy))⟩

private theorem dilation_impossible : ¬ ∃ D, admissible (fun x : ℝ => 2 * x) D := by
  rintro ⟨D, _, hnonneg, hsep, _, _, hclose, _, hstep⟩
  have hp : 0 < D 0 1 := lt_of_le_of_ne (hnonneg 0 1) (by
    intro he
    exact zero_ne_one (hsep 0 1 he.symm))
  obtain ⟨δ, hδ, hnear⟩ := hclose 0 _ hp
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  have hbound (m : ℕ) : D 0 1 ≤ D 0 ((1 / 2 : ℝ) ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      apply ih.trans
      have hdouble : 2 * (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
        rw [pow_succ]
        ring
      have h := hstep 0 ((1 / 2 : ℝ) ^ (m + 1))
      change D (2 * 0) (2 * (1 / 2 : ℝ) ^ (m + 1)) ≤ _ at h
      simpa only [mul_zero, hdouble] using h
  have hd : dist (0 : ℝ) ((1 / 2 : ℝ) ^ n) < δ := by
    rwa [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  exact (not_lt_of_ge (hbound n)) (hnear _ hd)

end OMA.OrbitMetricProof

open OMA.OrbitMetricProof in
theorem OMA.solution : type_of% @OMA.S_mo_292215.main := by
  refine ⟨?_, ?_, dilation_impossible⟩
  · intro X _ f
    exact ⟨orbit_admissible, equicontinuous_of_orbit_admissible⟩
  · intro X _ _ f
    exact ⟨fun h => ⟨_, orbit_admissible h⟩,
      fun ⟨_, h⟩ => admissible_equicontinuous h⟩
