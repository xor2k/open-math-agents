import OMAStatements.S_mo_194392

open OMA.S_mo_194392

private theorem length_mul_center (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    (b - a) * center f a b = ∫ s in a..b, f s := by
  rw [center, mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]

/-- The centered first moment vanishes, adapted from `sum_sub_bmean` in proofs/mo-267876.lean. -/
private theorem integral_sub_center {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ s in a..b, f s - center f a b) = 0 := by
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul,
    length_mul_center f hab, sub_self]

/-- Shifting the center of a second moment, adapted from `block_star_sq` in proofs/mo-267876.lean. -/
private theorem integral_sq_shift {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (c : ℝ) :
    (∫ s in a..b, (f s - c) ^ 2) =
      (∫ s in a..b, (f s - center f a b) ^ 2) + (b - a) * (center f a b - c) ^ 2 := by
  have hcentered : Continuous (fun s => f s - center f a b) := hf.sub continuous_const
  have hsq : Continuous (fun s => (f s - center f a b) ^ 2) := hcentered.pow 2
  have hlinear : Continuous (fun s => 2 * (center f a b - c) * (f s - center f a b)) :=
    continuous_const.mul hcentered
  have hsum : Continuous (fun s => (f s - center f a b) ^ 2 +
      2 * (center f a b - c) * (f s - center f a b)) := hsq.add hlinear
  calc
    (∫ s in a..b, (f s - c) ^ 2) =
        ∫ s in a..b, ((f s - center f a b) ^ 2 +
          2 * (center f a b - c) * (f s - center f a b)) + (center f a b - c) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hsum.intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b),
        intervalIntegral.integral_add (hsq.intervalIntegrable a b)
          (hlinear.intervalIntegrable a b), intervalIntegral.integral_const_mul,
        integral_sub_center hf hab, mul_zero, add_zero, intervalIntegral.integral_const,
        smul_eq_mul]

private theorem integral_sq_split {f : ℝ → ℝ} (hf : Continuous f) {L P : ℝ}
    (hP : 0 < P) (hPL : P < L) :
    (∫ s in 0..L, (f s - center f 0 L) ^ 2) =
      (∫ s in 0..P, (f s - center f 0 P) ^ 2) +
      (∫ s in P..L, (f s - center f P L) ^ 2) +
      P * (L - P) / L * (center f 0 P - center f P L) ^ 2 := by
  have hL : L ≠ 0 := (hP.trans hPL).ne'
  have hmean : center f 0 L = (P * center f 0 P + (L - P) * center f P L) / L := by
    rw [center, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 P) (hf.intervalIntegrable P L), ← length_mul_center f hP,
      ← length_mul_center f hPL, sub_zero]
  have hcorrection :
      P * (center f 0 P - center f 0 L) ^ 2 + (L - P) * (center f P L - center f 0 L) ^ 2 =
        P * (L - P) / L * (center f 0 P - center f P L) ^ 2 := by
    rw [hmean]
    field_simp [hL]
    ring
  have hwhole : Continuous (fun s => (f s - center f 0 L) ^ 2) :=
    (hf.sub continuous_const).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hwhole.intervalIntegrable 0 P) (hwhole.intervalIntegrable P L),
    integral_sq_shift hf hP, integral_sq_shift hf hPL, sub_zero, add_add_add_comm, hcorrection]

theorem OMA.solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hP hPL
  have hcoords (a b : ℝ) : inertia X Y a b =
      (∫ s in a..b, (X s - center X a b) ^ 2) + (∫ s in a..b, (Y s - center Y a b) ^ 2) := by
    exact intervalIntegral.integral_add
      (((hX.sub continuous_const).pow 2).intervalIntegrable a b)
      (((hY.sub continuous_const).pow 2).intervalIntegrable a b)
  rw [hcoords 0 L, hcoords 0 P, hcoords P L, integral_sq_split hX hP hPL,
    integral_sq_split hY hP hPL]
  ring
