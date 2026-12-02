import OMAStatements.S_mo_48724

/-!
The first Dirichlet eigenvalue of the centered difference operator is strictly
below `π²`. Saturating the correction to the linear restoring force at
`π² sin (πx)` produces a discrete sine mode with amplitude `π²` divided by
this eigenvalue gap.
-/

namespace OMA.P_mo_48724

open OMA.S_mo_48724
open Set Filter Real
open scoped Topology NNReal

private noncomputable def sine (x : ℝ) : ℝ := sin (π * x)

private noncomputable def force (y x : ℝ) : ℝ :=
  π ^ 2 * (min y (sine x) - y)

private theorem sine_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ sine x :=
  sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1)
    (by simpa using mul_le_mul_of_nonneg_left hx.2 pi_pos.le)

private theorem sine_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < sine x :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
    (by simpa using mul_lt_mul_of_pos_left hx.2 pi_pos)

private theorem lipschitz_mul (c : ℝ) : LipschitzWith ‖c‖₊ (fun x : ℝ => c * x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp [Real.dist_eq, ← mul_sub, abs_mul, Real.norm_eq_abs]

private theorem force_lipschitz :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun p : ℝ × ℝ => force p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hs : LipschitzWith (1 * ‖π‖₊) sine := lipschitzWith_sin.comp (lipschitz_mul π)
  have ht := LipschitzWith.prod_fst.min (hs.comp (LipschitzWith.prod_snd (α := ℝ)))
  exact ⟨_, ((lipschitz_mul (π ^ 2 : ℝ)).comp (ht.sub LipschitzWith.prod_fst)).lipschitzOnWith⟩

private theorem zero_solution : IsSolution force 0 0 (fun _ => 0) := by
  refine ⟨rfl, rfl, fun _ => 0, fun x hx => ⟨hasDerivWithinAt_const x _ _, ?_⟩⟩
  rw [force, min_eq_left (sine_nonneg hx), sub_self, mul_zero]
  exact hasDerivWithinAt_const x _ _

private theorem positive_excursion {z : ℝ → ℝ} (hcont : ContinuousOn z (Icc 0 1))
    (hzero : z 0 = 0) (hone : z 1 = 0) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hpos : 0 < z x) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ z a = 0 ∧ z b = 0 ∧
      ∀ t ∈ Ioo a b, 0 < z t := by
  have hclosed {p q : ℝ} (hsub : Icc p q ⊆ Icc (0 : ℝ) 1) :
      IsCompact (Icc p q ∩ z ⁻¹' ({0} : Set ℝ)) :=
    isCompact_Icc.of_isClosed_subset
      ((hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hleft : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have hright : Icc x 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  obtain ⟨a, ha, ham⟩ := (hclosed hleft).exists_isGreatest
    ⟨0, ⟨le_rfl, hx.1⟩, hzero⟩
  obtain ⟨b, hb, hbm⟩ := (hclosed hright).exists_isLeast
    ⟨1, ⟨hx.2, le_rfl⟩, hone⟩
  have ha0 : z a = 0 := ha.2
  have hb0 : z b = 0 := hb.2
  have hax : a < x := lt_of_le_of_ne ha.1.2 (by rintro rfl; exact hpos.ne' ha0)
  have hxb : x < b := lt_of_le_of_ne hb.1.1 (by rintro rfl; exact hpos.ne' hb0)
  refine ⟨a, b, ha.1.1, hax, hxb, hb.1.2, ha0, hb0, ?_⟩
  intro t ht
  by_contra! h
  rcases le_total t x with htx | hxt
  · have hsub : Icc t x ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (ha.1.1.trans ht.1.le) hx.2
    obtain ⟨c, hc, hc0⟩ :=
      intermediate_value_Icc htx (hcont.mono hsub) ⟨h, hpos.le⟩
    exact (not_le_of_gt (ht.1.trans_le hc.1)) (ham ⟨⟨(hsub hc).1, hc.2⟩, hc0⟩)
  · have hsub : Icc x t ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc hx.1 (ht.2.le.trans hb.1.2)
    obtain ⟨c, hc, hc0⟩ :=
      intermediate_value_Icc' hxt (hcont.mono hsub) ⟨h, hpos.le⟩
    exact (not_le_of_gt (hc.2.trans_lt ht.2)) (hbm ⟨⟨hc.1, (hsub hc).2⟩, hc0⟩)

-- The derivative of the Wronskian of z and sin(πx) has the sign of the residual.
private theorem no_positive {z v r : ℝ → ℝ} (hzero : z 0 = 0) (hone : z 1 = 0)
    (hz : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (v x) (Icc 0 1) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt v (-(π ^ 2) * z x + r x) (Icc 0 1) x)
    (hr : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < z x → 0 < r x) :
    ∀ x ∈ Icc (0 : ℝ) 1, z x ≤ 0 := by
  intro x hx
  by_contra! hpos
  have hcont : ContinuousOn z (Icc 0 1) := fun t ht => (hz t ht).continuousWithinAt
  obtain ⟨a, b, ha, hax, hxb, hb, ha0, hb0, hseg⟩ :=
    positive_excursion hcont hzero hone hx hpos
  have hab := hax.trans hxb
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have ha' : a ∈ Icc (0 : ℝ) 1 := hsub ⟨le_rfl, hab.le⟩
  have hb' : b ∈ Icc (0 : ℝ) 1 := hsub ⟨hab.le, le_rfl⟩
  have hmin (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ z t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h, ha0]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · simp [h', hb0]
    exact (hseg t ⟨h, h'⟩).le
  have hleft : IsMinOn z (Icc a b) a := fun t ht => ha0 ▸ hmin t ht
  have hright : IsMinOn z (Icc a b) b := fun t ht => hb0 ▸ hmin t ht
  have hta : b - a ∈ posTangentConeAt (Icc a b) a := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_sub_cancel, segment_eq_Icc hab.le]
  have htb : a - b ∈ posTangentConeAt (Icc a b) b := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_sub_cancel, segment_symm ℝ b a, segment_eq_Icc hab.le]
  have hva : 0 ≤ v a := by
    have h := hleft.localize.hasFDerivWithinAt_nonneg ((hz a ha').mono hsub).hasFDerivWithinAt hta
    change 0 ≤ (b - a) * v a at h
    exact nonneg_of_mul_nonneg_right h (sub_pos.mpr hab)
  have hvb : v b ≤ 0 := by
    have h := hright.localize.hasFDerivWithinAt_nonneg ((hz b hb').mono hsub).hasFDerivWithinAt htb
    change 0 ≤ (a - b) * v b at h
    exact nonpos_of_mul_nonneg_right h (sub_neg.mpr hab)
  let w (t : ℝ) := v t * sine t - z t * (π * cos (π * t))
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt w (r t * sine t) (Icc 0 1) t := by
    have hlin : HasDerivAt (fun s : ℝ => π * s) π t := by
      simpa using (hasDerivAt_id t).const_mul π
    have hsin : HasDerivAt sine (π * cos (π * t)) t := by
      exact ((hasDerivAt_sin (π * t)).comp t hlin).congr_deriv (mul_comm _ _)
    have hcos : HasDerivAt (fun s : ℝ => π * cos (π * s)) (-(π ^ 2) * sine t) t := by
      exact (((hasDerivAt_cos (π * t)).comp t hlin).const_mul π).congr_deriv
        (by unfold sine; ring)
    exact (((hv t ht).mul hsin.hasDerivWithinAt).sub
      ((hz t ht).mul hcos.hasDerivWithinAt)).congr_deriv (by ring)
  have hmono : StrictMonoOn w (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht => ((hw t (hsub ht)).mono hsub).continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    rw [((hw t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).deriv]
    exact mul_pos (hr t ht' (hseg t ht)) (sine_pos ht')
  have hwa : 0 ≤ w a := by
    simpa [w, ha0] using mul_nonneg hva (sine_nonneg ha')
  have hwb : w b ≤ 0 := by
    simpa [w, hb0] using mul_nonpos_of_nonpos_of_nonneg hvb (sine_nonneg hb')
  exact (not_lt_of_ge (hwb.trans hwa)) (hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)

private theorem unique_solution {z : ℝ → ℝ} (hz : IsSolution force 0 0 z) :
    EqOn z (fun _ => 0) (Icc 0 1) := by
  obtain ⟨hzero, hone, v, h⟩ := hz
  let r (t : ℝ) := π ^ 2 * min (z t) (sine t)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt v (-(π ^ 2) * z t + r t) (Icc 0 1) t := by
    convert (h t ht).2 using 1
    simp only [force, r]
    ring
  have h1 := no_positive hzero hone (fun t ht => (h t ht).1) hd
    (fun t ht hpos => mul_pos (pow_pos pi_pos _) (lt_min hpos (sine_pos ht)))
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, -z t ≤ 0 := by
    apply no_positive (z := fun t => -z t) (v := fun t => -v t) (r := fun t => -r t)
    · simp [hzero]
    · simp [hone]
    · exact fun t ht => (h t ht).1.neg
    · intro t ht
      exact (hd t ht).neg.congr_deriv (by ring)
    · intro t ht hneg
      have hneg' : z t < 0 := neg_pos.mp hneg
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos pi_pos _)
        ((min_le_left (z t) (sine t)).trans_lt hneg'))
  intro t ht
  exact le_antisymm (h1 t ht) (neg_nonpos.mp (h2 t ht))

private noncomputable def gap (m : ℝ) : ℝ :=
  π ^ 2 - (2 * m) ^ 2 * sin (π / (2 * m)) ^ 2

private theorem gap_pos {m : ℝ} (hm : 0 < m) : 0 < gap m := by
  have htwo : 0 < 2 * m := by positivity
  have hsin := sin_sq_lt_sq (div_pos pi_pos htwo).ne'
  have h := mul_lt_mul_of_pos_left hsin (sq_pos_of_pos htwo)
  have heq : (2 * m) ^ 2 * (π / (2 * m)) ^ 2 = π ^ 2 := by
    rw [← mul_pow, mul_div_cancel₀ _ htwo.ne']
  rw [heq] at h
  exact sub_pos.mpr h

private theorem gap_le (m : ℝ) : gap m ≤ π ^ 2 :=
  sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private noncomputable def amplitude (n : ℕ) : ℝ :=
  π ^ 2 / gap (n + 1)

private theorem one_le_amplitude (n : ℕ) : 1 ≤ amplitude n :=
  (le_div_iff₀ (gap_pos (by positivity))).2 (by simpa using gap_le ((n : ℝ) + 1))

private noncomputable def grid (n i : ℕ) : ℝ :=
  amplitude n * sine ((i : ℝ) / (n + 1))

private theorem grid_solves (n : ℕ) : IsDiscreteSolution force 0 0 n (grid n) := by
  have hm : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨by simp [grid, sine], ?_, ?_⟩
  · simp [grid, sine, hm.ne']
  intro i hi hin
  let m : ℝ := (n : ℝ) + 1
  have hm' : m ≠ 0 := hm.ne'
  let θ : ℝ := π / m
  let s : ℝ := (i : ℝ) / m
  change grid n (i + 1) - 2 * grid n i + grid n (i - 1) =
    (1 / m) ^ 2 * force (grid n i) s
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_le_one hm).2 ?_⟩
    exact_mod_cast hin.le
  have hmin : min (grid n i) (sine s) = sine s := by
    apply min_eq_right
    calc
      sine s = 1 * sine s := (one_mul _).symm
      _ ≤ grid n i := mul_le_mul_of_nonneg_right (one_le_amplitude n) (sine_nonneg hs)
  have hnext : π * (((i + 1 : ℕ) : ℝ) / m) = π * s + θ := by
    simp only [s, θ, Nat.cast_add, Nat.cast_one]
    ring
  have hprev : π * (((i - 1 : ℕ) : ℝ) / m) = π * s - θ := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    dsimp [s, θ]
    ring
  have heig : π ^ 2 * (1 - amplitude n) =
      -(2 * m) ^ 2 * sin (θ / 2) ^ 2 * amplitude n := by
    have ha : gap m * amplitude n = π ^ 2 := by
      dsimp [amplitude, m]
      exact mul_div_cancel₀ _ (gap_pos hm).ne'
    have hθ : θ / 2 = π / (2 * m) := by
      change π / m / 2 = π / (2 * m)
      rw [div_div, mul_comm m 2]
    rw [hθ]
    unfold gap at ha
    linear_combination -ha
  have hcos : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      cos_two_mul_eq_one_sub (x := θ / 2)
  have hscale : (1 / m) ^ 2 * (-(2 * m) ^ 2) = -4 := by
    rw [mul_neg, ← mul_pow, one_div, mul_comm 2 m, ← mul_assoc, inv_mul_cancel₀ hm', one_mul]
    norm_num
  calc
    _ = (-4 * sin (θ / 2) ^ 2) * (amplitude n * sine s) := by
      unfold grid sine
      change amplitude n * sin (π * (((i + 1 : ℕ) : ℝ) / m)) -
        2 * (amplitude n * sin (π * s)) + amplitude n * sin (π * (((i - 1 : ℕ) : ℝ) / m)) = _
      rw [hnext, hprev, sin_add, sin_sub, hcos]
      ring
    _ = (1 / m) ^ 2 * (-(2 * m) ^ 2 * sin (θ / 2) ^ 2 * amplitude n * sine s) := by
      simp only [← mul_assoc, hscale]
    _ = (1 / m) ^ 2 * force (grid n i) s := by
      rw [← heig, force, hmin]
      change _ = (1 / m) ^ 2 * (π ^ 2 * (sine s - amplitude n * sine s))
      ring

private theorem grid_not_convergent :
    ¬ Tendsto (fun n => maxError (fun _ => 0) n (grid n)) atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 1 (by norm_num))
  let n : ℕ := 2 * N + 1
  let i : ℕ := N + 1
  have hn : N ≤ n := by dsimp [n]; omega
  have hi : i ∈ Finset.range (n + 2) := by
    rw [Finset.mem_range]
    dsimp [i, n]
    omega
  have hs : (i : ℝ) / ((n : ℝ) + 1) = 1 / 2 := by
    apply (div_eq_iff (by positivity : 0 < (n : ℝ) + 1).ne').2
    dsimp [i, n]
    push_cast
    ring
  have hmid : grid n i = amplitude n := by
    rw [grid, hs, sine, show π * (1 / 2 : ℝ) = π / 2 by ring, sin_pi_div_two, mul_one]
  have herr : 1 ≤ maxError (fun _ => 0) n (grid n) := calc
    1 ≤ amplitude n := one_le_amplitude n
    _ = |(0 : ℝ) - grid n i| := by
      rw [hmid, zero_sub, abs_neg, abs_of_nonneg (zero_le_one.trans (one_le_amplitude n))]
    _ ≤ _ := Finset.le_sup' (fun j => |(0 : ℝ) - grid n j|) hi
  exact (not_lt_of_ge herr) (hN n hn)

end OMA.P_mo_48724

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48724.main) := by
  intro h
  exact OMA.P_mo_48724.grid_not_convergent
    (h _ OMA.P_mo_48724.force_lipschitz 0 0 _ OMA.P_mo_48724.zero_solution
      (fun _ hz => OMA.P_mo_48724.unique_solution hz) _ OMA.P_mo_48724.grid_solves)
