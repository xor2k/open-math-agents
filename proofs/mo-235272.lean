import OMAStatements.S_mo_235272

namespace OMA_mo_235272

open OMA.S_mo_235272
open Set Filter Topology

private lemma continuous_inJ {f : Path} (hf : Continuous f) : InJ f :=
  ⟨fun t => (hf.continuousAt (x := t)).continuousWithinAt,
    fun t _ => ⟨f t, hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

private lemma inJ_add {f g : Path} (hf : InJ f) (hg : InJ g) : InJ (f + g) := by
  refine ⟨fun t => (hf.1 t).add (hg.1 t), ?_⟩
  intro t ht
  obtain ⟨a, ha⟩ := hf.2 t ht
  obtain ⟨b, hb⟩ := hg.2 t ht
  exact ⟨a + b, ha.add hb⟩

private def bump (t : NNReal) (n : ℕ) : Path :=
  fun x => max (1 - ((n : ℝ) + 1) * dist x t) 0

private lemma continuous_bump (t : NNReal) (n : ℕ) : Continuous (bump t n) :=
  (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const))).max
    continuous_const

private lemma bump_center (t : NNReal) (n : ℕ) : bump t n t = 1 := by
  simp [bump, zero_le_one]

private lemma bump_eventually_zero {t x : NNReal} (hx : x ≠ t) :
    ∀ᶠ n in atTop, bump t n x = 0 := by
  have hd : 0 < dist x t := dist_pos.mpr hx
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist x t)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h : 1 / dist x t < (n : ℝ) + 1 :=
    hN.trans_le (hcast.trans (le_add_of_nonneg_right zero_le_one))
  exact max_eq_right (sub_nonpos.mpr ((div_lt_iff₀ hd).mp h).le)

/- At a discontinuity of f, the bumps vanish eventually at every continuity point of f. -/
private lemma continuous_left_of_preserves {f g : Path} (hf : InJ f) (hg : InJ g)
    (h : AdditionPreservesAt f g) {t : NNReal} (ht : ContinuousAt (f + g) t) :
    ContinuousAt f t := by
  by_contra hft
  let u : ℕ → Path := fun n => f + bump t n
  have hu : Converges u f := by
    intro x hx
    have hxt : x ≠ t := fun he => hft (he ▸ hx)
    apply tendsto_const_nhds.congr'
    filter_upwards [bump_eventually_zero hxt] with n hn
    simp [u, hn]
  have hv : Converges (fun _ => g) g := fun _ _ => tendsto_const_nhds
  have hlim := h u (fun _ => g) (fun n => inJ_add hf (continuous_inJ (continuous_bump t n)))
    (fun _ => hg) hu hv t ht
  have hconst : Tendsto (fun n => (u n + g) t) atTop (𝓝 (f t + 1 + g t)) := by
    simp [u, bump_center]
  have he : f t + 1 + g t = f t + g t := tendsto_nhds_unique hconst hlim
  have he' : f t + 1 = f t := add_right_cancel he
  exact one_ne_zero (add_left_cancel (he'.trans (add_zero _).symm))

private lemma preserves_iff {f g : Path} (hf : InJ f) (hg : InJ g) :
    AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t := by
  constructor
  · intro h t ht
    have hft := continuous_left_of_preserves hf hg h ht
    have he : (f + g) - f = g := by rw [add_comm, add_sub_cancel_right]
    exact ⟨hft, he ▸ ht.sub hft⟩
  · intro h u v _ _ hu hv t ht
    obtain ⟨hft, hgt⟩ := h t ht
    exact (hu t hft).add (hv t hgt)

private noncomputable def step : Path := fun x => if x < 1 then 0 else 1

private lemma step_left {t : NNReal} (ht : t ≤ 1) :
    Tendsto step (𝓝[<] t) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio t) (a := t)] with x hx
  exact (if_pos ((show x < t from hx).trans_le ht)).symm

private lemma step_inJ : InJ step := by
  constructor
  · intro t
    change Tendsto step (𝓝[≥] t) (𝓝 (step t))
    by_cases ht : t < 1
    · rw [show step t = 0 from if_pos ht]
      apply tendsto_const_nhds.congr'
      have hnear : Iio (1 : NNReal) ∈ 𝓝[≥] t := nhdsWithin_le_nhds (Iio_mem_nhds ht)
      filter_upwards [hnear] with x hx
      exact (if_pos (show x < 1 from hx)).symm
    · rw [show step t = 1 from if_neg ht]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ici t) (a := t)] with x hx
      exact (if_neg (not_lt_of_ge ((le_of_not_gt ht).trans (show t ≤ x from hx)))).symm
  · intro t _
    by_cases ht : t ≤ 1
    · exact ⟨0, step_left ht⟩
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      have hnear : Ici (1 : NNReal) ∈ 𝓝[<] t :=
        nhdsWithin_le_nhds (Ici_mem_nhds (lt_of_not_ge ht))
      filter_upwards [hnear] with x hx
      exact (if_neg (not_lt_of_ge (show 1 ≤ x from hx))).symm

private lemma neg_step_inJ : InJ (-step) := by
  refine ⟨fun t => (step_inJ.1 t).neg, ?_⟩
  intro t ht
  obtain ⟨l, hl⟩ := step_inJ.2 t ht
  exact ⟨-l, hl.neg⟩

private lemma step_not_continuous : ¬ ContinuousAt step 1 := by
  intro h
  have : NeBot (𝓝[<] (1 : NNReal)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have he := tendsto_nhds_unique (step_left (t := 1) le_rfl)
    (h.tendsto.mono_left nhdsWithin_le_nhds)
  simp [step] at he

end OMA_mo_235272

open OMA.S_mo_235272 OMA_mo_235272

theorem OMA.solution : type_of% @OMA.S_mo_235272.main := by
  refine ⟨?_, fun _ _ hf hg => preserves_iff hf hg⟩
  intro h
  -- The jumps of the two opposite steps cancel at 1.
  have hsum : ContinuousAt (step + -step) 1 := by
    rw [add_neg_cancel]
    exact continuous_const.continuousAt
  have hpair := h step (-step) step_inJ neg_step_inJ
  exact step_not_continuous (((preserves_iff step_inJ neg_step_inJ).mp hpair) 1 hsum).1
