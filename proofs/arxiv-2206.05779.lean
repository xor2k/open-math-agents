import OMAStatements.S_arxiv_2206_05779

open OMA.S_arxiv_2206_05779

private noncomputable def floorOracle {k : ℕ} (x : Fin k → ℝ) : ℕ → Fin k → Dyad :=
  fun n i => (⌊x i * (2 : ℝ) ^ n⌋, n)

private lemma floorOracle_spec {k : ℕ} (x : Fin k → ℝ) : IsOracle x (floorOracle x) := by
  intro n
  have hpos : 0 < error n := by unfold error; positivity
  apply (dist_pi_lt_iff hpos).mpr
  intro i
  let d : ℝ := (2 : ℝ) ^ n
  have hd : 0 < d := by dsimp [d]; positivity
  change dist ((⌊x i * d⌋ : ℝ) / d) (x i) < error n
  have hle : (⌊x i * d⌋ : ℝ) / d ≤ x i := (div_le_iff₀ hd).mpr (Int.floor_le _)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, error, one_div_pow]
  change x i - (⌊x i * d⌋ : ℝ) / d < 1 / d
  rw [sub_lt_iff_lt_add, ← add_div]
  exact (lt_div_iff₀ hd).mpr (by simpa only [add_comm] using Int.lt_floor_add_one (x i * d))

private lemma prefix_radius {k : ℕ} {x : Fin k → ℝ} {oracle : ℕ → Fin k → Dyad}
    (hx : IsOracle x oracle) (N : ℕ) :
    ∃ δ > 0, ∀ y, dist y x < δ → ∀ j < N, dist (value (oracle j)) y < error j := by
  induction N with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ N ih =>
    obtain ⟨δ, hδ, hprefix⟩ := ih
    let gap := error N - dist (value (oracle N)) x
    refine ⟨min δ gap, lt_min hδ (sub_pos.mpr (hx N)), ?_⟩
    intro y hy j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | heq
    · exact hprefix y (hy.trans_le (min_le_left δ gap)) j hj
    · subst j
      have hclose : dist y x < error N - dist (value (oracle N)) x :=
        hy.trans_le (min_le_right δ gap)
      calc
        dist (value (oracle N)) y ≤ dist (value (oracle N)) x + dist x y :=
          dist_triangle _ _ _
        _ < error N := by rw [dist_comm x y]; linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (show (1 : ℝ) / 2 < 1 by norm_num)
  change error n < ε / 2 at hn
  let oracle := floorOracle x.val
  have hx : IsOracle x.val oracle := floorOracle_spec x.val
  obtain ⟨q, hrun, hq⟩ := hcorrect x oracle hx n
  obtain ⟨N, hstable⟩ := hfinite n oracle q hrun
  obtain ⟨δ, hδ, hprefix⟩ := prefix_radius hx N
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  let other : ℕ → Fin k → Dyad := fun j => if j < N then oracle j else floorOracle y.val j
  have hagree : ∀ j < N, other j = oracle j := fun j hj => if_pos hj
  have hy_oracle : IsOracle y.val other := by
    intro j
    by_cases hj : j < N
    · rw [hagree j hj]
      exact hprefix y.val hy j hj
    · simpa only [other, if_neg hj] using floorOracle_spec y.val j
  obtain ⟨q', hrun', hq'⟩ := hcorrect y other hy_oracle n
  have hsame : q' = q := Option.some.inj (hrun'.symm.trans (hstable other hagree))
  subst q'
  calc
    dist (f y) (f x) ≤ dist (f y) (value q) + dist (value q) (f x) := dist_triangle _ _ _
    _ < ε := by rw [dist_comm (f y) (value q)]; linarith
