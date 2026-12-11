import OMAStatements.S_mo_269104

open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_269104.main := by
  intro E M _ _ _ _ _ I hI o p hpath hIo hIp hU D hDo hDle hDcrit hReach hSC
  have hIc : Continuous I := hI.continuous
  obtain ⟨γ0⟩ := hpath
  obtain ⟨δ, hδ⟩ := hReach
  obtain ⟨U, hU, hUpos⟩ := hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hnn : ∀ x, dist x o < r → 0 ≤ I x := by
    intro x hx
    by_cases h : x = o
    · rw [h, hIo]
    · exact (hUpos x (hrU (Metric.mem_ball.mpr hx)) h).le
  have hpr : r ≤ dist p o := by
    by_contra h; push Not at h; linarith [hnn p h]
  obtain ⟨σ, hσ, hσD⟩ : ∃ σ > 0, ∀ x, dist x o < σ → dist (D x) o < r := by
    have := Metric.continuous_iff.mp D.continuous o r hr
    simpa [hDo] using this
  have hη : ∃ η > 0, ∀ γ : Path o p, ∃ t, η ≤ I (γ t) := by
    by_contra hcon
    push Not at hcon
    set ρ := min (σ/2) (r/2) with hρ
    have hρpos : 0 < ρ := by positivity
    have hρr : ρ < r := by have := min_le_right (σ/2) (r/2); linarith
    have hρσ : ρ < σ := by have := min_le_left (σ/2) (r/2); linarith
    have hx : ∀ n : ℕ, ∃ x : M, dist x o = ρ ∧ I x < 1/((n:ℝ)+1) := by
      intro n
      obtain ⟨γ, hγ⟩ := hcon (1/((n:ℝ)+1)) (by positivity)
      have hcont : Continuous fun t => dist (γ t) o := by fun_prop
      have hmem : ρ ∈ Set.Icc (dist (γ 0) o) (dist (γ 1) o) := by
        simp only [Path.source, Path.target, dist_self, Set.mem_Icc]
        exact ⟨hρpos.le, by linarith⟩
      obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hcont hmem
      exact ⟨γ t, ht, hγ t⟩
    choose x hxd hxI using hx
    have hxpos : ∀ n, 0 < I (x n) := fun n =>
      hUpos _ (hrU (Metric.mem_ball.mpr (by rw [hxd n]; exact hρr)))
        (by intro h; have := hxd n; rw [h, dist_self] at this; linarith)
    have hDxnn : ∀ n, 0 ≤ I (D (x n)) := fun n => hnn _ (hσD _ (by rw [hxd n]; exact hρσ))
    have hT1 : Tendsto (I ∘ x) atTop (𝓝 0) :=
      squeeze_zero (fun n => (hxpos n).le) (fun n => (hxI n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hT2 : Tendsto (fun n => I (x n) - I (D (x n))) atTop (𝓝 0) :=
      squeeze_zero (fun n => sub_nonneg.mpr (hDle _))
        (fun n => (by linarith [hDxnn n, hxI n] : I (x n) - I (D (x n)) ≤ 1/((n:ℝ)+1)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨y, k, hk, hy⟩ := hSC x 0 hT1 hT2
    have hyd : dist y o = ρ := by
      have h1 : Tendsto (fun n => dist (x (k n)) o) atTop (𝓝 (dist y o)) :=
        hy.dist tendsto_const_nhds
      simp only [hxd] at h1
      exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
    have hyI : I y = 0 := tendsto_nhds_unique ((hIc.tendsto y).comp hy) (hT1.comp hk.tendsto_atTop)
    have := hUpos y (hrU (Metric.mem_ball.mpr (by rw [hyd]; exact hρr)))
      (by intro h; rw [h, dist_self] at hyd; linarith)
    linarith
  obtain ⟨η, hηpos, hηγ⟩ := hη
  set S : Set ℝ := {m | ∃ γ : Path o p, ∀ t, I (γ t) ≤ m} with hS
  have hSne : S.Nonempty := by
    obtain ⟨m, hm⟩ := (isCompact_range (hIc.comp γ0.continuous)).bddAbove
    exact ⟨m, γ0, fun t => hm ⟨t, rfl⟩⟩
  have hSlb : ∀ m ∈ S, η ≤ m := by
    rintro m ⟨γ, hγ⟩
    obtain ⟨t, ht⟩ := hηγ γ
    linarith [hγ t]
  set c := sInf S with hc
  have hcη : η ≤ c := le_csInf hSne hSlb
  have hcpos : 0 < c := by linarith
  set ε : ℕ → ℝ := fun n => c / 2 * (1 / ((n:ℝ) + 1)) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n < c := by
    intro n
    have : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    simp only [hε]; nlinarith
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (c/2)
    rw [mul_zero] at this
    exact this
  have hx : ∀ n, ∃ x : M, c - ε n < I (D x) ∧ I x ≤ c + ε n := by
    intro n
    obtain ⟨m, ⟨γ, hγ⟩, hmc⟩ := exists_lt_of_csInf_lt hSne (show c < c + ε n by linarith [hεpos n])
    let γ' : Path o p := ((γ.map D.continuous).cast hDo.symm rfl).trans δ
    have hnot : c - ε n ∉ S := by
      intro hm
      have := csInf_le ⟨η, hSlb⟩ hm
      linarith [hεpos n]
    have : ∃ t, c - ε n < I (γ' t) := by
      by_contra h
      push Not at h
      exact hnot ⟨γ', h⟩
    obtain ⟨t, ht⟩ := this
    have hmem : γ' t ∈ range γ' := ⟨t, rfl⟩
    rw [Path.trans_range] at hmem
    rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
    · refine ⟨γ s, ?_, by linarith [hγ s]⟩
      simp at hs
      rw [hs]; exact ht
    · have := hδ s
      rw [hs] at this
      linarith [hεle n]
  choose x hxD hxI using hx
  have hlo : Tendsto (fun n => c - ε n) atTop (𝓝 c) := by simpa using hεt.const_sub c
  have hhi : Tendsto (fun n => c + ε n) atTop (𝓝 c) := by simpa using hεt.const_add c
  have hT1 : Tendsto (I ∘ x) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun n => by simp only [Function.comp]; linarith [hxD n, hDle (x n)]) (fun n => hxI n)
  have hT3 : Tendsto (fun n => I (D (x n))) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun n => (hxD n).le) (fun n => by linarith [hxI n, hDle (x n)])
  have hT2 : Tendsto (fun n => I (x n) - I (D (x n))) atTop (𝓝 0) := by
    simpa using hT1.sub hT3
  obtain ⟨y, k, hk, hy⟩ := hSC x c hT1 hT2
  have hyI : I y = c := tendsto_nhds_unique ((hIc.tendsto y).comp hy) (hT1.comp hk.tendsto_atTop)
  have hDyI : I (D y) = c :=
    tendsto_nhds_unique (((hIc.comp D.continuous).tendsto y).comp hy) (hT3.comp hk.tendsto_atTop)
  exact ⟨y, by linarith, hDcrit y (by rw [hyI, hDyI])⟩
