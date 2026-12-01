import OMAStatements.S_mo_173567

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173567.main) := by
  intro hmain
  let U : Set (ℝ × ℝ) := {p | |p.2| < 1 / (1 + |p.1|)}
  have hopen : IsOpen U := by
    have hden : Continuous (fun p : ℝ × ℝ => 1 + |p.1|) :=
      continuous_const.add continuous_fst.abs
    have hradius : Continuous (fun p : ℝ × ℝ => 1 / (1 + |p.1|)) :=
      continuous_const.div hden (fun p => by positivity)
    exact isOpen_lt continuous_snd.abs hradius
  have hzero (x : ℝ) : (x, 0) ∈ U := by
    change |(0 : ℝ)| < 1 / (1 + |x|)
    rw [abs_zero]
    positivity
  have hinterval (x : ℝ) : Set.OrdConnected {t : ℝ | (x, t) ∈ U} := by
    have hfiber : {t : ℝ | (x, t) ∈ U} =
        Set.Ioo (-(1 / (1 + |x|))) (1 / (1 + |x|)) := by
      ext t
      change |t| < 1 / (1 + |x|) ↔ -(1 / (1 + |x|)) < t ∧ t < 1 / (1 + |x|)
      exact abs_lt
    rw [hfiber]
    exact Set.ordConnected_Ioo
  have hnonuniform : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x t : ℝ, |t| < ε → (x, t) ∈ U := by
    rintro ⟨ε, hε, hstrip⟩
    have ht : 0 < ε / 2 := by positivity
    have hsmall : |ε / 2| < ε := by
      rw [abs_of_pos ht]
      linarith
    have hmem := hstrip (ε / 2)⁻¹ (ε / 2) hsmall
    change |ε / 2| < 1 / (1 + |(ε / 2)⁻¹|) at hmem
    rw [abs_of_pos ht, abs_of_pos (inv_pos.mpr ht)] at hmem
    have hbound := (lt_div_iff₀ (by positivity : 0 < 1 + (ε / 2)⁻¹)).mp hmem
    rw [mul_add, mul_one, mul_inv_cancel₀ ht.ne'] at hbound
    linarith
  obtain ⟨φ, hφ⟩ := hmain U hopen hzero hinterval hnonuniform
  have hhalf : ((0 : ℝ), (1 / 2 : ℝ)) ∈ U := by
    change |(1 / 2 : ℝ)| < 1 / (1 + |(0 : ℝ)|)
    norm_num
  -- The translated fiber at time 1/2 contains -1/2 and excludes 1/2.
  have hneg : (φ 0 (1 / 2), -(1 / 2)) ∈ U :=
    (hφ 0 (1 / 2) hhalf (-(1 / 2))).mpr (by simpa only [add_neg_cancel] using hzero 0)
  have hpos : (φ 0 (1 / 2), 1 / 2) ∈ U := by
    simpa only [U, Set.mem_ofPred_eq, abs_neg] using hneg
  have hbad := (hφ 0 (1 / 2) hhalf (1 / 2)).mp hpos
  change |(1 / 2 + 1 / 2 : ℝ)| < 1 / (1 + |(0 : ℝ)|) at hbad
  norm_num at hbad
