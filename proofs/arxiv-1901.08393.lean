import OMAStatements.S_arxiv_1901_08393
open OMA.S_arxiv_1901_08393

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ energy load trial exactDensity discreteDensity c C hc hC
    hsym henergy hload hdiscrete hex hgal
  have hdne : discreteDensity ≠ 0 := by
    intro hz
    obtain ⟨w, hw, hn⟩ := hload
    apply hn
    simpa [hz] using (hgal w hw).symm
  have hd : energy discreteDensity discreteDensity = load discreteDensity :=
    hgal discreteDensity hdiscrete
  have hdpos : 0 < load discreteDensity := by
    rw [← hd]
    exact lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hdne) 2))
      (henergy discreteDensity).1
  have hcross :
      energy exactDensity discreteDensity = energy discreteDensity discreteDensity :=
    (hex discreteDensity).trans hd.symm
  have herr :
      energy (exactDensity - discreteDensity) (exactDensity - discreteDensity) =
        load exactDensity - load discreteDensity := by
    simp only [map_sub, LinearMap.sub_apply, hsym discreteDensity exactDensity,
      hcross, hex exactDensity, hd]
    ring
  have hbounds := henergy (exactDensity - discreteDensity)
  have hdiff : 0 ≤ load exactDensity - load discreteDensity := by
    rw [← herr]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans hbounds.1
  have hden : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨?_, ?_, ?_, hbounds.1, hbounds.2⟩
  · exact div_pos hdpos hden
  · exact div_le_div_of_nonneg_right (sub_nonneg.mp hdiff) hden.le
  · simp only [capacity, herr, ← sub_div]
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hden)]
