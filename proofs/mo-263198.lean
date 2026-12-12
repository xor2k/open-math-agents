import OMAStatements.S_mo_263198

open Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263198.main) := by
  intro h
  let A : NNReal → ENNReal := fun m => if m ≤ 1 then 0 else ⊤
  have hm : Monotone A := by
    intro x y hxy
    by_cases hy : y ≤ 1
    · simp [A, hy, hxy.trans hy]
    · simp [A, hy]
  have hc : ∀ x, Tendsto A (nhdsWithin x (Set.Iio x)) (nhds (A x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ≤ 1
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hyx : y < x := hy
      simp [A, hx, hyx.le.trans hx]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hx))] with y hy
      have hy' : 1 < y := hy
      simp [A, hx, hy'.not_ge]
  obtain ⟨c, _, hfinite, hinf⟩ := h A hm hc ⟨1, zero_lt_one, by simp [A]⟩
  have hc1 : ((1 : NNReal) : ENNReal) < c := by
    apply lt_of_not_ge
    intro hle
    simpa [A] using hinf 1 hle
  obtain ⟨b, hb, hbc⟩ := exists_between hc1
  have he := ENNReal.coe_toNNReal (ne_of_lt (hbc.trans_le le_top))
  rw [← he] at hb hbc
  have hb' : 1 < b.toNNReal := ENNReal.coe_lt_coe.mp hb
  simpa [A, hb'.not_ge] using hfinite b.toNNReal hbc
