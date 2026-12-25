import OMAStatements.S_mo_491178

open OMA.S_mo_491178

theorem OMA.solution : type_of% @OMA.S_mo_491178.main := by
  intro l hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Sylow l-subgroup with index coprime to l
    intro G _ _
    let P : Sylow l G := default
    exact ⟨P.toSubgroup, P.isPGroup', P.not_dvd_index⟩
  · -- Part 2: tower multiplicativity of l-prime degree
    intro K F E _ _ _ _ _ _ _ _ _
    rw [← Module.finrank_mul_finrank K F E]
    constructor
    · intro h
      exact ⟨fun hF => h (dvd_mul_of_dvd_left hF _), fun hE => h (dvd_mul_of_dvd_right hE _)⟩
    · rintro ⟨hF, hE⟩ hmul
      rcases hl.out.dvd_mul.mp hmul with h1 | h2
      · exact hF h1
      · exact hE h2
  · -- Part 3: stability of l-prime degrees under finite products
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp only [Finset.prod_empty]
      exact hl.out.not_dvd_one
    · intro a t hat ih hs hmul
      rw [Finset.prod_insert hat] at hmul
      rcases hl.out.dvd_mul.mp hmul with ha | ht
      · exact hs a (Finset.mem_insert_self a t) ha
      · exact ih (fun d hd => hs d (Finset.mem_insert_of_mem hd)) ht
  · -- Part 4: coprimality of an l-prime degree with any l-power degree
    intro d n hd
    exact (hl.out.coprime_iff_not_dvd.mpr hd).symm.pow_right n
