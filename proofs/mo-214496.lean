import OMAStatements.S_mo_214496

open Set OMA.S_mo_214496

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_214496.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k t₀ t s horigin _ hmeet
    obtain ⟨hox, hoy⟩ := Prod.ext_iff.mp horigin
    obtain ⟨hmx, hmy⟩ := Prod.ext_iff.mp hmeet
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [first, second, vertex] at hox hoy hmx hmy <;>
      apply Prod.ext <;>
      norm_num [first, vertex] <;>
      linarith only [hox, hoy, hmx, hmy]
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [first, second, vertex, h20, h21, Prod.ext_iff]
  · norm_num [inTriangle, first, second, mem_Icc, Prod.ext_iff]
  · intro α β T P Q x
    constructor
    · rintro ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩
      exact ⟨p, hp, q, hq, hpx.trans hqx.symm, hpx⟩
    · rintro ⟨p, hp, q, hq, hpq, hpx⟩
      exact ⟨⟨p, hp, hpx⟩, ⟨q, hq, hpq.symm.trans hpx⟩⟩
  · intro α β T hT P Q
    exact Set.image_inter hT
  · intro V W _ _ _ _ T P y
    constructor
    · intro h p hp
      exact h (T p) ⟨p, hp, rfl⟩
    · intro h w hw
      obtain ⟨p, hp, rfl⟩ := hw
      exact h p hp
