import OMAStatements.S_mo_352357

open OMA.S_mo_352357

theorem OMA.solution : type_of% @OMA.S_mo_352357.main := by
  intro R _ nonsingular extending a
  have mem_ann {b x : Rᵐᵒᵖ} : x ∈ annihilator b ↔ x * b = 0 := by
    rfl
  obtain ⟨K, L, hcompl, hess⟩ := extending (annihilator a)
  -- Pulling back the essential annihilator along right multiplication by x gives
  -- an essential annihilator of x * a.
  have hK : K ≤ annihilator a := by
    intro x hx
    apply mem_ann.mpr
    apply nonsingular
    refine ⟨le_top, ?_⟩
    intro J _ hJ
    let m : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.id.smulRight x
    let Jx : Ideal Rᵐᵒᵖ := Submodule.map m J
    have hJxK : Jx ≤ K := by
      intro z hz
      obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hz
      exact K.mul_mem_left y hx
    by_cases hJx : Jx = ⊥
    · obtain ⟨y, hyJ, hy0⟩ := J.ne_bot_iff.mp hJ
      have hymem : m y ∈ Jx := Submodule.mem_map_of_mem hyJ
      rw [hJx] at hymem
      have hyx : y * x = 0 := by
        change m y = 0
        simpa only [Submodule.mem_bot] using hymem
      exact ⟨y, hyJ, mem_ann.mpr (by rw [← mul_assoc, hyx, zero_mul]), hy0⟩
    · obtain ⟨z, hzJx, hza, hz0⟩ := hess.2 Jx hJxK hJx
      obtain ⟨y, hyJ, hyz⟩ := Submodule.mem_map.mp hzJx
      change y * x = z at hyz
      refine ⟨y, hyJ, mem_ann.mpr ?_, ?_⟩
      · rw [← mul_assoc, hyz]
        exact mem_ann.mp hza
      · intro hy0
        apply hz0
        rw [← hyz, hy0, zero_mul]
  -- The K-component of 1 acts as a right identity on K.
  have hone : (1 : Rᵐᵒᵖ) ∈ K ⊔ L := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp hone
  have he_mul (x : Rᵐᵒᵖ) (hx : x ∈ K) : x = x * e := by
    have hxsum : x * e + x * f = x := by rw [← mul_add, hef, mul_one]
    have hxfK : x * f ∈ K := by
      apply (K.add_mem_iff_right (K.mul_mem_left x he)).mp
      rwa [hxsum]
    have hxfmem : x * f ∈ (⊥ : Ideal Rᵐᵒᵖ) :=
      hcompl.disjoint.le_bot ⟨hxfK, L.mul_mem_left x hf⟩
    have hxf : x * f = 0 := by
      simpa only [Submodule.mem_bot] using hxfmem
    simpa only [hxf, add_zero] using hxsum.symm
  refine ⟨e, (he_mul e he).symm, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    exact ⟨x, he_mul x (hess.1 (mem_ann.mpr hx))⟩
  · rintro ⟨y, rfl⟩
    exact mem_ann.mp (hK (K.mul_mem_left y he))
