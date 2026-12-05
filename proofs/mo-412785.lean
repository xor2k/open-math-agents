import OMAStatements.S_mo_412785
open OMA.S_mo_412785

theorem OMA.solution : type_of% @OMA.S_mo_412785.main := by
  classical
  intro n
  let toLine : Projections n → { L : Submodule ℂ (Ambient n) // Module.finrank ℂ L = 1 } :=
    fun P => ⟨P.val.range, P.property.2.2⟩
  have fixed (P : Projections n) {x : Ambient n} (hx : x ∈ P.val.range) :
      P.val x = x := by
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    simpa only [LinearMap.comp_apply] using DFunLike.congr_fun P.property.1 y
  have injective : Function.Injective toLine := by
    intro P Q h
    have hr : P.val.range = Q.val.range := congrArg Subtype.val h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    let d := P.val x - Q.val x
    have hd : d ∈ P.val.range := by
      apply Submodule.sub_mem
      · exact LinearMap.mem_range_self P.val x
      · rw [hr]
        exact LinearMap.mem_range_self Q.val x
    have hd' : d ∈ Q.val.range := hr ▸ hd
    have hz : inner ℂ d d = 0 := by
      change inner ℂ (P.val x - Q.val x) d = 0
      rw [inner_sub_left, P.property.2.1, Q.property.2.1, fixed P hd, fixed Q hd', sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have surjective : Function.Surjective toLine := by
    intro L
    let R : Ambient n →ₗ[ℂ] Ambient n := L.val.starProjection.toLinearMap
    have hR : R.range = L.val := L.val.range_starProjection
    have hId : R.comp R = R := by
      apply LinearMap.ext
      intro x
      exact Submodule.starProjection_eq_self_iff.mpr (L.val.starProjection_apply_mem x)
    refine ⟨⟨R, hId, L.val.inner_starProjection_left_eq_right, ?_⟩, ?_⟩
    · rw [hR]
      exact L.property
    · exact Subtype.ext hR
  let lines := Projectivization.equivSubmodule ℂ (Ambient n)
  refine ⟨(Equiv.ofBijective toLine ⟨injective, surjective⟩).trans lines.symm, ?_⟩
  intro P
  exact congrArg Subtype.val (lines.apply_symm_apply (toLine P))
