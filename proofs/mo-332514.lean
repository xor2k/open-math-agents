import OMAStatements.S_mo_332514

open scoped ExteriorAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ b
  constructor
  · intro f
    -- adapted from `top_exterior_map` in proofs/mo-311151.lean
    let s : Set.powersetCard (Fin n) n :=
      Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono (id : Fin n → Fin n) strictMono_id)
    have hs (t : Set.powersetCard (Fin n) n) : t = s := by
      have h (u : Set.powersetCard (Fin n) n) : u.val = Finset.univ :=
        Finset.eq_univ_of_card u.val (by simp)
      exact Subtype.ext ((h t).trans (h s).symm)
    have hcoord (v : Fin n → M) :
        (b.exteriorPower n).repr (exteriorPower.ιMulti R n v) s = b.det v := by
      rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
        Module.Basis.det_apply, ← Matrix.det_transpose (b.toMatrix v)]
      congr 1
      ext i j
      simp [s, Module.Basis.coord_apply, Module.Basis.toMatrix_apply]
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    apply (b.exteriorPower n).repr.injective
    apply Finsupp.ext
    intro t
    rw [hs t]
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul, hcoord, Module.Basis.det_comp]
  · intro S _ φ A
    exact Matrix.GeneralLinearGroup.map_det φ A
