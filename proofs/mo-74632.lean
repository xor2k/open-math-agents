import OMAStatements.S_mo_74632

open scoped BigOperators
open Submodule OMA.S_mo_74632

theorem OMA.solution : type_of% @OMA.S_mo_74632.main := by
  classical
  intro k m n A hk G M L
  constructor
  · -- Smith normal form gives a basis of the integer congruence lattice.
    obtain ⟨r, smith⟩ := L.smithNormalForm (Pi.basisFun ℤ (Fin n))
    exact ⟨r, ⟨smith.bN⟩⟩
  · intro r b u
    let B : Matrix (Fin m) (Fin n) (ZMod k) := A.map fun z => (z : ZMod k)
    let f := B.mulVecLin
    -- Reduction commutes with matrix multiplication.
    have commute (x : Fin n → ℤ) :
        f (reduceVector k n x) = reduceVector k m (A.mulVecLin x) := by
      funext i
      simp [f, B, Matrix.mulVec, dotProduct, reduceVector]
    have mem_lattice (x : Fin n → ℤ) : x ∈ L ↔ reduceVector k n x ∈ LinearMap.ker f := by
      change reduceVector k m (A.mulVecLin x) = 0 ↔ f (reduceVector k n x) = 0
      rw [commute]
    -- adapted from `kernel_formula` in mo-132242.lean
    have orthogonal : (∀ v ∈ M, ∑ j, v j * u j = 0) ↔ u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      constructor
      · intro h
        funext i
        exact h (G i) (subset_span (Set.mem_range_self i))
      · intro h
        let pairing := (dotProductBilin (ZMod k) (ZMod k)).flip u
        have hspan : M ≤ LinearMap.ker pairing := by
          apply span_le.mpr
          rintro _ ⟨i, rfl⟩
          exact congrFun h i
        exact fun v hv => hspan hv
    rw [orthogonal]
    constructor
    · intro hu
      -- adapted from `reduce_surjective` in mo-194894.lean
      let x : Fin n → ℤ := fun j => ZMod.cast (u j)
      have hx : reduceVector k n x = u := funext fun j => ZMod.intCast_zmod_cast (u j)
      let y : L := ⟨x, (mem_lattice x).2 (hx.symm ▸ hu)⟩
      let g : L →ₗ[ℤ] (Fin n → ZMod k) := (reduceVector k n).comp L.subtype
      have hy : g y = u := hx
      rw [← hy, ← b.sum_repr y, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul]
      exact zsmul_mem (subset_span (Set.mem_range_self i)) _
    · intro hu
      have hspan :
          span (ZMod k) (Set.range fun i => reduceVector k n (b i).val) ≤ LinearMap.ker f := by
        apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact (mem_lattice _).1 (b i).property
      exact hspan hu
