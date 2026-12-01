import OMAStatements.S_mo_164532

open OMA.S_mo_164532

open scoped BigOperators

private theorem block_single {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Module.End K V)) (j : Fin n) (v : V) :
    operatorBlock M (Pi.single j v) = fun i => M i j v := by
  funext i
  change operatorRow (M i) (Pi.single j v) = M i j v
  exact LinearMap.lsum_piSingle K (fun _ => V) K (M i) j v

theorem OMA.solution : type_of% @OMA.S_mo_164532.main := by
  intro K V _ _ _ m n M
  let row := LinearMap.lsum K (fun _ : Fin m => V) K (M := V)
  let p := LinearMap.range (operatorBlock M)
  -- The equations on individual columns express vanishing on the range.
  have hrow (x : Fin m → Module.End K V) :
      (∀ j : Fin n, ∀ v : V, ∑ i, x i (M i j v) = 0) ↔ p ≤ (row x).ker := by
    change _ ↔ (operatorBlock M).range ≤ (LinearMap.lsum K (fun _ => V) K x).ker
    rw [LinearMap.range_le_ker_iff, LinearMap.pi_ext_iff]
    simp only [LinearMap.comp_apply, block_single, LinearMap.lsum_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.zero_apply]
  let lift (x : LeftSolutions M) := p.liftQ (row x.val) ((hrow _).mp x.property)
  have lift_comp (x : LeftSolutions M) : (lift x).comp p.mkQ = row x.val :=
    p.liftQ_mkQ _ _
  let back (f : ((Fin m → V) ⧸ p) →ₗ[K] V) : LeftSolutions M :=
    ⟨row.symm (f.comp p.mkQ), (hrow _).mpr (by
      rw [LinearEquiv.apply_symm_apply]
      intro y hy
      have hy' : p.mkQ y = 0 := LinearMap.mem_ker.mp (p.ker_mkQ.symm ▸ hy)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hy', map_zero])⟩
  refine ⟨⟨lift, back, ?_, ?_⟩, lift_comp⟩
  · intro x
    apply Subtype.ext
    change row.symm ((lift x).comp p.mkQ) = x.val
    rw [lift_comp, LinearEquiv.symm_apply_apply]
  · intro f
    -- adapted from `OAI.DerivedBar.Balanced.insert_descend` in proofs/mo-438166.R1.H2.lean
    apply p.linearMap_qext
    rw [lift_comp]
    exact row.apply_symm_apply _
