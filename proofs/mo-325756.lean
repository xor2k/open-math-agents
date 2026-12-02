import OMAStatements.S_mo_325756

theorem OMA.solution : type_of% @OMA.S_mo_325756.main := by
  intro K L M _ _ _ _ _ hL hM
  let : IsAlgClosed L := hL.isAlgClosed
  let : IsAlgClosed M := hM.isAlgClosed
  let f : L →ₐ[K] M := IsAlgClosed.lift
  have hcomp : f.toRingHom.comp (algebraMap K L) = algebraMap K M :=
    RingHom.ext f.commutes
  have hf : f.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (algebraMap K L) f.toRingHom
    rw [hcomp]
    exact fun x => Algebra.IsIntegral.isIntegral x
  -- An algebraically closed field admits no proper integral field extension.
  -- adapted from `OMA.solution` in mo-156686.lean
  exact ⟨AlgEquiv.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral f.toRingHom hf)⟩
