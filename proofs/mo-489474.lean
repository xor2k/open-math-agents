import OMAStatements.S_mo_489474

namespace OMA.S_mo_489474

noncomputable section

private abbrev N₄ : Subgroup (Spin3 × Circle) :=
  Subgroup.normalClosure {((-1 : Spin3), (-1 : Circle))}

private abbrev N₅ : Subgroup (Spin3 × Circle × Circle) :=
  Subgroup.normalClosure {((-1 : Spin3), (-1 : Circle), (-1 : Circle))}

private def removeTwist : (Spin3 × Circle × Circle) →* G4 where
  toFun x := (QuotientGroup.mk' N₄ (x.1, x.2.1), x.2.1⁻¹ * x.2.2)
  map_one' := by
    apply Prod.ext
    · exact (QuotientGroup.mk' N₄).map_one
    · exact inv_mul_cancel (1 : Circle)
  map_mul' x y := by
    apply Prod.ext
    · exact (QuotientGroup.mk' N₄).map_mul (x.1, x.2.1) (y.1, y.2.1)
    · change (x.2.1 * y.2.1)⁻¹ * (x.2.2 * y.2.2) =
        (x.2.1⁻¹ * x.2.2) * (y.2.1⁻¹ * y.2.2)
      rw [mul_inv_rev]
      ac_rfl

private def backward : G5 →* G4 :=
  QuotientGroup.lift N₅ removeTwist (by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    apply MonoidHom.mem_ker.mpr
    apply Prod.ext
    · exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_normalClosure (Set.mem_singleton _))
    · exact inv_mul_cancel _)

private def diagonal : (Spin3 × Circle) →* G5 where
  toFun x := QuotientGroup.mk' N₅ (x.1, x.2, x.2)
  map_one' := (QuotientGroup.mk' N₅).map_one
  map_mul' x y := (QuotientGroup.mk' N₅).map_mul (x.1, x.2, x.2) (y.1, y.2, y.2)

private def liftedDiagonal : ((Spin3 × Circle) ⧸ N₄) →* G5 :=
  QuotientGroup.lift N₄ diagonal (by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (Set.mem_singleton _))))

private def forward (x : G4) : G5 :=
  liftedDiagonal x.1 * QuotientGroup.mk' N₅ (1, 1, x.2)

private theorem forward_mk (q : Spin3) (z w : Circle) :
    forward (QuotientGroup.mk' N₄ (q, z), w) = QuotientGroup.mk' N₅ (q, z, z * w) := by
  change QuotientGroup.mk' N₅ (q, z, z) * QuotientGroup.mk' N₅ (1, 1, w) = _
  rw [← map_mul]
  simp

private def iso : G5 ≃ₜ* G4 where
  toFun := backward
  invFun := forward
  left_inv := by
    intro x
    obtain ⟨⟨q, z, w⟩, rfl⟩ := QuotientGroup.mk'_surjective N₅ x
    change forward (QuotientGroup.mk' N₄ (q, z), z⁻¹ * w) = _
    rw [forward_mk, mul_inv_cancel_left]
  right_inv := by
    rintro ⟨x, w⟩
    obtain ⟨⟨q, z⟩, rfl⟩ := QuotientGroup.mk'_surjective N₄ x
    rw [forward_mk]
    change (QuotientGroup.mk' N₄ (q, z), z⁻¹ * (z * w)) = _
    rw [inv_mul_cancel_left]
  map_mul' := backward.map_mul
  continuous_toFun := by
    apply (QuotientGroup.isQuotientMap_mk N₅).continuous_iff.mpr
    change Continuous (fun x : Spin3 × Circle × Circle =>
      (QuotientGroup.mk ((x.1, x.2.1) : Spin3 × Circle), x.2.1⁻¹ * x.2.2) : _ → G4)
    exact (QuotientGroup.continuous_mk.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_fst.comp continuous_snd).inv.mul (continuous_snd.comp continuous_snd))
  continuous_invFun := by
    have hc : Continuous liftedDiagonal := by
      apply (QuotientGroup.isQuotientMap_mk N₄).continuous_iff.mpr
      change Continuous (fun x : Spin3 × Circle =>
        (QuotientGroup.mk (x.1, x.2, x.2) : G5))
      exact QuotientGroup.continuous_mk.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
    exact (hc.comp continuous_fst).mul (QuotientGroup.continuous_mk.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))

end

end OMA.S_mo_489474

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489474.main) := by
  intro h
  exact h.false OMA.S_mo_489474.iso.symm
