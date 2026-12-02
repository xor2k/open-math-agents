import OMAStatements.S_mo_338374

open OMA.S_mo_338374

/-- A split extension inherits a split series from its kernel and quotient. -/
private theorem splitSeries_extension {Q : GrpCat.{0}} (hQ : HasSplitSeries Q) :
    ∀ {G : GrpCat.{0}} (p : G →* Q) (s : Q →* G),
      Function.RightInverse s p → HasSplitSeries (GrpCat.of p.ker) → HasSplitSeries G := by
  induction hQ with
  | simple Q hfin hsimple =>
      intro G p s hs hker
      exact HasSplitSeries.peel p s hs hfin hsimple hker
  | @iso Q R e _ ih =>
      intro G p s hs hker
      let p' : G →* Q := e.symm.toMonoidHom.comp p
      refine ih p' (s.comp e.toMonoidHom) (fun x => ?_) ?_
      · change e.symm (p (s (e x))) = x
        rw [hs (e x), e.symm_apply_apply]
      · exact hker.iso (H := GrpCat.of p'.ker)
          (MulEquiv.subgroupCongr (p.ker_mulEquiv_comp e.symm).symm)
  | @peel Q S q t ht hfin hsimple _ ih =>
      intro G p s hs hker
      let u : G →* S := q.comp p
      refine HasSplitSeries.peel u (s.comp t) (fun x => ?_) hfin hsimple ?_
      · change q (p (s (t x))) = x
        rw [hs (t x)]
        exact ht x
      -- Restrict the split projection to the preimage of the next kernel.
      let p₀ : u.ker →* q.ker := (p.domRestrict u.ker).codRestrict q.ker fun x => x.property
      let s₀ : q.ker →* u.ker := (s.domRestrict q.ker).codRestrict u.ker fun x => by
        change q (p (s x)) = 1
        rw [hs (x : Q)]
        exact x.property
      refine ih p₀ s₀ (fun x => Subtype.ext (hs (x : Q))) ?_
      have hle : p.ker ≤ u.ker := by
        intro x hx
        change q (p x) = 1
        rw [MonoidHom.mem_ker.mp hx, map_one]
      have hk : p₀.ker = p.ker.subgroupOf u.ker := by
        exact (MonoidHom.ker_codRestrict (p.domRestrict u.ker) q.ker fun x => x.property).trans
          (MonoidHom.ker_domRestrict u.ker p)
      exact hker.iso (H := GrpCat.of p₀.ker)
        ((MulEquiv.subgroupCongr hk).trans (Subgroup.subgroupOfEquivOfLe hle)).symm

/-- The image of a section complements the kernel of the projection. -/
private theorem section_complements_kernel {G Q : GrpCat.{0}} (p : G →* Q) (s : Q →* G)
    (hs : Function.RightInverse s p) : p.ker.IsComplement' s.range := by
  apply Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mpr
  intro g
  refine ⟨⟨s (p g), ⟨p g, rfl⟩⟩, ?_, ?_⟩
  · change p (g * (s (p g))⁻¹) = 1
    rw [map_mul, map_inv, hs (p g), mul_inv_cancel]
  · rintro ⟨_, x, rfl⟩ hx
    change p (g * (s x)⁻¹) = 1 at hx
    rw [map_mul, map_inv, hs x, mul_inv_eq_one] at hx
    exact Subtype.ext (congrArg s hx.symm)

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by
  intro G
  constructor
  · intro h
    induction h with
    | simple G hfin hsimple => exact HasSplitSeries.simple G hfin hsimple
    | iso e _ ih => exact HasSplitSeries.iso e ih
    | @semidirect H K φ _ _ ihH ihK =>
        let p : H ⋊[φ] K →* K := SemidirectProduct.rightHom
        let s : K →* H ⋊[φ] K := SemidirectProduct.inr
        let e : H ≃* p.ker :=
          (MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := φ))).trans
            (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)
        exact splitSeries_extension ihK p s SemidirectProduct.rightHom_inr
          (ihH.iso (H := GrpCat.of p.ker) e)
  · intro h
    induction h with
    | simple G hfin hsimple => exact Generated.simple G hfin hsimple
    | iso e _ ih => exact Generated.iso e ih
    | @peel G S p s hs hfin hsimple _ ih =>
        have hRange : Generated (GrpCat.of s.range) :=
          (Generated.simple S hfin hsimple).iso (MonoidHom.ofLeftInverse hs)
        exact (Generated.semidirect _ ih hRange).iso
          (SemidirectProduct.mulEquivSubgroup (section_complements_kernel p s hs))
