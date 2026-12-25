import OMAStatements.S_mo_255776
import Mathlib

open OMA.S_mo_255776

theorem OMA.solution : type_of% @OMA.S_mo_255776.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Locally trivial fibration properties
    intro X Y F _ _ _ f hcf hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Every fiber is homeomorphic to F
      intro y
      obtain ⟨U, _, hyU, φ, hφ⟩ := hlt.triv y
      let toF : { x : X // f x = y } → F := fun x => (φ ⟨x.val, by rw [x.property]; exact hyU⟩).2
      let invF : F → { x : X // f x = y } := fun z =>
        ⟨(φ.symm (⟨y, hyU⟩, z)).val, by
          have := hφ (φ.symm (⟨y, hyU⟩, z))
          rw [φ.apply_symm_apply] at this
          exact this.symm⟩
      have hcont_to : Continuous toF := by
        have hinj : Continuous (fun x : { x : X // f x = y } =>
            (⟨x.val, by rw [x.property]; exact hyU⟩ : { x : X // f x ∈ U })) :=
          continuous_subtype_val.subtype_mk _
        exact continuous_snd.comp (φ.continuous.comp hinj)
      have hcont_inv : Continuous invF := by
        have hp : Continuous (fun z : F => ((⟨y, hyU⟩ : U), z)) :=
          continuous_const.prodMk continuous_id
        exact (continuous_subtype_val.comp (φ.symm.continuous.comp hp)).subtype_mk _
      refine ⟨{
        toFun := toF
        invFun := invF
        left_inv := fun x => by
          ext
          have h1 : (φ ⟨x.val, by rw [x.property]; exact hyU⟩).1 = ⟨y, hyU⟩ :=
            Subtype.ext ((hφ ⟨x.val, by rw [x.property]; exact hyU⟩).trans x.property)
          have hpair : φ ⟨x.val, by rw [x.property]; exact hyU⟩ = (⟨y, hyU⟩, toF x) :=
            Prod.ext h1 rfl
          change (φ.symm (⟨y, hyU⟩, toF x)).val = x.val
          rw [← hpair, φ.symm_apply_apply]
        right_inv := fun z => by
          change (φ ⟨(φ.symm (⟨y, hyU⟩, z)).val, _⟩).2 = z
          have hsub : (⟨(φ.symm (⟨y, hyU⟩, z)).val, (φ.symm (⟨y, hyU⟩, z)).property⟩ :
              { x : X // f x ∈ U }) = φ.symm (⟨y, hyU⟩, z) := rfl
          rw [show (⟨(φ.symm (⟨y, hyU⟩, z)).val, _⟩ : { x : X // f x ∈ U }) =
              φ.symm (⟨y, hyU⟩, z) from Subtype.ext rfl, φ.apply_symm_apply]
        continuous_toFun := hcont_to
        continuous_invFun := hcont_inv
      }⟩
    · -- f is an open map
      intro O hO
      rw [isOpen_iff_forall_mem_open]
      rintro y ⟨x, hxO, rfl⟩
      obtain ⟨U, hUopen, hfxU, φ, hφ⟩ := hlt.triv (f x)
      let O' : Set { t : X // f t ∈ U } := Subtype.val ⁻¹' O
      have hO'_open : IsOpen O' := hO.preimage continuous_subtype_val
      have himg_open : IsOpen (φ '' O') := φ.isOpenMap O' hO'_open
      have hproj_open : IsOpen (Prod.fst '' (φ '' O')) := isOpenMap_fst _ himg_open
      let V : Set Y := Subtype.val '' (Prod.fst '' (φ '' O'))
      refine ⟨V, ?_, hUopen.isOpenMap_subtype_val _ hproj_open, ?_⟩
      · rintro _ ⟨u, ⟨p, ⟨t, htO, rfl⟩, rfl⟩, rfl⟩
        exact ⟨t.val, htO, (hφ t).symm⟩
      · refine ⟨(φ ⟨x, hfxU⟩).1, ⟨φ ⟨x, hfxU⟩, ⟨⟨x, hfxU⟩, hxO, rfl⟩, rfl⟩, hφ ⟨x, hfxU⟩⟩
    · -- Surjectivity when F is nonempty
      intro ⟨z⟩ y
      obtain ⟨U, _, hyU, φ, hφ⟩ := hlt.triv y
      refine ⟨(φ.symm (⟨y, hyU⟩, z)).val, ?_⟩
      have := hφ (φ.symm (⟨y, hyU⟩, z))
      rw [φ.apply_symm_apply] at this
      exact this.symm
    · -- Restriction to open base subset W
      intro W hW
      refine ⟨fun ⟨y, hyW⟩ => ?_⟩
      obtain ⟨U, hUopen, hyU, φ, hφ⟩ := hlt.triv y
      let UW : Set W := Subtype.val ⁻¹' U
      have hUW_open : IsOpen UW := hUopen.preimage continuous_subtype_val
      let toP : { x : { t : X // f t ∈ W } // (⟨f x.val, x.property⟩ : W) ∈ UW } → UW × F :=
        fun x => (⟨⟨f x.val.val, x.val.property⟩, x.property⟩, (φ ⟨x.val.val, x.property⟩).2)
      let invP : UW × F → { x : { t : X // f t ∈ W } // (⟨f x.val, x.property⟩ : W) ∈ UW } :=
        fun p =>
          let x := φ.symm (⟨p.1.val.val, p.1.property⟩, p.2)
          have hfx : f x.val = p.1.val.val := by
            have := hφ x
            rw [φ.apply_symm_apply] at this
            exact this.symm
          ⟨⟨x.val, by rw [hfx]; exact p.1.val.property⟩, by change f x.val ∈ U; rw [hfx]; exact p.1.property⟩
      refine ⟨UW, hUW_open, hyU, {
        toFun := toP
        invFun := invP
        left_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext
          have h1 : (φ ⟨x.val.val, x.property⟩).1 = ⟨f x.val.val, x.property⟩ :=
            Subtype.ext (hφ ⟨x.val.val, x.property⟩)
          have hpair : (⟨f x.val.val, x.property⟩, (φ ⟨x.val.val, x.property⟩).2) =
              φ ⟨x.val.val, x.property⟩ := Prod.ext h1.symm rfl
          change (φ.symm (⟨f x.val.val, x.property⟩, (φ ⟨x.val.val, x.property⟩).2)).val = x.val.val
          rw [hpair, φ.symm_apply_apply]
        right_inv := fun ⟨⟨⟨w, hw⟩, hwU⟩, z⟩ => by
          dsimp only [toP, invP]
          have hfx : f (φ.symm (⟨w, hwU⟩, z)).val = w := by
            have := hφ (φ.symm (⟨w, hwU⟩, z))
            rw [φ.apply_symm_apply] at this
            exact this.symm
          refine Prod.ext (Subtype.ext (Subtype.ext hfx)) ?_
          exact (congrArg (fun q => (φ q).2) (Subtype.ext rfl :
            (⟨(φ.symm (⟨w, hwU⟩, z)).val, _⟩ : { t : X // f t ∈ U }) =
            φ.symm (⟨w, hwU⟩, z))).trans
            (congrArg Prod.snd (φ.apply_symm_apply (⟨w, hwU⟩, z)))
        continuous_toFun := by
          have hc1 : Continuous (fun x :
              { x : { t : X // f t ∈ W } // (⟨f x.val, x.property⟩ : W) ∈ UW } =>
              (⟨x.val.val, x.property⟩ : { t : X // f t ∈ U })) :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          have hc2 : Continuous (fun x :
              { x : { t : X // f t ∈ W } // (⟨f x.val, x.property⟩ : W) ∈ UW } =>
              (⟨⟨f x.val.val, x.val.property⟩, x.property⟩ : UW)) := by
            have hcf' : Continuous (fun x :
                { x : { t : X // f t ∈ W } // (⟨f x.val, x.property⟩ : W) ∈ UW } =>
                f x.val.val) :=
              hcf.comp (continuous_subtype_val.comp continuous_subtype_val)
            exact (hcf'.subtype_mk _).subtype_mk _
          exact hc2.prodMk (continuous_snd.comp (φ.continuous.comp hc1))
        continuous_invFun := by
          have hc_pair : Continuous (fun p : UW × F =>
              ((⟨p.1.val.val, p.1.property⟩ : U), p.2)) :=
            ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
              continuous_snd
          have hc_x := continuous_subtype_val.comp (φ.symm.continuous.comp hc_pair)
          exact (hc_x.subtype_mk _).subtype_mk _
      }, fun x => rfl⟩
  · -- (2) Proper map has closed range and open complement
    intro X Y _ _ f hprop
    have hcl : IsClosed (Set.range f) := hprop.isClosedMap.isClosed_range
    exact ⟨hcl, hcl.isOpen_compl⟩
  · -- (3) Connected base + nonempty X + proper + open => surjective
    intro X Y _ _ _ ⟨x0⟩ f hprop hopen
    have hclopen : IsClopen (Set.range f) :=
      ⟨hprop.isClosedMap.isClosed_range, hopen.isOpen_range⟩
    have huniv : Set.range f = Set.univ :=
      hclopen.eq_univ ⟨f x0, x0, rfl⟩
    intro y
    have hy : y ∈ Set.range f := by rw [huniv]; trivial
    exact hy
