import OMAStatements.S_mo_83193

open Module Submodule
open OMA.S_mo_83193

theorem OMA.solution : type_of% @OMA.S_mo_83193.main := by
  intro K V _ _ _ _ A B W hA hB hdim
  constructor
  · set S := A ⊓ B with hS
    set T := A ⊔ B with hT
    obtain ⟨D, hD⟩ := Submodule.exists_isCompl T
    have hWS : W ≤ S := le_inf hA hB
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
    have h2 := Submodule.finrank_add_eq_of_isCompl hD
    have h3 := Submodule.finrank_quotient_add_finrank (W.comap S.subtype)
    have h4 : finrank K (W.comap S.subtype) = finrank K W :=
      (Submodule.comapSubtypeEquivOfLe hWS).finrank_eq
    have hq : finrank K (S ⧸ W.comap S.subtype) = finrank K D := by
      rw [← hS, ← hT] at h1; omega
    let f : (S ⧸ W.comap S.subtype) ≃ₗ[K] D := LinearEquiv.ofFinrankEq _ _ hq
    let g : S →ₗ[K] D := f.toLinearMap ∘ₗ (W.comap S.subtype).mkQ
    have hST : S ≤ T := inf_le_left.trans le_sup_left
    obtain ⟨g', hg'⟩ := LinearMap.exists_extend (p := S.comap T.subtype)
      (g ∘ₗ (Submodule.comapSubtypeEquivOfLe hST).toLinearMap)
    let ψ : V →ₗ[K] V := D.subtype ∘ₗ g' ∘ₗ T.projectionOnto D hD
    have hψD : ∀ v, ψ v ∈ D := fun v => (g' _).2
    have hψ0 : ∀ v ∈ D, ψ v = 0 := by
      intro v hv
      have : T.projectionOnto D hD v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hD).mpr hv
      simp [ψ, this]
    have hψS : ∀ s : S, ψ s = (g s : V) := by
      intro s
      have hs : (s : V) ∈ T := hST s.2
      have p : T.projectionOnto D hD (s : V) = ⟨s, hs⟩ :=
        Submodule.projectionOnto_apply_left hD ⟨s, hs⟩
      have := LinearMap.congr_fun hg' ⟨⟨s, hs⟩, s.2⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
      change (g' (T.projectionOnto D hD (s : V)) : V) = _
      rw [p, this]
      rfl
    have hψψ : ∀ v, ψ (ψ v) = 0 := fun v => hψ0 _ (hψD v)
    have hgW : ∀ s : S, g s = 0 ↔ (s : V) ∈ W := by
      intro s
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _ f.injective,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply]
    have hψW : ∀ w ∈ W, ψ w = 0 := by
      intro w hw
      have := hψS ⟨w, hWS hw⟩
      rw [(hgW ⟨w, hWS hw⟩).mpr hw] at this
      exact this
    refine ⟨ψ, LinearMap.ext hψψ, hψW, fun t => ?_⟩
    have hb : Function.Bijective (LinearMap.id + t • ψ : V →ₗ[K] V) := by
      have inv : ∀ s : K, s + t = 0 → ∀ v,
          (LinearMap.id + s • ψ : V →ₗ[K] V) ((LinearMap.id + t • ψ : V →ₗ[K] V) v) = v := by
        intro s hs v
        simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, map_add,
          map_smul, hψψ, smul_zero, add_zero]
        rw [add_assoc, ← add_smul, hs, zero_smul, add_zero]
      have inj : Function.Injective (LinearMap.id + t • ψ : V →ₗ[K] V) := by
        intro x y h
        have := congrArg (LinearMap.id + (-t) • ψ : V →ₗ[K] V) h
        rwa [inv (-t) (neg_add_cancel t), inv (-t) (neg_add_cancel t)] at this
      exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
    have hWm : W ≤ B.map (LinearMap.id + t • ψ) := by
      intro w hw
      exact ⟨w, hB hw, by simp [hψW w hw]⟩
    refine ⟨hb, hWm, ?_, fun ht => le_antisymm ?_ (le_inf hA hWm)⟩
    · exact (Submodule.equivMapOfInjective _ hb.1 B).finrank_eq.symm
    · rintro x ⟨hxA, b, hbB, rfl⟩
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply] at hxA ⊢
      have htψ : t • ψ b ∈ T := by
        have : t • ψ b = (b + t • ψ b) - b := by abel
        rw [this]
        exact T.sub_mem (le_sup_left (a := A) hxA) (le_sup_right (b := B) hbB)
      have h0 : t • ψ b = 0 :=
        Submodule.disjoint_def.mp hD.disjoint _ htψ (D.smul_mem t (hψD b))
      have hψb : ψ b = 0 := (smul_eq_zero.mp h0).resolve_left ht
      rw [h0, add_zero] at hxA ⊢
      have hbS : b ∈ S := ⟨hxA, hbB⟩
      have := hψS ⟨b, hbS⟩
      rw [show ψ ((⟨b, hbS⟩ : S) : V) = 0 from hψb] at this
      exact (hgW ⟨b, hbS⟩).mp (Subtype.ext this.symm)
  · 
    let e : {C : Submodule K V // W ≤ C} ≃o Submodule K (V ⧸ W) :=
      (Submodule.comapMkQRelIso W).symm
    refine ⟨e, fun C => ?_⟩
    have hC : (e C).comap W.mkQ = C.1 := by
      have := (Submodule.comapMkQRelIso W).apply_symm_apply C
      exact congrArg Subtype.val this
    have e' : e C = C.1.map W.mkQ := by
      rw [← hC, Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective W)]
    have h3 := Submodule.finrank_quotient_add_finrank (W.comap C.1.subtype)
    have h4 : finrank K (W.comap C.1.subtype) = finrank K W :=
      (Submodule.comapSubtypeEquivOfLe C.2).finrank_eq
    have h5 : finrank K (C.1.map W.mkQ) = finrank K (C.1 ⧸ W.comap C.1.subtype) := by
      let l : C.1 →ₗ[K] V ⧸ W := W.mkQ ∘ₗ C.1.subtype
      have hr : LinearMap.range l = C.1.map W.mkQ := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      have hk : LinearMap.ker l = W.comap C.1.subtype := by
        rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      rw [← hr, ← hk]
      exact l.quotKerEquivRange.finrank_eq.symm
    rw [e', h5]; omega
