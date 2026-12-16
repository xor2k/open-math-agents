import OMAStatements.S_mo_154174
open OMA.S_mo_154174

theorem conj_inj_aux (S : Type) [Group S] [IsSimpleGroup S] (hS : ¬ IsMulCommutative S) :
    Function.Injective (MulAut.conj (G := S)) := by
  have hc : Subgroup.center S = ⊥ := by
    rcases (Subgroup.center S).normal_of_characteristic |> IsSimpleGroup.eq_bot_or_eq_top_of_normal _ with h | h
    · exact h
    · exfalso; apply hS
      refine ⟨⟨fun a b => ?_⟩⟩
      have : b ∈ Subgroup.center S := h ▸ Subgroup.mem_top b
      exact (Subgroup.mem_center_iff.mp this a)
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro c hc'
  rw [← hc, Subgroup.mem_center_iff]
  intro g
  have := DFunLike.congr_fun (MonoidHom.mem_ker.mp hc') g
  simp [MulAut.conj_apply] at this
  calc g * c = c * g * c⁻¹ * c := by rw [this]
    _ = c * g := by group

theorem OMA.solution : type_of% @OMA.S_mo_154174.main := by
  intro S _ _ _ hS σ
  have hinj := conj_inj_aux S hS
  set C := Subgroup.centralizer ({σ} : Set (MulAut S)) with hC
  have memC : ∀ τ : MulAut S, τ ∈ C ↔ τ * σ = σ * τ := by
    intro τ; rw [hC, Subgroup.mem_centralizer_singleton_iff]
  have conj_mem : ∀ x : fixed σ, MulAut.conj (x : S) ∈ C := by
    intro x
    rw [memC]
    ext y
    have hx : σ (x : S) = x := x.2
    simp [MulAut.mul_apply, MulAut.conj_apply, hx]
  have conj_rel : ∀ (τ : MulAut S) (s : S), τ * MulAut.conj s * τ⁻¹ = MulAut.conj (τ s) := by
    intro τ s; ext y; simp [MulAut.mul_apply, MulAut.conj_apply]
  have inner_one : ∀ s : S, outerMap S (MulAut.conj s) = 1 := by
    intro s; rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact ⟨s, rfl⟩
  let f : C →* MulAut S ⧸ innerAut S := (outerMap S).comp C.subtype
  let H := f.range
  let inl : fixed σ →* C := ((MulAut.conj (G := S)).comp (fixed σ).subtype).codRestrict C conj_mem
  have inl_coe : ∀ x : fixed σ, ((inl x : C) : MulAut S) = MulAut.conj (x : S) := fun x => rfl
  have inl_injective : Function.Injective inl := by
    intro x y hxy
    have : MulAut.conj (x : S) = MulAut.conj (y : S) := by
      rw [← inl_coe, ← inl_coe, hxy]
    exact Subtype.ext (hinj this)
  let E : GroupExtension (fixed σ) C H :=
    { inl := inl
      rightHom := f.rangeRestrict
      inl_injective := inl_injective
      range_inl_eq_ker_rightHom := by
        ext τ
        rw [MonoidHom.mem_range, MonoidHom.mem_ker]
        constructor
        · rintro ⟨x, rfl⟩
          apply Subtype.ext
          exact inner_one (x : S)
        · intro h
          have h' : (τ : MulAut S) ∈ innerAut S := by
            have := congrArg Subtype.val h
            rw [← QuotientGroup.eq_one_iff]; exact this
          obtain ⟨s, hs⟩ := h'
          have hsfix : σ s = s := by
            have hc := (memC τ).mp τ.2
            rw [← hs] at hc
            apply hinj
            rw [← conj_rel, ← hc]; group
          exact ⟨⟨s, hsfix⟩, Subtype.ext hs⟩
      rightHom_surjective := f.rangeRestrict_surjective }
  have h1 : ∀ τ : MulAut S, outerMap S τ ∈ H ↔
      ∃ s : S, τ * σ * τ⁻¹ = MulAut.conj s * σ * (MulAut.conj s)⁻¹ := by
    intro τ
    constructor
    · rintro ⟨c, hc⟩
      have hc' : outerMap S (τ * (c : MulAut S)⁻¹) = 1 := by
        rw [map_mul, map_inv, ← hc]; exact mul_inv_cancel _
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hc'
      obtain ⟨s, hs⟩ := hc'
      refine ⟨s, ?_⟩
      have hτ : τ = MulAut.conj s * c := by rw [hs]; group
      have hcc := (memC c).mp c.2
      rw [hτ, mul_inv_rev, mul_assoc (MulAut.conj s) (c : MulAut S) σ, hcc]
      group
    · rintro ⟨s, hs⟩
      refine ⟨⟨(MulAut.conj s)⁻¹ * τ, ?_⟩, ?_⟩
      · rw [memC]
        have : (MulAut.conj s)⁻¹ * (τ * σ * τ⁻¹) * MulAut.conj s = σ := by rw [hs]; group
        calc (MulAut.conj s)⁻¹ * τ * σ = ((MulAut.conj s)⁻¹ * (τ * σ * τ⁻¹) * MulAut.conj s) * ((MulAut.conj s)⁻¹ * τ) := by group
          _ = _ := by rw [this]
      · show outerMap S ((MulAut.conj s)⁻¹ * τ) = outerMap S τ
        rw [map_mul, map_inv, inner_one, inv_one, one_mul]
  refine ⟨H, h1, ?_, E, fun x => rfl, fun τ => rfl, ?_⟩
  · intro a hσ τ
    rw [h1, hσ]
    simp_rw [conj_rel, MulAut.conj_apply, hinj.eq_iff, isConj_iff]
    constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩
  · intro t
    have hrt : ∀ h : H, E.rightHom (t h) = h := fun h => GroupExtension.Section.rightHom_section t h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨x, h⟩ ⟨y, k⟩ hxy
      simp only at hxy
      have hhk : h = k := by
        have := congrArg E.rightHom hxy
        rwa [map_mul, map_mul, E.rightHom_inl, E.rightHom_inl, one_mul, one_mul, hrt, hrt] at this
      subst hhk
      have := E.inl_injective (mul_right_cancel hxy)
      rw [this]
    · intro e
      have hm : e * (t (E.rightHom e))⁻¹ ∈ E.rightHom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hrt, mul_inv_cancel]
      rw [← E.range_inl_eq_ker_rightHom] at hm
      obtain ⟨x, hx⟩ := hm
      refine ⟨(x, E.rightHom e), ?_⟩
      simp only [hx, inv_mul_cancel_right]
    · intro h y
      have := congrArg Subtype.val (E.inl_conjAct_comm (e := t h) (n := y))
      apply hinj
      rw [← conj_rel]
      exact this
    · intro h k
      have hm : t h * t k * (t (h * k))⁻¹ ∈ E.rightHom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hrt, hrt, hrt, mul_inv_cancel]
      rw [← E.range_inl_eq_ker_rightHom] at hm
      obtain ⟨z, hz⟩ := hm
      refine ⟨z, hz, fun x y => ?_⟩
      rw [map_mul, map_mul, E.inl_conjAct_comm, hz]
      group
