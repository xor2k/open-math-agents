import OMAStatements.S_mo_337282

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v u

namespace OMA.Mo337282

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem pushout_shortExact {S : ShortComplex C} (hs : S.ShortExact)
    {A : C} (f : S.X₁ ⟶ A) :
    (OMA.S_mo_337282.extension S f).ShortExact := by
  let T := OMA.S_mo_337282.extension S f
  change T.ShortExact
  have : Mono S.f := hs.mono_f
  have hm : Mono T.f := by
    change Mono (pushout.inr S.f f)
    infer_instance
  have hleft : pushout.inl S.f f ≫ T.g = S.g := by
    apply pushout.inl_desc
  have : Epi (pushout.inl S.f f ≫ T.g) := by
    rw [hleft]
    exact hs.epi_g
  have : Epi T.g := epi_of_epi (pushout.inl S.f f) T.g
  refine { exact := T.exact_of_g_is_cokernel ?_, mono_f := hm, epi_g := inferInstance }
  apply CokernelCofork.IsColimit.ofπ' T.g T.zero
  intro B k hk
  have hz : S.f ≫ (pushout.inl S.f f ≫ k) = 0 := by
    rw [← Category.assoc, pushout.condition, Category.assoc]
    change f ≫ (T.f ≫ k) = 0
    rw [hk, comp_zero]
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hs.gIsCokernel _ hz
  change S.g ≫ l = pushout.inl S.f f ≫ k at hl
  refine ⟨l, ?_⟩
  apply pushout.hom_ext
  · rw [← Category.assoc, hleft, hl]
  · change T.f ≫ (T.g ≫ l) = T.f ≫ k
    rw [← Category.assoc, T.zero, zero_comp, hk]

variable [HasExt.{w} C]

private noncomputable def homToExt (X Y : C) : (X ⟶ Y) →+ Ext.{w} X Y 0 where
  toFun := Ext.mk₀
  map_zero' := Ext.mk₀_zero _ _
  map_add' := Ext.mk₀_add

private theorem ext_annihilated {G A : C} {k : ℕ} (ha : k • 𝟙 A = 0)
    (x : Ext.{w} G A 1) : (Ext.mk₀ (k • 𝟙 G)).comp x (zero_add 1) = 0 := by
  let m := (x.postcomp G (zero_add 1)).comp (homToExt G G)
  let l := (x.precomp A (add_zero 1)).comp (homToExt A A)
  change m (k • 𝟙 G) = 0
  rw [map_nsmul, show m (𝟙 G) = x from Ext.mk₀_id_comp x,
    ← show l (𝟙 A) = x from Ext.comp_mk₀_id x, ← map_nsmul, ha, map_zero]

private theorem boundary {S : ShortComplex C} (hs : S.ShortExact) (A : C)
    (hh : ∀ g : S.X₂ ⟶ A, g = 0)
    (he : ∀ x : Ext.{w} S.X₃ A 1,
      (Ext.mk₀ S.g).comp x (zero_add 1) = 0) :
    ∃ δ : (S.X₁ ⟶ A) ≃+ Ext.{w} S.X₃ A 1, ∀ f : S.X₁ ⟶ A,
      δ f = hs.extClass.comp (Ext.mk₀ f) (add_zero 1) ∧
      ∃ ht : (OMA.S_mo_337282.extension S f).ShortExact, ht.extClass = δ f := by
  let d := (hs.extClass.precomp A (add_zero 1)).comp (homToExt S.X₁ A)
  have hi : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).2
    intro f hf
    change hs.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 at hf
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hs A (Ext.mk₀ f) (add_zero 1) hf
    rw [← Ext.mk₀_addEquiv₀_apply y, Ext.mk₀_comp_mk₀] at hy
    have h := (Ext.mk₀_bijective S.X₁ A).1 hy
    simpa [hh (Ext.addEquiv₀ y)] using h.symm
  have hsur : Function.Surjective d := by
    intro x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hs A x (he x) (add_zero 1)
    refine ⟨Ext.addEquiv₀ y, ?_⟩
    change hs.extClass.comp (Ext.mk₀ (Ext.addEquiv₀ y)) (add_zero 1) = x
    rw [Ext.mk₀_addEquiv₀_apply, hy]
  refine ⟨AddEquiv.ofBijective d ⟨hi, hsur⟩, fun f => ⟨rfl, ?_⟩⟩
  let T := OMA.S_mo_337282.extension S f
  have ht : T.ShortExact := pushout_shortExact hs f
  let φ : S ⟶ T := ShortComplex.Hom.mk f (pushout.inl S.f f) (𝟙 S.X₃)
    (pushout.condition (f := S.f) (g := f)).symm (by
      rw [Category.comp_id]
      apply pushout.inl_desc)
  refine ⟨ht, ?_⟩
  change ht.extClass = hs.extClass.comp (Ext.mk₀ f) (add_zero 1)
  have h := hs.extClass_naturality ht φ
  change hs.extClass.comp (Ext.mk₀ f) (add_zero 1) =
    (Ext.mk₀ (𝟙 S.X₃)).comp ht.extClass (zero_add 1) at h
  rw [Ext.mk₀_id_comp] at h
  exact h.symm

end OMA.Mo337282

theorem OMA.solution : type_of% @OMA.S_mo_337282.main := by
  intro C _ _ _ R _ p n hp K G A ρ i hz hs
  have hcast : ((p ^ n : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, hp]
  have ha : (p ^ n) • 𝟙 A = 0 := by
    have h1 : (p ^ n) • (1 : R) = 0 := by rw [nsmul_one, hcast]
    have h2 : ρ ((p ^ n) • 1) = 0 := by rw [h1, map_zero]
    rw [map_nsmul, map_one, End.one_def] at h2
    exact h2
  have hv (f : G ⟶ A) : ((p ^ n) • 𝟙 G) ≫ f = 0 ∧ f = 0 := by
    have hz' : ((p ^ n) • 𝟙 G) ≫ f = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp,
        ← Category.comp_id f, ← Preadditive.comp_nsmul, ha, comp_zero]
    have : Epi ((p ^ n) • 𝟙 G) := hs.epi_g
    exact ⟨hz', (cancel_epi ((p ^ n) • 𝟙 G)).1 (hz'.trans comp_zero.symm)⟩
  exact ⟨hv, OMA.Mo337282.ext_annihilated ha,
    OMA.Mo337282.boundary hs A (fun f => (hv f).2) (OMA.Mo337282.ext_annihilated ha)⟩
