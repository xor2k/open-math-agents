import OMAStatements.S_mo_406194
open CategoryTheory OMA.S_mo_406194
namespace OMA_Helpers

variable {C D : Chains}

lemma commute (f : C ⟶ D) (i j : ℕ) (x : C.X i) :
    D.d i j (f.f i x) = f.f j (C.d i j x) := by
  exact congrArg (fun u : C.X i ⟶ D.X j => u x) (f.comm i j)

lemma back (e : HomotopyEquiv C D) (n : ℕ) (z : C.X n)
    (hz : C.d n (n-1) z = 0) :
    ∃ t : C.X (n+1), e.inv.f n (e.hom.f n z) = z + C.d (n+1) n t := by
  let h := e.homotopyHomInvId
  refine ⟨h.hom n (n+1) z, ?_⟩
  have H := h.comm n
  rw [dNext_nat, prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)] at H
  have E := congrArg (fun u : C.X n ⟶ C.X n => u z) H
  change e.inv.f n (e.hom.f n z) =
    h.hom (n-1) n (C.d n (n-1) z) + C.d (n+1) n (h.hom n (n+1) z) + z at E
  rw [hz, map_zero, zero_add, add_comm] at E
  exact E

lemma section_exists {R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (d : M →ₗ[R] N) (hp : HasProjectiveImage d) :
    ∃ s : d.range →+ M, ∀ y, d (s y) = y.val := by
  let : Module.Projective R d.range := hp
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      intro y
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩))
  exact ⟨s.toAddMonoidHom, fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)⟩

lemma representatives (e : HomotopyEquiv C D) (n : ℕ)
    (hp : HasProjectiveImage (C.d n (n-1)).hom)
    (z : C.X n) (hz : Fundamental C n z) : Representatives e n z := by
  obtain ⟨hz, coord⟩ := hz
  obtain ⟨t, ht⟩ := back e n z hz
  obtain ⟨s, hs⟩ := section_exists _ hp
  let d := (C.d n (n-1)).hom
  let p : C.X n →+ C.X n := AddMonoidHom.id _ - s.comp d.rangeRestrict.toAddMonoidHom
  have cycle (x : C.X n) : C.d n (n-1) (p x) = 0 := by
    change d (x - s (d.rangeRestrict x)) = 0
    rw [map_sub, hs]
    exact sub_self (d x)
  have fixed (x : C.X n) (hx : C.d n (n-1) x = 0) : p x = x := by
    have h : d.rangeRestrict x = 0 := Subtype.ext hx
    change x - s (d.rangeRestrict x) = x
    rw [h, map_zero, sub_zero]
  let q := p.comp (e.inv.f n).hom.toAddMonoidHom
  have hq (x : D.X n) : C.d n (n-1) (q x) = 0 := cycle _
  let k := fun x => (coord (q x) (hq x)).exists.choose
  have spec (x : D.X n) : ∃ y : C.X (n+1), q x = k x • z + C.d (n+1) n y :=
    (coord (q x) (hq x)).exists.choose_spec
  have unique (x : D.X n) (a : ℤ) (y : C.X (n+1))
      (h : q x = a • z + C.d (n+1) n y) : k x = a :=
    (coord (q x) (hq x)).unique (spec x) ⟨y, h⟩
  have add (x y : D.X n) : k (x+y) = k x + k y := by
    obtain ⟨u, hu⟩ := spec x
    obtain ⟨v, hv⟩ := spec y
    apply unique _ _ (u+v)
    rw [map_add, hu, hv, add_zsmul, map_add]
    abel
  refine ⟨by rw [commute, hz, map_zero], ⟨t, ht⟩, s, AddMonoidHom.mk' k add,
    hs, spec, ?_, ?_⟩
  · intro u
    apply unique _ 0 (e.inv.f (n+1) u)
    change p (e.inv.f n (D.d (n+1) n u)) = _
    rw [← commute, zero_smul, zero_add]
    apply fixed
    exact congrArg (fun f : C.X (n+1) ⟶ C.X (n-1) => f (e.inv.f (n+1) u))
      (C.d_comp_d (n+1) n (n-1))
  · apply unique _ 1 t
    change p (e.inv.f n (e.hom.f n z)) = _
    rw [fixed, one_smul]
    · exact ht
    · rw [commute, commute, hz, map_zero, map_zero]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_406194.main := by
  intro G _ P n hp z hz
  exact OMA_Helpers.representatives (compareBar P) n hp z hz
