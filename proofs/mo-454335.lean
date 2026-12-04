import OMAStatements.S_mo_454335

open OMA.S_mo_454335

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro R _ I _ _ _ X essential
  constructor
  · intro extend φ
    let p : X →ₗ[R] I := φ.comp X.subtype
    let A : Submodule R X := X.comap p
    let h : A →ₗ[R] X :=
      LinearMap.codRestrict X (p.comp A.subtype) (fun a => a.property)
    obtain ⟨f, hf⟩ := extend A h
    let d : X →ₗ[R] I := p - X.subtype.comp f
    have d_apply (x : X) : d x = p x - (f x : I) := by
      simp only [d, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    have p_eq (x : X) : p x = d x + (f x : I) := by
      rw [d_apply, sub_add_cancel]
    have hInter : d.range ⊓ X = ⊥ := by
      apply (Submodule.eq_bot_iff (d.range ⊓ X)).mpr
      intro y hy
      obtain ⟨hyRange, hyX⟩ := Submodule.mem_inf.mp hy
      obtain ⟨x, hxy⟩ := LinearMap.mem_range.mp hyRange
      have hpx : p x ∈ X := by
        rw [p_eq x, hxy]
        exact X.add_mem hyX (f x).property
      have hfx : (f x : I) = p x :=
        congrArg (fun z : X => (z : I)) (hf (⟨x, hpx⟩ : A))
      have hdx : d x = 0 := by
        rw [d_apply, hfx, sub_self]
      exact hxy.symm.trans hdx
    have hRange : d.range = ⊥ := by
      by_contra hne
      exact essential d.range hne hInter
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    let a : X := ⟨x, hx⟩
    have hda : d a = 0 :=
      (Submodule.eq_bot_iff d.range).mp hRange (d a) (LinearMap.mem_range_self d a)
    change p a ∈ X
    rw [p_eq a, hda, zero_add]
    exact (f a).property
  · intro invariant A h
    let i : A →ₗ[R] I := X.subtype.comp A.subtype
    have hi : Function.Injective i :=
      X.injective_subtype.comp A.injective_subtype
    obtain ⟨φ, hφ⟩ := Module.Injective.out i hi (X.subtype.comp h)
    have hmem (x : X) : (φ.comp X.subtype) x ∈ X := by
      change φ (x : I) ∈ X
      exact invariant φ (Submodule.mem_map_of_mem x.property)
    refine ⟨LinearMap.codRestrict X (φ.comp X.subtype) hmem, ?_⟩
    intro a
    apply Subtype.ext
    exact hφ a
