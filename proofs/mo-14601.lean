import OMAStatements.S_mo_14601

open OMA.S_mo_14601

namespace OMA.S_mo_14601

variable {R : Type} [CommRing R]

lemma len_split {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (u : X →ₗ[R] Y) :
    Module.length R X = Module.length R (LinearMap.ker u) + Module.length R (LinearMap.range u) :=
  Module.length_eq_add_of_exact (LinearMap.ker u).subtype u.rangeRestrict
    (Submodule.injective_subtype _) u.surjective_rangeRestrict (by
      intro x
      simp [Subtype.ext_iff])

lemma six {A B C D E F : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (a : A →ₗ[R] B) (b : B →ₗ[R] C) (c : C →ₗ[R] D) (d : D →ₗ[R] E) (e : E →ₗ[R] F)
    (ha : Function.Injective a) (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hcd : Function.Exact c d) (hde : Function.Exact d e) (he : Function.Surjective e) :
    Module.length R E + (Module.length R A + Module.length R C)
      = Module.length R B + (Module.length R D + Module.length R F) := by
  have h1 := len_split a
  have h2 := len_split b
  have h3 := len_split c
  have h4 := len_split d
  have h5 := len_split e
  rw [LinearMap.exact_iff] at hab hbc hcd hde
  rw [LinearMap.ker_eq_bot.mpr ha, Module.length_bot, zero_add] at h1
  rw [hab] at h2
  rw [hbc] at h3
  rw [hcd] at h4
  rw [hde, LinearMap.range_eq_top.mpr he, Module.length_top] at h5
  rw [h1, h2, h3, h4, h5]
  ac_rfl

lemma comp_six {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (u : X →ₗ[R] Y) (v : Y →ₗ[R] Z) :
    Module.length R (Z ⧸ LinearMap.range (v ∘ₗ u))
        + (Module.length R (LinearMap.ker u) + Module.length R (LinearMap.ker v))
      = Module.length R (LinearMap.ker (v ∘ₗ u))
        + (Module.length R (Y ⧸ LinearMap.range u) + Module.length R (Z ⧸ LinearMap.range v)) := by
  have hk : LinearMap.ker u ≤ LinearMap.ker (v ∘ₗ u) := LinearMap.ker_le_ker_comp u v
  have hr : LinearMap.range (v ∘ₗ u) ≤ LinearMap.range v := LinearMap.range_comp_le_range u v
  have hm : LinearMap.range u ≤ (LinearMap.range (v ∘ₗ u)).comap v := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  let a : LinearMap.ker u →ₗ[R] LinearMap.ker (v ∘ₗ u) := Submodule.inclusion hk
  let b : LinearMap.ker (v ∘ₗ u) →ₗ[R] LinearMap.ker v :=
    u.restrict (fun x hx => by simpa using hx)
  let c : LinearMap.ker v →ₗ[R] Y ⧸ LinearMap.range u :=
    (LinearMap.range u).mkQ ∘ₗ (LinearMap.ker v).subtype
  let d : (Y ⧸ LinearMap.range u) →ₗ[R] Z ⧸ LinearMap.range (v ∘ₗ u) :=
    Submodule.mapQ _ _ v hm
  let e : (Z ⧸ LinearMap.range (v ∘ₗ u)) →ₗ[R] Z ⧸ LinearMap.range v :=
    Submodule.factor hr
  refine six a b c d e (Submodule.inclusion_injective hk) ?_ ?_ ?_ ?_ (Submodule.factor_surjective hr)
  · rintro ⟨x, hx⟩
    constructor
    · intro h
      have : u x = 0 := congrArg Subtype.val h
      exact ⟨⟨x, this⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, h⟩
      have : y = x := congrArg Subtype.val h
      subst this
      exact Subtype.ext hy
  · rintro ⟨y, hy⟩
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      have hx' : u x = y := hx
      refine ⟨⟨x, ?_⟩, Subtype.ext hx'⟩
      show v (u x) = 0
      rw [hx']; exact hy
    · rintro ⟨⟨x, _⟩, h⟩
      have : u x = y := congrArg Subtype.val h
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, this⟩
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      have hx' : v (u x) = v y := hx
      refine ⟨⟨y - u x, by simp [hx']⟩, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ⟨-x, ?_⟩
      simp
    · rintro ⟨⟨z, hz⟩, h⟩
      have h' : d (c ⟨z, hz⟩) = 0 := by
        show Submodule.Quotient.mk (v z) = 0
        have : v z = 0 := hz
        rw [this]; rfl
      rw [h] at h'
      exact h'
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      exact ⟨Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩
    · rintro ⟨w, h⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      have h' : e (d (Submodule.Quotient.mk y)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
      rw [h] at h'
      exact h'

lemma ses (f : R) {M' M M'' : Type} [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M''] (i : M' →ₗ[R] M) (p : M →ₗ[R] M'')
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p) :
    tor0 R f M + (tor1 R f M' + tor1 R f M'') = tor1 R f M + (tor0 R f M' + tor0 R f M'') := by
  set F' := LinearMap.lsmul R M' f with hF'
  set F := LinearMap.lsmul R M f with hF
  set F'' := LinearMap.lsmul R M'' f with hF''
  have hpi : ∀ x, p (i x) = 0 := fun x => (hip _).mpr ⟨x, rfl⟩
  have e_i : ∀ x, F (i x) = i (F' x) := fun x => (i.map_smul f x).symm
  have e_p : ∀ x, F'' (p x) = p (F x) := fun x => (p.map_smul f x).symm
  let a : LinearMap.ker F' →ₗ[R] LinearMap.ker F :=
    i.restrict (fun x (hx : F' x = 0) => show F (i x) = 0 by rw [e_i, hx, map_zero])
  let b : LinearMap.ker F →ₗ[R] LinearMap.ker F'' :=
    p.restrict (fun x (hx : F x = 0) => show F'' (p x) = 0 by rw [e_p, hx, map_zero])
  -- the connecting homomorphism
  let P : Submodule R M := (LinearMap.ker F'').comap p
  have hP : ∀ x : P, F x.1 ∈ LinearMap.range i := by
    intro x
    refine (hip _).mp ?_
    rw [← e_p]
    exact x.2
  let φ : P →ₗ[R] M' :=
    (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ (F ∘ₗ P.subtype).codRestrict (LinearMap.range i) hP
  have hφ : ∀ x : P, i (φ x) = F x.1 := by
    intro x
    exact congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply ⟨F x.1, hP x⟩)
  let π : P →ₗ[R] LinearMap.ker F'' := p.restrict (fun x hx => hx)
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨⟨x, hy⟩, rfl⟩
  let ψ : P →ₗ[R] M' ⧸ LinearMap.range F' := (LinearMap.range F').mkQ ∘ₗ φ
  have hψ : LinearMap.ker π ≤ LinearMap.ker ψ := by
    intro x hx
    have hx0 : p x.1 = 0 := congrArg Subtype.val hx
    obtain ⟨m, hm⟩ := (hip _).mp hx0
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, hi ?_⟩
    rw [hφ, ← e_i, hm]
  let c : LinearMap.ker F'' →ₗ[R] M' ⧸ LinearMap.range F' :=
    (LinearMap.ker π).liftQ ψ hψ ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hc : ∀ x : P, c (π x) = Submodule.Quotient.mk (φ x) := by
    intro x
    have : (π.quotKerEquivOfSurjective hπ).symm (π x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show (LinearMap.ker π).liftQ ψ hψ ((π.quotKerEquivOfSurjective hπ).symm (π x)) = _
    rw [this]; rfl
  have m1 : LinearMap.range F' ≤ (LinearMap.range F).comap i := by
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, e_i x⟩
  have m2 : LinearMap.range F ≤ (LinearMap.range F'').comap p := by
    rintro _ ⟨x, rfl⟩
    exact ⟨p x, e_p x⟩
  let d : (M' ⧸ LinearMap.range F') →ₗ[R] M ⧸ LinearMap.range F := Submodule.mapQ _ _ i m1
  let e : (M ⧸ LinearMap.range F) →ₗ[R] M'' ⧸ LinearMap.range F'' := Submodule.mapQ _ _ p m2
  refine six a b c d e ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y h
    exact Subtype.ext (hi (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    constructor
    · intro h
      have : p x = 0 := congrArg Subtype.val h
      obtain ⟨m, hm⟩ := (hip _).mp this
      have hm0 : F' m = 0 := hi (by rw [← e_i, hm, map_zero]; exact hx)
      exact ⟨⟨m, hm0⟩, Subtype.ext hm⟩
    · rintro ⟨⟨m, _⟩, h⟩
      have : i m = x := congrArg Subtype.val h
      refine Subtype.ext ?_
      show p x = 0
      rw [← this, hpi]
  · intro y
    obtain ⟨x, rfl⟩ := hπ y
    rw [hc]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      have hker : F (x.1 - i m) = 0 := by rw [map_sub, e_i, hm, hφ, sub_self]
      refine ⟨⟨x.1 - i m, hker⟩, Subtype.ext ?_⟩
      show p (x.1 - i m) = p x.1
      rw [map_sub, hpi, sub_zero]
    · rintro ⟨⟨z, hz⟩, h⟩
      have hzp : p z = p x.1 := congrArg Subtype.val h
      have : p (x.1 - z) = 0 := by rw [map_sub, hzp, sub_self]
      obtain ⟨m, hm⟩ := (hip _).mp this
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, hi ?_⟩
      have hz' : F z = 0 := hz
      rw [hφ, ← e_i, hm, map_sub, hz', sub_zero]
  · intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      have hxP : x ∈ P := by
        show F'' (p x) = 0
        rw [e_p, hx, hpi]
      refine ⟨π ⟨x, hxP⟩, ?_⟩
      rw [hc]
      congr 1
      exact hi (by rw [hφ]; exact hx)
    · rintro ⟨y, h⟩
      obtain ⟨x, rfl⟩ := hπ y
      rw [hc] at h
      have h' : d (Submodule.Quotient.mk (φ x)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.1, (hφ x).symm⟩
      rw [h] at h'
      exact h'
  · intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      obtain ⟨x, rfl⟩ := hp y
      have : p (m - F x) = 0 := by rw [map_sub, ← e_p, hy, sub_self]
      obtain ⟨z, hz⟩ := (hip _).mp this
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ⟨-x, ?_⟩
      rw [hz, map_neg]; abel
    · rintro ⟨w, h⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      have h' : e (d (Submodule.Quotient.mk z)) = 0 := by
        show Submodule.Quotient.mk (p (i z)) = 0
        rw [hpi]; rfl
      rw [h] at h'
      exact h'
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

end OMA.S_mo_14601

theorem OMA.solution : type_of% @OMA.S_mo_14601.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro f M' M M'' _ _ _ _ _ _ i p hi hip hp
    exact ses f i p hi hip hp
  · intro f M _ _ hM
    have htop : Module.length R M ≠ ⊤ := Module.length_ne_top_iff.mpr hM
    have h1 := len_split (LinearMap.lsmul R M f)
    have h2 := Module.length_eq_add_of_exact (R := R)
      (LinearMap.range (LinearMap.lsmul R M f)).subtype
      (LinearMap.range (LinearMap.lsmul R M f)).mkQ (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    have hr : Module.length R (LinearMap.range (LinearMap.lsmul R M f)) ≠ ⊤ := by
      intro h
      apply htop
      rw [h2, h, top_add]
    unfold tor0 tor1
    rw [h1, add_comm] at h2
    exact ((ENat.add_right_injective_of_ne_top hr) h2).symm
  · intro f g M _ _
    have h := comp_six (R := R) (LinearMap.lsmul R M g) (LinearMap.lsmul R M f)
    have e : LinearMap.lsmul R M f ∘ₗ LinearMap.lsmul R M g = LinearMap.lsmul R M (f * g) := by
      refine LinearMap.ext fun x => ?_
      exact (mul_smul f g x).symm
    rw [e] at h
    unfold tor0 tor1
    rw [add_comm (Module.length R (LinearMap.ker (LinearMap.lsmul R M f))),
      add_comm (Module.length R (M ⧸ LinearMap.range (LinearMap.lsmul R M f)))]
    exact h
