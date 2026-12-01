import OMAStatements.S_mo_350950

open LinearMap OMA.S_mo_350950

-- adapted from `finrank_of_exact` in Erdos978.erdos_978.variants.sub_two.R1.H2.R1.H2.R1.H2.lean
private theorem finrank_of_exact {k U V W : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V]
    (i : U →ₗ[k] V) (p : V →ₗ[k] W) (hi : Function.Injective i)
    (h : LinearMap.range i = LinearMap.ker p) :
    Module.finrank k (LinearMap.range p) + Module.finrank k U = Module.finrank k V := by
  rw [← LinearMap.finrank_range_of_inj hi, h]
  exact p.finrank_range_add_finrank_ker

theorem OMA.solution : type_of% @OMA.S_mo_350950.main := by
  intro k X Y _ _ _ _ _ f b g d _ _ _ _
  have lift_apply (x : X) (y : Y) : d (x, y) = (f x + b y, g y) := rfl
  -- The inclusion and projection give the six-term exact sequence of kernels and cokernels.
  let kerIn : f.ker →ₗ[k] d.ker :=
    ((inl k X Y).domRestrict f.ker).codRestrict d.ker (by
      intro x
      rw [mem_ker]
      change d ((x : X), 0) = 0
      simp [lift_apply, mem_ker.mp x.property])
  let kerOut : d.ker →ₗ[k] g.ker :=
    ((snd k X Y).domRestrict d.ker).codRestrict g.ker (by
      intro z
      exact congrArg Prod.snd (mem_ker.mp z.property))
  let boundary : g.ker →ₗ[k] X ⧸ f.range :=
    (f.range.mkQ.comp b).domRestrict g.ker
  let cokerIn : (X ⧸ f.range) →ₗ[k] (X × Y) ⧸ d.range :=
    f.range.mapQ d.range (inl k X Y) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨(x, 0), by simp [lift_apply]⟩)
  let cokerOut : ((X × Y) ⧸ d.range) →ₗ[k] Y ⧸ g.range :=
    d.range.mapQ g.range (snd k X Y) (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact ⟨y, rfl⟩)
  have kerIn_injective : Function.Injective kerIn := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : d.ker => z.val.1) h)
  have ker_exact : kerIn.range = kerOut.ker := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_ker.mpr rfl
    · intro hz
      have hz₂ : z.val.2 = 0 := congrArg Subtype.val (mem_ker.mp hz)
      have hz₁ : f z.val.1 = 0 := by
        have h := congrArg Prod.fst (mem_ker.mp z.property)
        change f z.val.1 + b z.val.2 = 0 at h
        simpa [hz₂] using h
      refine ⟨⟨z.val.1, mem_ker.mpr hz₁⟩, Subtype.ext ?_⟩
      exact Prod.ext rfl hz₂.symm
  have boundary_exact : kerOut.range = boundary.ker := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rw [mem_ker]
      change Submodule.Quotient.mk (b z.val.2) = (0 : X ⧸ f.range)
      apply (Submodule.Quotient.mk_eq_zero f.range).mpr
      refine ⟨-z.val.1, ?_⟩
      have h := congrArg Prod.fst (mem_ker.mp z.property)
      change f z.val.1 + b z.val.2 = 0 at h
      rw [map_neg, neg_eq_iff_add_eq_zero]
      exact h
    · intro hy
      have h : Submodule.Quotient.mk (b y.val) = (0 : X ⧸ f.range) := mem_ker.mp hy
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero f.range).mp h
      refine ⟨⟨(-x, y.val), mem_ker.mpr ?_⟩, rfl⟩
      simp [lift_apply, hx, mem_ker.mp y.property]
  have cokerIn_exact : boundary.range = cokerIn.ker := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      rw [mem_ker]
      change Submodule.Quotient.mk (b y.val, 0) = (0 : (X × Y) ⧸ d.range)
      apply (Submodule.Quotient.mk_eq_zero d.range).mpr
      exact ⟨(0, y.val), by simp [lift_apply, mem_ker.mp y.property]⟩
    · intro hz
      obtain ⟨x, rfl⟩ := f.range.mkQ_surjective z
      have h : Submodule.Quotient.mk (x, 0) = (0 : (X × Y) ⧸ d.range) := mem_ker.mp hz
      obtain ⟨⟨a, y⟩, hxy⟩ := (Submodule.Quotient.mk_eq_zero d.range).mp h
      have hy : g y = 0 := congrArg Prod.snd hxy
      have hx : f a + b y = x := congrArg Prod.fst hxy
      refine ⟨⟨y, mem_ker.mpr hy⟩, ?_⟩
      change Submodule.Quotient.mk (b y) = f.range.mkQ x
      apply (Submodule.Quotient.eq f.range).mpr
      refine ⟨-a, ?_⟩
      rw [← hx, map_neg]
      abel
  have cokerOut_exact : cokerIn.range = cokerOut.ker := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨x, rfl⟩ := f.range.mkQ_surjective w
      exact mem_ker.mpr rfl
    · intro hz
      obtain ⟨⟨x, y⟩, rfl⟩ := d.range.mkQ_surjective z
      have h : Submodule.Quotient.mk y = (0 : Y ⧸ g.range) := mem_ker.mp hz
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero g.range).mp h
      refine ⟨f.range.mkQ (x - b a), ?_⟩
      change Submodule.Quotient.mk (x - b a, 0) = d.range.mkQ (x, y)
      apply (Submodule.Quotient.eq d.range).mpr
      refine ⟨(0, -a), Prod.ext ?_ ?_⟩
      · change f 0 + b (-a) = x - b a - x
        rw [map_zero, zero_add, map_neg]
        abel
      · change g (-a) = 0 - y
        simp [ha]
  have cokerOut_surjective : Function.Surjective cokerOut := by
    intro z
    obtain ⟨y, rfl⟩ := g.range.mkQ_surjective z
    exact ⟨d.range.mkQ (0, y), rfl⟩
  let : IsNoetherian k g.ker :=
    isNoetherian_of_range_eq_ker kerOut boundary boundary_exact
  let : Module.Finite k (Y ⧸ g.range) := Module.Finite.of_surjective cokerOut cokerOut_surjective
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hker := finrank_of_exact kerIn kerOut kerIn_injective ker_exact
  have hboundary := boundary.finrank_range_add_finrank_ker
  have hcokerIn := cokerIn.finrank_range_add_finrank_ker
  have hcokerOut := cokerOut.finrank_range_add_finrank_ker
  rw [← boundary_exact] at hboundary
  rw [← cokerIn_exact] at hcokerIn
  rw [← cokerOut_exact, LinearMap.range_eq_top.mpr cokerOut_surjective, finrank_top]
    at hcokerOut
  unfold OMA.S_mo_350950.index
  omega
