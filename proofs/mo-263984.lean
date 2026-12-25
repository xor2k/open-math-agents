import OMAStatements.S_mo_263984

open OMA.S_mo_263984 LinearMap

namespace Work263984

variable {R C0 C1 : Type} [CommRing R] [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
  [Module R C1]

lemma split (d : C0 →ₗ[R] C1) [Module.Projective R C0] [Module.Projective R (range d)] :
    ∃ (s : range d →ₗ[R] C0) (r : C0 →ₗ[R] ker d), (∀ b, d (s b) = b.1) ∧
      (∀ z : ker d, r z.1 = z) ∧ Module.Projective R (ker d) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict
    (LinearMap.id : range d →ₗ[R] range d) d.surjective_rangeRestrict
  have ds : ∀ b : range d, d (s b) = b.1 := by
    intro b
    exact congrArg Subtype.val (LinearMap.congr_fun hs b)
  let r : C0 →ₗ[R] ker d := (LinearMap.id - s ∘ₗ d.rangeRestrict).codRestrict (ker d) (by
    intro x
    rw [mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, ds]
    exact sub_self _)
  have rz : ∀ z : ker d, r z.1 = z := by
    intro z
    apply Subtype.ext
    have h0 : d.rangeRestrict z.1 = 0 := Subtype.ext (mem_ker.1 z.2)
    show z.1 - s (d.rangeRestrict z.1) = z.1
    rw [h0, map_zero, sub_zero]
  exact ⟨s, r, ds, rz, Module.Projective.of_split (ker d).subtype r (LinearMap.ext rz)⟩

lemma nullify (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C0) [Module.Projective R C0]
    [Module.Projective R (range d0)] (f0 : C0 →ₗ[R] C0)
    (hz : ∀ z, d0 z = 0 → f0 z ∈ range d1) :
    ∃ h : C0 →ₗ[R] C1, ∀ z, d0 z = 0 → d1 (h z) = f0 z := by
  obtain ⟨_, r, _, rz, hp⟩ := split d0
  let F : ker d0 →ₗ[R] range d1 := (f0 ∘ₗ (ker d0).subtype).codRestrict (range d1)
    (fun z => hz z.1 (mem_ker.1 z.2))
  obtain ⟨k, hk⟩ := Module.projective_lifting_property d1.rangeRestrict F
    d1.surjective_rangeRestrict
  refine ⟨k ∘ₗ r, fun z h => ?_⟩
  have e : r z = ⟨z, mem_ker.2 h⟩ := rz ⟨z, mem_ker.2 h⟩
  rw [LinearMap.comp_apply, e]
  exact congrArg Subtype.val (LinearMap.congr_fun hk ⟨z, mem_ker.2 h⟩)

lemma reduce (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C0) [Module.Projective R C0]
    [Module.Projective R C1] [Module.Projective R (range d0)] [Module.Projective R (range d1)]
    (h10 : d1 ∘ₗ d0 = 0) (h01 : d0 ∘ₗ d1 = 0) (f0 : C0 →ₗ[R] C0) (f1 : C1 →ₗ[R] C1)
    (hf : IsChain d0 d1 f0 f1) (hz : ZeroH d0 d1 f0 f1) :
    ∃ (s0 : C0 →ₗ[R] C1) (s1 : C1 →ₗ[R] C0) (e0 : C0 →ₗ[R] C0) (e1 : C1 →ₗ[R] C1),
      IsChain d0 d1 e0 e1 ∧ (∀ z, d0 z = 0 → e0 z = 0) ∧ (∀ z, d1 z = 0 → e1 z = 0) ∧
      f0 = e0 + (d1 ∘ₗ s0 + s1 ∘ₗ d0) ∧ f1 = e1 + (d0 ∘ₗ s1 + s0 ∘ₗ d1) := by
  obtain ⟨s0, hs0⟩ := nullify d0 d1 f0 hz.1
  obtain ⟨s1, hs1⟩ := nullify d1 d0 f1 hz.2
  have a10 : ∀ x, d1 (d0 x) = 0 := fun x => LinearMap.congr_fun h10 x
  have a01 : ∀ x, d0 (d1 x) = 0 := fun x => LinearMap.congr_fun h01 x
  have c0 : ∀ x, d0 (f0 x) = f1 (d0 x) := fun x => LinearMap.congr_fun hf.1 x
  have c1 : ∀ x, d1 (f1 x) = f0 (d1 x) := fun x => LinearMap.congr_fun hf.2 x
  refine ⟨s0, s1, f0 - (d1 ∘ₗ s0 + s1 ∘ₗ d0), f1 - (d0 ∘ₗ s1 + s0 ∘ₗ d1), ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · ext x
      simp [a10, a01, c0]
    · ext x
      simp [a10, a01, c1]
  · intro z h
    simp [h, hs0 z h]
  · intro z h
    simp [h, hs1 z h]
  · abel
  · abel

lemma ghost (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C0) [Module.Projective R C0]
    [Module.Projective R C1] [Module.Projective R (range d0)] [Module.Projective R (range d1)]
    (h10 : d1 ∘ₗ d0 = 0) (h01 : d0 ∘ₗ d1 = 0) (f0 : C0 →ₗ[R] C0) (f1 : C1 →ₗ[R] C1)
    (g0 : C0 →ₗ[R] C0) (g1 : C1 →ₗ[R] C1) (hf : IsChain d0 d1 f0 f1)
    (hg : IsChain d0 d1 g0 g1) (zf : ZeroH d0 d1 f0 f1) (zg : ZeroH d0 d1 g0 g1) :
    Null d0 d1 (g0 ∘ₗ f0) (g1 ∘ₗ f1) := by
  obtain ⟨s0, s1, e0, e1, he, ez0, ez1, ef0, ef1⟩ := reduce d0 d1 h10 h01 f0 f1 hf zf
  obtain ⟨t0, t1, k0, k1, _, kz0, kz1, eg0, eg1⟩ := reduce d0 d1 h10 h01 g0 g1 hg zg
  have a10 : ∀ x, d1 (d0 x) = 0 := fun x => LinearMap.congr_fun h10 x
  have a01 : ∀ x, d0 (d1 x) = 0 := fun x => LinearMap.congr_fun h01 x
  have c0 : ∀ x, d0 (e0 x) = e1 (d0 x) := fun x => LinearMap.congr_fun he.1 x
  have c1 : ∀ x, d1 (e1 x) = e0 (d1 x) := fun x => LinearMap.congr_fun he.2 x
  have d0g : ∀ x, g0 (d1 x) = d1 (g1 x) := fun x => (LinearMap.congr_fun hg.2 x).symm
  have d1g : ∀ x, g1 (d0 x) = d0 (g0 x) := fun x => (LinearMap.congr_fun hg.1 x).symm
  have v0 : ∀ x, k0 (e0 x) = 0 := fun x => kz0 _ (by rw [c0, ez1 _ (a10 x)])
  have v1 : ∀ x, k1 (e1 x) = 0 := fun x => kz1 _ (by rw [c1, ez0 _ (a01 x)])
  refine ⟨g1 ∘ₗ s0 + t0 ∘ₗ e0, g0 ∘ₗ s1 + t1 ∘ₗ e1, ?_, ?_⟩
  · ext x
    have p : g0 (e0 x) = d1 (t0 (e0 x)) + t1 (e1 (d0 x)) := by
      conv_lhs => rw [eg0]
      simp [v0, c0]
    have q : g0 (f0 x) = g0 (e0 x) + d1 (g1 (s0 x)) + g0 (s1 (d0 x)) := by
      conv_lhs => rw [ef0]
      simp [d0g, add_assoc]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    rw [q, p]
    abel
  · ext x
    have p : g1 (e1 x) = d0 (t1 (e1 x)) + t0 (e0 (d1 x)) := by
      conv_lhs => rw [eg1]
      simp [v1, c1]
    have q : g1 (f1 x) = g1 (e1 x) + d0 (g0 (s1 x)) + g1 (s0 (d1 x)) := by
      conv_lhs => rw [ef1]
      simp [d1g, add_assoc]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    rw [q, p]
    abel

lemma lift_homology (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C0) [Module.Projective R C0]
    [Module.Projective R C1] [Module.Projective R (range d0)] [Module.Projective R (range d1)]
    (h10 : d1 ∘ₗ d0 = 0) (h01 : d0 ∘ₗ d1 = 0)
    (p0 : H d0 d1 →ₗ[R] H d0 d1) (p1 : H d1 d0 →ₗ[R] H d1 d0) :
    ∃ f0 f1, IsChain d0 d1 f0 f1 ∧
      (∀ z : ker d0, ∃ h : f0 z ∈ ker d0,
        (Submodule.Quotient.mk ⟨f0 z, h⟩ : H d0 d1) = p0 (Submodule.Quotient.mk z)) ∧
      (∀ z : ker d1, ∃ h : f1 z ∈ ker d1,
        (Submodule.Quotient.mk ⟨f1 z, h⟩ : H d1 d0) = p1 (Submodule.Quotient.mk z)) := by
  obtain ⟨s0, r0, ds0, rz0, hp0⟩ := split d0
  obtain ⟨s1, r1, ds1, rz1, hp1⟩ := split d1
  have a10 : ∀ x, d1 (d0 x) = 0 := fun x => LinearMap.congr_fun h10 x
  have a01 : ∀ x, d0 (d1 x) = 0 := fun x => LinearMap.congr_fun h01 x
  obtain ⟨q0, hq0⟩ := Module.projective_lifting_property
    ((range d1).comap (ker d0).subtype).mkQ
    (p0 ∘ₗ ((range d1).comap (ker d0).subtype).mkQ) (Submodule.mkQ_surjective _)
  obtain ⟨q1, hq1⟩ := Module.projective_lifting_property
    ((range d0).comap (ker d1).subtype).mkQ
    (p1 ∘ₗ ((range d0).comap (ker d1).subtype).mkQ) (Submodule.mkQ_surjective _)
  have m0 : ∀ z : ker d0, (Submodule.Quotient.mk (q0 z) : H d0 d1)
      = p0 (Submodule.Quotient.mk z) := fun z => LinearMap.congr_fun hq0 z
  have m1 : ∀ z : ker d1, (Submodule.Quotient.mk (q1 z) : H d1 d0)
      = p1 (Submodule.Quotient.mk z) := fun z => LinearMap.congr_fun hq1 z
  have b0 : ∀ z : ker d0, z.1 ∈ range d1 → (q0 z).1 ∈ range d1 := by
    intro z hz
    have e : (Submodule.Quotient.mk z : H d0 d1) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hz
    have := m0 z
    rw [e, map_zero, Submodule.Quotient.mk_eq_zero] at this
    exact this
  have b1 : ∀ z : ker d1, z.1 ∈ range d0 → (q1 z).1 ∈ range d0 := by
    intro z hz
    have e : (Submodule.Quotient.mk z : H d1 d0) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hz
    have := m1 z
    rw [e, map_zero, Submodule.Quotient.mk_eq_zero] at this
    exact this
  have inc0 : range d0 ≤ ker d1 := by
    rintro _ ⟨x, rfl⟩
    exact mem_ker.2 (a10 x)
  have inc1 : range d1 ≤ ker d0 := by
    rintro _ ⟨x, rfl⟩
    exact mem_ker.2 (a01 x)
  let T0 : range d0 →ₗ[R] range d0 :=
    ((ker d1).subtype ∘ₗ q1 ∘ₗ Submodule.inclusion inc0).codRestrict (range d0)
      (fun b => b1 _ b.2)
  let T1 : range d1 →ₗ[R] range d1 :=
    ((ker d0).subtype ∘ₗ q0 ∘ₗ Submodule.inclusion inc1).codRestrict (range d1)
      (fun b => b0 _ b.2)
  let f0 : C0 →ₗ[R] C0 := (ker d0).subtype ∘ₗ q0 ∘ₗ r0 + s0 ∘ₗ T0 ∘ₗ d0.rangeRestrict
  let f1 : C1 →ₗ[R] C1 := (ker d1).subtype ∘ₗ q1 ∘ₗ r1 + s1 ∘ₗ T1 ∘ₗ d1.rangeRestrict
  have z0 : ∀ z : ker d0, f0 z.1 = (q0 z).1 := by
    intro z
    have h : d0.rangeRestrict z.1 = 0 := Subtype.ext (mem_ker.1 z.2)
    show (q0 (r0 z.1)).1 + s0 (T0 (d0.rangeRestrict z.1)) = (q0 z).1
    rw [h, map_zero, map_zero, add_zero, rz0]
  have z1 : ∀ z : ker d1, f1 z.1 = (q1 z).1 := by
    intro z
    have h : d1.rangeRestrict z.1 = 0 := Subtype.ext (mem_ker.1 z.2)
    show (q1 (r1 z.1)).1 + s1 (T1 (d1.rangeRestrict z.1)) = (q1 z).1
    rw [h, map_zero, map_zero, add_zero, rz1]
  have k0 : ∀ x, d0 (f0 x) = (q1 ⟨d0 x, mem_ker.2 (a10 x)⟩).1 := by
    intro x
    show d0 ((q0 (r0 x)).1 + s0 (T0 (d0.rangeRestrict x))) = _
    rw [map_add, mem_ker.1 (q0 (r0 x)).2, zero_add, ds0]
    rfl
  have k1 : ∀ x, d1 (f1 x) = (q0 ⟨d1 x, mem_ker.2 (a01 x)⟩).1 := by
    intro x
    show d1 ((q1 (r1 x)).1 + s1 (T1 (d1.rangeRestrict x))) = _
    rw [map_add, mem_ker.1 (q1 (r1 x)).2, zero_add, ds1]
    rfl
  refine ⟨f0, f1, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext x
    exact (k0 x).trans (z1 ⟨d0 x, mem_ker.2 (a10 x)⟩).symm
  · ext x
    exact (k1 x).trans (z0 ⟨d1 x, mem_ker.2 (a01 x)⟩).symm
  · intro z
    have h : f0 z.1 ∈ ker d0 := by rw [z0]; exact (q0 z).2
    refine ⟨h, ?_⟩
    have e : (⟨f0 z.1, h⟩ : ker d0) = q0 z := Subtype.ext (z0 z)
    rw [e, m0]
  · intro z
    have h : f1 z.1 ∈ ker d1 := by rw [z1]; exact (q1 z).2
    refine ⟨h, ?_⟩
    have e : (⟨f1 z.1, h⟩ : ker d1) = q1 z := Subtype.ext (z1 z)
    rw [e, m1]

lemma induced (d : C0 →ₗ[R] C1) (e : C1 →ₗ[R] C0) (f : C0 →ₗ[R] C0)
    (hk : ∀ z, d z = 0 → d (f z) = 0) (hb : ∀ z, z ∈ range e → f z ∈ range e)
    (inj : ∀ z, d z = 0 → f z ∈ range e → z ∈ range e)
    (sur : ∀ w, d w = 0 → ∃ z, d z = 0 ∧ f z - w ∈ range e) :
    ∃ P : H d e ≃ₗ[R] H d e, ∀ (z : ker d) (h : f z ∈ ker d),
      P (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨f z, h⟩ := by
  let F : ker d →ₗ[R] ker d := (f ∘ₗ (ker d).subtype).codRestrict (ker d)
    (fun z => mem_ker.2 (hk z.1 (mem_ker.1 z.2)))
  let P : H d e →ₗ[R] H d e := Submodule.mapQ _ _ F (fun z hz => hb z.1 hz)
  have Pm : ∀ z : ker d, P (Submodule.Quotient.mk z) = Submodule.Quotient.mk (F z) :=
    fun z => rfl
  have Pi : Function.Injective P := by
    rw [← ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mem_ker, Pm, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact inj z.1 (mem_ker.1 z.2) hx
  have Ps : Function.Surjective P := by
    intro x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, hz, h⟩ := sur w.1 (mem_ker.1 w.2)
    refine ⟨Submodule.Quotient.mk ⟨z, mem_ker.2 hz⟩, ?_⟩
    rw [Pm, Submodule.Quotient.eq]
    exact h
  exact ⟨LinearEquiv.ofBijective P ⟨Pi, Ps⟩, fun z _ => rfl⟩

lemma detect (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C0) [Module.Projective R C0]
    [Module.Projective R C1] [Module.Projective R (range d0)] [Module.Projective R (range d1)]
    (h10 : d1 ∘ₗ d0 = 0) (h01 : d0 ∘ₗ d1 = 0) (f0 : C0 →ₗ[R] C0) (f1 : C1 →ₗ[R] C1)
    (hf : IsChain d0 d1 f0 f1)
    (i0 : ∀ z, d0 z = 0 → f0 z ∈ range d1 → z ∈ range d1)
    (s0 : ∀ w, d0 w = 0 → ∃ z, d0 z = 0 ∧ f0 z - w ∈ range d1)
    (i1 : ∀ z, d1 z = 0 → f1 z ∈ range d0 → z ∈ range d0)
    (s1 : ∀ w, d1 w = 0 → ∃ z, d1 z = 0 ∧ f1 z - w ∈ range d0) :
    ∃ g0 g1, IsChain d0 d1 g0 g1 ∧
      Null d0 d1 (f0 ∘ₗ g0 - LinearMap.id) (f1 ∘ₗ g1 - LinearMap.id) ∧
      Null d0 d1 (g0 ∘ₗ f0 - LinearMap.id) (g1 ∘ₗ f1 - LinearMap.id) := by
  have c0 : ∀ x, d0 (f0 x) = f1 (d0 x) := fun x => LinearMap.congr_fun hf.1 x
  have c1 : ∀ x, d1 (f1 x) = f0 (d1 x) := fun x => LinearMap.congr_fun hf.2 x
  obtain ⟨P0, e0⟩ := induced d0 d1 f0 (fun z h => by rw [c0, h, map_zero])
    (fun z h => by
      obtain ⟨x, rfl⟩ := h
      exact ⟨f1 x, c1 x⟩) i0 s0
  obtain ⟨P1, e1⟩ := induced d1 d0 f1 (fun z h => by rw [c1, h, map_zero])
    (fun z h => by
      obtain ⟨x, rfl⟩ := h
      exact ⟨f0 x, c0 x⟩) i1 s1
  obtain ⟨g0, g1, hg, m0, m1⟩ := lift_homology d0 d1 h10 h01
    (P0.symm : H d0 d1 →ₗ[R] H d0 d1) (P1.symm : H d1 d0 →ₗ[R] H d1 d0)
  have d0g : ∀ x, d0 (g0 x) = g1 (d0 x) := fun x => LinearMap.congr_fun hg.1 x
  have d1g : ∀ x, d1 (g1 x) = g0 (d1 x) := fun x => LinearMap.congr_fun hg.2 x
  have A : ZeroH d0 d1 (f0 ∘ₗ g0 - LinearMap.id) (f1 ∘ₗ g1 - LinearMap.id) := by
    constructor
    · intro z hz
      obtain ⟨h, m⟩ := m0 ⟨z, mem_ker.2 hz⟩
      have k : f0 (g0 z) ∈ ker d0 := mem_ker.2 (by rw [c0, mem_ker.1 h, map_zero])
      have := e0 ⟨g0 z, h⟩ k
      rw [m, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
      show f0 (g0 z) - z ∈ range d1
      have r := (Submodule.Quotient.eq _).1 this.symm
      exact r
    · intro z hz
      obtain ⟨h, m⟩ := m1 ⟨z, mem_ker.2 hz⟩
      have k : f1 (g1 z) ∈ ker d1 := mem_ker.2 (by rw [c1, mem_ker.1 h, map_zero])
      have := e1 ⟨g1 z, h⟩ k
      rw [m, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
      show f1 (g1 z) - z ∈ range d0
      have r := (Submodule.Quotient.eq _).1 this.symm
      exact r
  have B : ZeroH d0 d1 (g0 ∘ₗ f0 - LinearMap.id) (g1 ∘ₗ f1 - LinearMap.id) := by
    constructor
    · intro z hz
      have k : f0 z ∈ ker d0 := mem_ker.2 (by rw [c0, hz, map_zero])
      obtain ⟨h, m⟩ := m0 ⟨f0 z, k⟩
      rw [← e0 ⟨z, mem_ker.2 hz⟩ k, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at m
      show g0 (f0 z) - z ∈ range d1
      have r := (Submodule.Quotient.eq _).1 m
      exact r
    · intro z hz
      have k : f1 z ∈ ker d1 := mem_ker.2 (by rw [c1, hz, map_zero])
      obtain ⟨h, m⟩ := m1 ⟨f1 z, k⟩
      rw [← e1 ⟨z, mem_ker.2 hz⟩ k, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at m
      show g1 (f1 z) - z ∈ range d0
      have r := (Submodule.Quotient.eq _).1 m
      exact r
  have cA : IsChain d0 d1 (f0 ∘ₗ g0 - LinearMap.id) (f1 ∘ₗ g1 - LinearMap.id) := by
    constructor
    · ext x
      simp [c0, d0g]
    · ext x
      simp [c1, d1g]
  have cB : IsChain d0 d1 (g0 ∘ₗ f0 - LinearMap.id) (g1 ∘ₗ f1 - LinearMap.id) := by
    constructor
    · ext x
      simp [c0, d0g]
    · ext x
      simp [c1, d1g]
  have neg : ∀ (a0 : C0 →ₗ[R] C0) (a1 : C1 →ₗ[R] C1), Null d0 d1 a0 a1 →
      Null d0 d1 (-a0) (-a1) := by
    rintro a0 a1 ⟨t0, t1, rfl, rfl⟩
    refine ⟨-t0, -t1, ?_, ?_⟩
    · ext x
      simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply, map_neg]
      abel
    · ext x
      simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply, map_neg]
      abel
  have nA := neg _ _ (ghost d0 d1 h10 h01 _ _ _ _ cA cA A A)
  have nB := neg _ _ (ghost d0 d1 h10 h01 _ _ _ _ cB cB B B)
  refine ⟨g0 + g0 - g0 ∘ₗ f0 ∘ₗ g0, g1 + g1 - g1 ∘ₗ f1 ∘ₗ g1, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext x
    simp [c0, d0g]
  · ext x
    simp [c1, d1g]
  · convert nA using 1
    · ext x
      simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_add, map_sub]
      abel
    · ext x
      simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_add, map_sub]
      abel
  · convert nB using 1
    · ext x
      simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_add, map_sub]
      abel
    · ext x
      simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_add, map_sub]
      abel

lemma ev (f : ℤ →ₗ[ℤ] ℤ) (x : ℤ) : f x = x * f 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

lemma cuntz (n : ℕ) (hn : n ≠ 0) (d0 d1 : ℤ →ₗ[ℤ] ℤ) (h0 : d0 = 0)
    (h1 : d1 = (n : ℤ) • LinearMap.id) :
    Nonempty (H d0 d1 ≃+ ZMod n) ∧ Subsingleton (H d1 d0) ∧
      (∀ f0 f1 : ℤ →ₗ[ℤ] ℤ, IsChain d0 d1 f0 f1 ↔ f0 = f1) ∧
      (∀ f : ℤ →ₗ[ℤ] ℤ, Null d0 d1 f f ↔ (n : ℤ) ∣ f 1) ∧
      (∀ g0 g1 : ℤ →ₗ[ℤ] ℤ, OddChain d0 d1 g0 g1 ↔ g0 = 0) ∧
      (∀ g1 : ℤ →ₗ[ℤ] ℤ, OddNull d0 d1 0 g1 ↔ (n : ℤ) ∣ g1 1) ∧
      (∀ g0 g1 k0 k1 : ℤ →ₗ[ℤ] ℤ, OddChain d0 d1 g0 g1 → OddChain d0 d1 k0 k1 →
        g1 ∘ₗ k0 = 0 ∧ g0 ∘ₗ k1 = 0) := by
  have nz : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have a0 : ∀ x, d0 x = 0 := fun x => by rw [h0]; rfl
  have a1 : ∀ x, d1 x = (n : ℤ) * x := fun x => by rw [h1]; rfl
  have odd : ∀ g0 g1 : ℤ →ₗ[ℤ] ℤ, OddChain d0 d1 g0 g1 ↔ g0 = 0 := by
    intro g0 g1
    constructor
    · intro h
      apply LinearMap.ext_ring
      have := LinearMap.congr_fun h.1 1
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, a0, a1, map_zero, neg_zero] at this
      exact (mul_eq_zero.1 this).resolve_left nz
    · intro h
      constructor
      · ext
        simp [h, a0]
      · ext
        simp [h, a0]
  refine ⟨?_, ?_, ?_, ?_, odd, ?_, ?_⟩
  · let F : ker d0 →ₗ[ℤ] ZMod n :=
      (Int.castAddHom (ZMod n)).toIntLinearMap ∘ₗ (ker d0).subtype
    have hF : (range d1).comap (ker d0).subtype ≤ ker F := by
      intro z hz
      obtain ⟨x, hx⟩ := hz
      have hx' : z.1 = (n : ℤ) * x := by
        rw [← a1]; exact hx.symm
      show ((z.1 : ℤ) : ZMod n) = 0
      rw [hx']
      push_cast
      rw [ZMod.natCast_self, zero_mul]
    let G : H d0 d1 →ₗ[ℤ] ZMod n := Submodule.liftQ _ F hF
    refine ⟨AddEquiv.ofBijective G.toAddMonoidHom ⟨?_, ?_⟩⟩
    · show Function.Injective G
      rw [← ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.Quotient.mk_eq_zero]
      have : ((z.1 : ℤ) : ZMod n) = 0 := hq
      obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
      exact ⟨x, by rw [a1]; exact hx.symm⟩
    · intro y
      obtain ⟨x, hx⟩ := ZMod.intCast_surjective y
      exact ⟨Submodule.Quotient.mk ⟨x, mem_ker.2 (a0 x)⟩, hx⟩
  · have z : ∀ w : ker d1, w = 0 := by
      intro w
      have := mem_ker.1 w.2
      rw [a1] at this
      exact Subtype.ext ((mul_eq_zero.1 this).resolve_left nz)
    refine ⟨fun p q => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [z x, z y]
  · intro f0 f1
    constructor
    · intro h
      apply LinearMap.ext_ring
      have := LinearMap.congr_fun h.2 1
      simp only [LinearMap.comp_apply, a1, mul_one] at this
      rw [ev f0 (n : ℤ)] at this
      exact (mul_left_cancel₀ nz this).symm
    · rintro rfl
      constructor
      · ext
        simp [a0]
      · ext
        simp only [LinearMap.comp_apply, a1, mul_one]
        rw [ev f0 (n : ℤ)]
  · intro f
    constructor
    · rintro ⟨s0, s1, e, _⟩
      have := LinearMap.congr_fun e 1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, a0, a1, map_zero, add_zero] at this
      exact ⟨_, this⟩
    · rintro ⟨k, hk⟩
      refine ⟨k • LinearMap.id, 0, ?_, ?_⟩
      · apply LinearMap.ext_ring
        simp [a0, a1, hk]
      · apply LinearMap.ext_ring
        simp only [LinearMap.add_apply, LinearMap.comp_apply, a1, mul_one, LinearMap.zero_apply,
          map_zero, zero_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
        rw [hk, mul_comm]
  · intro g1
    constructor
    · rintro ⟨k0, k1, _, e⟩
      have := LinearMap.congr_fun e 1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, a1, mul_one] at this
      rw [ev k0 (n : ℤ), ← mul_sub] at this
      exact ⟨_, this⟩
    · rintro ⟨k, hk⟩
      refine ⟨0, k • LinearMap.id, ?_, ?_⟩
      · apply LinearMap.ext_ring
        simp [a0]
      · apply LinearMap.ext_ring
        simp [a1, hk]
  · intro g0 g1 k0 k1 hg hk
    rw [(odd g0 g1).1 hg, (odd k0 k1).1 hk, LinearMap.comp_zero, LinearMap.zero_comp]
    exact ⟨rfl, rfl⟩

end Work263984

open Work263984

theorem OMA.solution : type_of% @OMA.S_mo_263984.main := by
  refine ⟨?_, cuntz⟩
  intro R C0 C1 _ _ _ _ _ _ _ d0 d1 h10 h01 _ _
  exact ⟨lift_homology d0 d1 h10 h01, ghost d0 d1 h10 h01, detect d0 d1 h10 h01⟩
