import OMAStatements.S_mo_267562

open CategoryTheory OMA.S_mo_267562

namespace OMA.P_mo_267562

section Maps

variable {G X Z : Type} [Group G] [MulAction G X] [Groupoid.{0, 0} Z]
    (act : G → Z ⥤ Z) (u : 𝟭 Z ≅ act 1)
    (μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h))

private abbrev maps : Groupoid.{0, 0} (EquivMapObj (X := X) act u μ) where
  Hom p q := EquivMapHom (X := X) p q
  id p := ⟨fun x => 𝟙 (p.1.1 x), fun g x => by simp⟩
  comp f g := ⟨fun x => f.1 x ≫ g.1 x, fun k x => by
    rw [Functor.map_comp, ← Category.assoc, f.2 k x, Category.assoc, g.2 k x, ← Category.assoc]⟩
  id_comp f := Subtype.ext (funext fun x => Category.id_comp _)
  comp_id f := Subtype.ext (funext fun x => Category.comp_id _)
  assoc f g h := Subtype.ext (funext fun x => Category.assoc _ _ _)
  inv := fun {p q} f => ⟨fun x => Groupoid.inv (f.1 x), fun g x => by
    apply (cancel_epi (f.1 (g • x))).mp
    rw [← Category.assoc, ← f.2 g x, Category.assoc, ← Functor.map_comp,
      Groupoid.comp_inv, CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc,
      Groupoid.comp_inv, Category.id_comp]⟩
  inv_comp f := Subtype.ext (funext fun x => Groupoid.inv_comp _)
  comp_inv f := Subtype.ext (funext fun x => Groupoid.comp_inv _)

private lemma transport {f k : X → Z} (θ : ∀ x : X, f x ⟶ k x) {a b : X} (h : a = b) :
    eqToHom (congrArg f h) ≫ θ b = θ a ≫ eqToHom (congrArg k h) := by
  cases h
  simp

private def evaluate (x : X) :
    letI := maps (X := X) act u μ
    EquivMapObj (X := X) act u μ ⥤ Z :=
  letI := maps (X := X) act u μ
  { obj := fun p => p.1.1 x
    map := fun η => η.1 x
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

end Maps

private lemma attractor (R Z : Type) [CommRing R] [Groupoid.{0, 0} Z]
    (act : Rˣ → Z ⥤ Z) (u : 𝟭 Z ≅ act 1)
    (μ : ∀ g h : Rˣ, act h ⋙ act g ≅ act (g * h)) :
    ∃ (instA : Groupoid.{0, 0} (EquivMapObj (X := R) act u μ))
      (instF : Groupoid.{0, 0} (EquivMapObj (X := PUnit) act u μ)),
      letI := instA
      letI := instF
      ∃ (ev₀ : EquivMapObj (X := R) act u μ ⥤ EquivMapObj (X := PUnit) act u μ)
        (const : EquivMapObj (X := PUnit) act u μ ⥤ EquivMapObj (X := R) act u μ)
        (ev₁ : EquivMapObj (X := R) act u μ ⥤ Z),
        const ⋙ ev₀ = 𝟭 (EquivMapObj (X := PUnit) act u μ) ∧
        (∀ p, (ev₀.obj p).1.1 PUnit.unit = p.1.1 0) ∧
        (∀ p, ev₁.obj p = p.1.1 1) := by
  let instA := maps (X := R) act u μ
  let instF := maps (X := PUnit) act u μ
  refine ⟨instA, instF, ?_⟩
  let ev₀ : EquivMapObj (X := R) act u μ ⥤ EquivMapObj (X := PUnit) act u μ :=
    { obj := fun p =>
        ⟨⟨fun _ => p.1.1 0, fun g _ => eqToHom (congrArg p.1.1 (smul_zero g).symm) ≫ p.1.2 g 0⟩,
          ⟨fun _ => by simpa using p.2.1 0,
           fun g h _ => by
            have h1 : p.1.2 g 0 ≫ (act g).map (eqToHom (congrArg p.1.1 (smul_zero h).symm)) =
                eqToHom (congrArg (fun x => p.1.1 (g • x)) (smul_zero h).symm) ≫ p.1.2 g (h • 0) := by
              rw [eqToHom_map]
              exact (transport (fun x => p.1.2 g x) (smul_zero h).symm).symm
            simp only [eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc]
            rw [← Category.assoc (p.1.2 g 0), h1, ← p.2.2 g h 0]
            simp only [Category.assoc, eqToHom_trans_assoc]⟩⟩
      map := fun {p q} η =>
        ⟨fun _ => η.1 0, fun g _ => by
          simp only [Category.assoc, η.2 g 0]
          rw [← Category.assoc, transport (fun x => η.1 x) (smul_zero g).symm, Category.assoc]⟩
      map_id := fun p => Subtype.ext rfl
      map_comp := fun f g => Subtype.ext rfl }
  let const : EquivMapObj (X := PUnit) act u μ ⥤ EquivMapObj (X := R) act u μ :=
    { obj := fun q =>
        ⟨⟨fun _ => q.1.1 PUnit.unit, fun g _ => q.1.2 g PUnit.unit⟩,
          ⟨fun _ => by simpa using q.2.1 PUnit.unit,
           fun g h _ => by simpa using q.2.2 g h PUnit.unit⟩⟩
      map := fun {p q} η => ⟨fun _ => η.1 PUnit.unit, fun g _ => η.2 g PUnit.unit⟩
      map_id := fun p => Subtype.ext rfl
      map_comp := fun f g => Subtype.ext rfl }
  refine ⟨ev₀, const, evaluate act u μ (1 : R), ?_, fun _ => rfl, fun _ => rfl⟩
  have objEq : ∀ q, (const ⋙ ev₀).obj q = (𝟭 _).obj q := by
    intro q
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    funext g x
    simp [ev₀, const]
  refine CategoryTheory.Functor.ext objEq (fun p q η => ?_)
  refine Subtype.ext ?_
  funext x
  let F := evaluate act u μ x
  change F.map ((const ⋙ ev₀).map η) =
    F.map (eqToHom (objEq p) ≫ η ≫ eqToHom (objEq q).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change F.map η = 𝟙 _ ≫ F.map η ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

section Affine

open Polynomial
open scoped DirectSum

variable {A R : Type} [CommRing A] [CommRing R]
    (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

private lemma kill (ψ : (A ⧸ negDegIdeal 𝒜) →+* R)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) (hi : i < 0) :
    ψ (Ideal.Quotient.mk (negDegIdeal 𝒜) x) = 0 := by
  have hm : x ∈ negDegIdeal 𝒜 := Ideal.subset_span ⟨i, hi, hx⟩
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]

private lemma graded_ext {B : Type} [CommRing B] (f g : A →+* B)
    (h : ∀ i : ℤ, ∀ x : 𝒜 i, f x = g x) : f = g := by
  apply RingHom.ext
  refine DirectSum.Decomposition.inductionOn 𝒜 ?_ (fun {i} x => h i x) ?_
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

private lemma expand_exists (ψ : (A ⧸ negDegIdeal 𝒜) →+* R) :
    ∃ F : A →+* Polynomial R, ∀ (i : ℤ) (x : A), x ∈ 𝒜 i →
      F x = monomial i.toNat (ψ (Ideal.Quotient.mk (negDegIdeal 𝒜) x)) := by
  let f := ψ.comp (Ideal.Quotient.mk (negDegIdeal 𝒜))
  let d : ∀ i : ℤ, 𝒜 i →+ Polynomial R := fun i =>
    (monomial i.toNat).toAddMonoidHom.comp (f.toAddMonoidHom.comp (𝒜 i).subtype)
  have ho : d 0 (GradedMonoid.GOne.one (A := fun i : ℤ => ↥(𝒜 i))) = 1 := by
    change monomial 0 (f 1) = 1
    rw [map_one, monomial_zero_one]
  have hm : ∀ {i j : ℤ} (x : 𝒜 i) (y : 𝒜 j),
      d (i + j) (GradedMonoid.GMul.mul (A := fun k : ℤ => ↥(𝒜 k)) x y) = d i x * d j y := by
    intro i j x y
    change monomial (i + j).toNat (f (x.1 * y.1)) =
      monomial i.toNat (f x.1) * monomial j.toNat (f y.1)
    rw [map_mul, monomial_mul_monomial]
    by_cases hi : i < 0
    · have hx : f x.1 = 0 := kill 𝒜 ψ x.2 hi
      simp [hx]
    by_cases hj : j < 0
    · have hy : f y.1 = 0 := kill 𝒜 ψ y.2 hj
      simp [hy]
    rw [show (i + j).toNat = i.toNat + j.toNat by omega]
  refine ⟨(DirectSum.toSemiring d ho hm).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom, ?_⟩
  intro i x hx
  change DirectSum.toSemiring d ho hm (DirectSum.decompose 𝒜 x) = _
  rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.toSemiring_of]
  rfl

private lemma affine (A R : Type) [CommRing A] [CommRing R]
    (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜] :
    Nonempty (GradedAttrHom (R := R) 𝒜 ≃ ((A ⧸ negDegIdeal 𝒜) →+* R)) := by
  let π := Ideal.Quotient.mk (negDegIdeal 𝒜)
  let down : GradedAttrHom (R := R) 𝒜 → ((A ⧸ negDegIdeal 𝒜) →+* R) := fun φ =>
    Ideal.Quotient.lift (negDegIdeal 𝒜) ((evalRingHom (1 : R)).comp φ.1) (by
      have hle : negDegIdeal 𝒜 ≤ RingHom.ker ((evalRingHom (1 : R)).comp φ.1) := by
        refine Ideal.span_le.mpr ?_
        rintro a ⟨n, hn, ha⟩
        change eval 1 (φ.1 a) = 0
        rw [(φ.2 n a ha).1 hn, eval_zero]
      exact fun a ha => hle ha)
  have hd (φ : GradedAttrHom (R := R) 𝒜) (x : A) :
      down φ (π x) = eval 1 (φ.1 x) := rfl
  choose F hF using expand_exists (R := R) 𝒜
  let up : ((A ⧸ negDegIdeal 𝒜) →+* R) → GradedAttrHom (R := R) 𝒜 := fun ψ =>
    ⟨F ψ, fun n a ha => by
      rw [hF ψ n a ha]
      constructor
      · intro hn
        rw [kill 𝒜 ψ ha hn, map_zero]
      · intro m hm
        exact ⟨ψ (π a), by rw [hm, Int.toNat_natCast]⟩⟩
  refine ⟨⟨down, up, ?_, ?_⟩⟩
  · intro φ
    refine Subtype.ext (graded_ext 𝒜 _ _ ?_)
    intro i x
    change F (down φ) x.1 = φ.1 x.1
    rw [hF _ i _ x.2]
    change monomial i.toNat (down φ (π x.1)) = φ.1 x.1
    rw [hd]
    by_cases hi : i < 0
    · rw [(φ.2 i x.1 x.2).1 hi, eval_zero, map_zero]
    obtain ⟨r, hr⟩ := (φ.2 i x.1 x.2).2 i.toNat (by omega)
    rw [hr, eval_monomial, one_pow, mul_one]
  · intro ψ
    refine Ideal.Quotient.ringHom_ext (graded_ext 𝒜 _ _ ?_)
    intro i x
    change down (up ψ) (π x.1) = ψ (π x.1)
    rw [hd]
    change eval 1 (F ψ x.1) = ψ (π x.1)
    rw [hF ψ i _ x.2, eval_monomial, one_pow, mul_one]

end Affine

end OMA.P_mo_267562

open OMA.P_mo_267562

theorem OMA.solution : type_of% @OMA.S_mo_267562.main := by
  refine ⟨?_, ?_, attractor, ?_, affine⟩
  · intro G X Z _ _ _ act u μ
    exact ⟨maps act u μ, fun _ _ => ⟨Equiv.refl _⟩⟩
  · intro G X Z₀ _ _ _
    let inst : Groupoid (Discrete Z₀) := discreteGroupoid Z₀
    refine ⟨fun p q => ⟨fun a b => Subtype.ext (funext fun x => Subsingleton.elim (a.1 x) (b.1 x))⟩, ⟨?_⟩⟩
    refine
      { toFun := fun p => ⟨fun x => (p.1.1 x).as, fun g x => Discrete.eq_of_hom (p.1.2 g x)⟩
        invFun := fun f =>
          ⟨⟨fun x => Discrete.mk (f.1 x), fun g x => Discrete.eqToHom (f.2 g x)⟩,
            ⟨fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩
        left_inv := fun p => by
          refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
          funext g x
          exact Subsingleton.elim _ _
        right_inv := fun f => Subtype.ext rfl }
  · intro R H _ _ act u μ
    let p₀ : EquivMapObj (X := PUnit) act u μ :=
      ⟨⟨fun _ => SingleObj.star H, fun _ _ => 𝟙 _⟩,
        ⟨fun _ => by simp [u], fun _ _ _ => by simp [μ]⟩⟩
    let pA : EquivMapObj (X := R) act u μ :=
      ⟨⟨fun _ => SingleObj.star H, fun _ _ => 𝟙 _⟩,
        ⟨fun _ => by simp [u], fun _ _ _ => by simp [μ]⟩⟩
    refine ⟨p₀, pA, ⟨?_⟩, ⟨fun h => ⟨fun _ => h, fun _ _ => by simp [pA, act]⟩, ?_⟩⟩
    · exact
        { toFun := fun η => η.1 PUnit.unit
          invFun := fun h => ⟨fun _ => h, fun _ _ => by simp [p₀, act]⟩
          left_inv := fun η => Subtype.ext (funext fun x => rfl)
          right_inv := fun _ => rfl }
    · intro h₁ h₂ hh
      exact congrFun (congrArg Subtype.val hh) 0
