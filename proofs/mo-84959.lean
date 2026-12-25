import OMAStatements.S_mo_84959
import Mathlib

open OMA.S_mo_84959
open CategoryTheory Limits
open scoped TensorProduct

universe v u

namespace Aux84959

section conn
variable {k : Type} [Field k] {H : Type u} [Category.{v} H] (C : Cohesion H) (R : Realization k H)

theorem specMap_comp {A B D : Type} [CommRing A] [Algebra k A] [Module.Finite k A] [CommRing B] [Algebra k B] [Module.Finite k B]
    [CommRing D] [Algebra k D] [Module.Finite k D] (f : A →ₐ[k] B) (g : B →ₐ[k] D) : specMap g ≫ specMap f = specMap (g.comp f) := rfl
theorem specMap_id {A : Type} [CommRing A] [Algebra k A] [Module.Finite k A] : specMap (AlgHom.id k A) = 𝟙 (spec k A) := rfl

/-- the pieces of the space of A -/
abbrev S (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] : Type := C.shape.obj (R.j.obj (spec k A))

theorem S_ne (h : ∀ (K : Type) [Field K] [Algebra k K] [Module.Finite k K], Nonempty (Unique (S C R K)))
    (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [Nontrivial A] : Nonempty (S C R A) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  obtain ⟨u⟩ := h (A ⧸ m)
  exact ⟨C.shape.map (R.j.map (specMap (Ideal.Quotient.mkₐ k m))) u.default⟩

theorem S_prod (A B : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [CommRing B] [Algebra k B] [Module.Finite k B]
    (hA : Subsingleton (S C R A)) (hB : Subsingleton (S C R B)) : Subsingleton (S C R (A ⊗[k] B)) := by
  obtain ⟨l⟩ := R.prod A B
  have := C.shape_prod
  have l' := mapIsLimitOfPreservesOfIsLimit C.shape _ _ l
  constructor
  intro x y
  have : (↾fun _ : Unit => x : (Unit : Type) ⟶ S C R (A ⊗[k] B)) = ↾fun _ : Unit => y := by
    apply BinaryFan.IsLimit.hom_ext l'
    · ext; exact hA.elim _ _
    · ext; exact hB.elim _ _
  exact ConcreteCategory.congr_hom this ()

theorem S_coprod (A B : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [CommRing B] [Algebra k B] [Module.Finite k B]
    (hA : Nonempty (S C R A)) (hB : Nonempty (S C R B)) : ¬ Subsingleton (S C R (A × B)) := by
  intro hs
  obtain ⟨l⟩ := R.coprod A B
  have := C.adj₁.leftAdjoint_preservesColimits
  have l' := mapIsColimitOfPreservesOfIsColimit C.shape _ _ l
  obtain ⟨-, -, h⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨l'⟩
  obtain ⟨a⟩ := hA
  obtain ⟨b⟩ := hB
  refine Set.disjoint_left.1 h.disjoint ⟨a, rfl⟩ ⟨b, ?_⟩
  exact hs.elim _ _

theorem S_iso {A B : Type} [CommRing A] [Algebra k A] [Module.Finite k A] [CommRing B] [Algebra k B] [Module.Finite k B] (e : A ≃ₐ[k] B)
    (hA : Subsingleton (S C R A)) : Subsingleton (S C R B) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ x : S C R B, C.shape.map (R.j.map (specMap (e.symm : B →ₐ[k] A))) (C.shape.map (R.j.map (specMap (e : A →ₐ[k] B))) x) = x := by
    intro x
    have h : C.shape.map (R.j.map (specMap (e : A →ₐ[k] B))) ≫ C.shape.map (R.j.map (specMap (e.symm : B →ₐ[k] A))) = 𝟙 _ := by
      rw [← C.shape.map_comp, ← R.j.map_comp, specMap_comp, AlgEquiv.comp_symm, specMap_id, R.j.map_id, C.shape.map_id]
    exact ConcreteCategory.congr_hom h x
  rw [← key x, ← key y, hA.elim (C.shape.map (R.j.map (specMap (e : A →ₐ[k] B))) x)]

theorem surj (h : ∀ (K : Type) [Field K] [Algebra k K] [Module.Finite k K], Nonempty (Unique (S C R K)))
    (K : Type) [Field K] [Algebra k K] [Module.Finite k K] [Algebra.IsSeparable k K] : Function.Surjective (algebraMap k K) := by
  have hu := Algebra.FormallyUnramified.of_isSeparable k K
  obtain ⟨t, ht, ht1⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 hu
  have hmul : ∀ z : K ⊗[k] K, z * t = (Algebra.TensorProduct.lmul' k z ⊗ₜ[k] (1 : K)) * t := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.add_tmul, add_mul]
    | tmul a b =>
      have h1 : ((1 : K) ⊗ₜ[k] b) * t = (b ⊗ₜ[k] (1 : K)) * t := by have := ht b; rwa [sub_mul, sub_eq_zero] at this
      have h2 : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : K)) * ((1 : K) ⊗ₜ[k] b) := by simp
      rw [h2, mul_assoc, h1, ← mul_assoc]
      simp
  have hid : IsIdempotentElem t := by
    have := hmul t
    rwa [ht1, ← Algebra.TensorProduct.one_def, one_mul] at this
  rw [← Algebra.isEpi_iff_surjective_algebraMap_of_finite, Algebra.isEpi_iff_forall_one_tmul_eq]
  by_contra hne
  have t1 : t ≠ 1 := by
    rintro rfl
    exact hne fun a => by have := ht a; rwa [mul_one, sub_eq_zero] at this
  have t0 : t ≠ 0 := by rintro rfl; simp at ht1
  have hA : Nontrivial ((K ⊗[k] K) ⧸ Ideal.span {t}) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    exact fun h => t1 ((IsIdempotentElem.iff_eq_one_of_isUnit h).1 hid)
  have hB : Nontrivial ((K ⊗[k] K) ⧸ Ideal.span {1 - t}) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    exact fun h => t0 (by simpa using (IsIdempotentElem.iff_eq_one_of_isUnit h).1 hid.one_sub)
  let e := AlgEquiv.prodQuotientOfIsIdempotentElem k hid hid.one_sub (by simp) (by rw [mul_sub, mul_one, hid.eq, sub_self])
  have hK : Subsingleton (S C R K) := by obtain ⟨u⟩ := h K; infer_instance
  exact S_coprod C R _ _ (S_ne C R h _) (S_ne C R h _) (S_iso C R e (S_prod C R K K hK hK))

theorem part1 (h : ∀ (K : Type) [Field K] [Algebra k K] [Module.Finite k K], Nonempty (Unique (S C R K))) : IsSepClosed k := by
  refine IsSepClosed.of_exists_root k fun p hm hp hs => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure k) p (Polynomial.degree_pos_of_irreducible hp).ne'
  have hxs : IsSeparable k x := hs.of_dvd (minpoly.dvd _ _ hx)
  have : Algebra.IsSeparable k (IntermediateField.adjoin k {x}) := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).2 hxs
  have : Module.Finite k (IntermediateField.adjoin k {x}) := IntermediateField.adjoin.finiteDimensional hxs.isIntegral
  obtain ⟨a, ha⟩ := surj C R h (IntermediateField.adjoin k {x}) ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
  refine ⟨a, ?_⟩
  have hax : algebraMap k (AlgebraicClosure k) a = x := congrArg Subtype.val ha
  rw [← hax, Polynomial.aeval_algebraMap_apply] at hx
  exact (map_eq_zero _).1 hx
end conn

section triv
/-- sets are cohesive over sets -/
def C0 : Cohesion Type where
  shape := 𝟭 _
  disc := 𝟭 _
  points := 𝟭 _
  codisc := 𝟭 _
  adj₁ := Adjunction.id
  adj₂ := Adjunction.id
  adj₃ := Adjunction.id
  full := inferInstance
  faithful := inferInstance
  shape_prod := inferInstance

theorem C0p : C0.PiecesHavePoints := fun X x => ⟨x, rfl⟩

variable (k : Type) [Field k]

/-- geometric points -/
noncomputable def J : (FinAlg k)ᵒᵖ ⥤ Type where
  obj A := A.unop.obj →ₐ[k] AlgebraicClosure k
  map f := ↾fun x => x.comp f.unop.hom.hom

section alg
variable {k} {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {Ω : Type} [Field Ω] [Algebra k Ω]

theorem fst_inj {f g : A →ₐ[k] Ω} (h : f.comp (AlgHom.fst k A B) = g.comp (AlgHom.fst k A B)) : f = g :=
  AlgHom.ext fun a => DFunLike.congr_fun h ((a, 0) : A × B)
theorem snd_inj {f g : B →ₐ[k] Ω} (h : f.comp (AlgHom.snd k A B) = g.comp (AlgHom.snd k A B)) : f = g :=
  AlgHom.ext fun a => DFunLike.congr_fun h ((0, a) : A × B)
theorem disj {f : A →ₐ[k] Ω} {g : B →ₐ[k] Ω} (h : f.comp (AlgHom.fst k A B) = g.comp (AlgHom.snd k A B)) : False := by
  have e : f 1 = g 0 := DFunLike.congr_fun h ((1, 0) : A × B)
  rw [map_one, map_zero] at e
  exact one_ne_zero e
theorem cover (φ : A × B →ₐ[k] Ω) : (∃ f : A →ₐ[k] Ω, f.comp (AlgHom.fst k A B) = φ) ∨ ∃ g : B →ₐ[k] Ω, g.comp (AlgHom.snd k A B) = φ := by
  have h1 : φ (1, 0) + φ (0, 1) = 1 := by
    rw [← map_add, show ((1, 0) + (0, 1) : A × B) = 1 by ext <;> simp, map_one]
  have h2 : φ (1, 0) * φ (0, 1) = 0 := by
    rw [← map_mul, show ((1, 0) * (0, 1) : A × B) = 0 by ext <;> simp, map_zero]
  rcases mul_eq_zero.1 h2 with h | h
  · right
    rw [h, zero_add] at h1
    refine ⟨AlgHom.ofLinearMap (φ.toLinearMap ∘ₗ LinearMap.inr k A B) h1 fun x y => ?_, ?_⟩
    · change φ (0, x * y) = φ (0, x) * φ (0, y)
      rw [← map_mul]; congr 1; ext <;> simp
    · refine AlgHom.ext fun z => ?_
      change φ (0, z.2) = φ z
      have : z = (1, 0) * z + (0, z.2) := by ext <;> simp
      conv_rhs => rw [this, map_add, map_mul, h, zero_mul, zero_add]
  · left
    rw [h, add_zero] at h1
    refine ⟨AlgHom.ofLinearMap (φ.toLinearMap ∘ₗ LinearMap.inl k A B) h1 fun x y => ?_, ?_⟩
    · change φ (x * y, 0) = φ (x, 0) * φ (y, 0)
      rw [← map_mul]; congr 1; ext <;> simp
    · refine AlgHom.ext fun z => ?_
      change φ (z.1, 0) = φ z
      have : z = (0, 1) * z + (z.1, 0) := by ext <;> simp
      conv_rhs => rw [this, map_add, map_mul, h, zero_mul, zero_add]

def lft (f : A →ₐ[k] Ω) (g : B →ₐ[k] Ω) : A ⊗[k] B →ₐ[k] Ω := Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _
theorem lft1 (f : A →ₐ[k] Ω) (g : B →ₐ[k] Ω) : (lft f g).comp Algebra.TensorProduct.includeLeft = f := by ext a; simp [lft]
theorem lft2 (f : A →ₐ[k] Ω) (g : B →ₐ[k] Ω) : (lft f g).comp Algebra.TensorProduct.includeRight = g := by ext a; simp [lft]
theorem lftu {f : A →ₐ[k] Ω} {g : B →ₐ[k] Ω} {m : A ⊗[k] B →ₐ[k] Ω} (h1 : m.comp Algebra.TensorProduct.includeLeft = f)
    (h2 : m.comp Algebra.TensorProduct.includeRight = g) : m = lft f g := by
  subst h1 h2
  refine Algebra.TensorProduct.ext' fun a b => ?_
  simp [lft, ← map_mul]
end alg

section
variable (A B : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [CommRing B] [Algebra k B] [Module.Finite k B]
theorem R0p : Nonempty (IsLimit (BinaryFan.mk ((J k).map (specMap (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)))
      ((J k).map (specMap (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B))))) := by
  refine ⟨BinaryFan.isLimitMk (fun s => ↾fun x => (lft (s.fst x : A →ₐ[k] AlgebraicClosure k) (s.snd x : B →ₐ[k] AlgebraicClosure k) :
    A ⊗[k] B →ₐ[k] AlgebraicClosure k)) ?_ ?_ ?_⟩
  · intro s; exact ConcreteCategory.hom_ext _ _ fun x => lft1 (s.fst x : A →ₐ[k] AlgebraicClosure k) (s.snd x : B →ₐ[k] AlgebraicClosure k)
  · intro s; exact ConcreteCategory.hom_ext _ _ fun x => lft2 (s.fst x : A →ₐ[k] AlgebraicClosure k) (s.snd x : B →ₐ[k] AlgebraicClosure k)
  · intro s m h1 h2
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have e1 : (m x : A ⊗[k] B →ₐ[k] AlgebraicClosure k).comp Algebra.TensorProduct.includeLeft = s.fst x := ConcreteCategory.congr_hom h1 x
    have e2 : (m x : A ⊗[k] B →ₐ[k] AlgebraicClosure k).comp Algebra.TensorProduct.includeRight = s.snd x := ConcreteCategory.congr_hom h2 x
    exact lftu e1 e2
theorem R0c : Nonempty (IsColimit (BinaryCofan.mk ((J k).map (specMap (AlgHom.fst k A B))) ((J k).map (specMap (AlgHom.snd k A B))))) := by
  rw [Types.binaryCofan_isColimit_iff]
  refine ⟨fun (f g : A →ₐ[k] AlgebraicClosure k) h => fst_inj (B := B) h, fun (f g : B →ₐ[k] AlgebraicClosure k) h => snd_inj (A := A) h, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro φ ⟨f, hf⟩ ⟨g, hg⟩
    exact disj (f := (f : A →ₐ[k] AlgebraicClosure k)) (g := (g : B →ₐ[k] AlgebraicClosure k)) (hf.trans hg.symm)
  · rw [codisjoint_iff_le_sup]
    intro φ _
    exact cover (φ : A × B →ₐ[k] AlgebraicClosure k)
end

noncomputable def R0 : Realization k Type where
  j := J k
  prod A B := R0p k A B
  coprod A B := R0c k A B
end triv

section ann
theorem gauss (k : Type) [NormedField k] [IsUltrametricDist k] (r : ℝ) (hr : 0 < r) :
    ∃ w : AbsoluteValue (Polynomial k) ℝ, IsNonarchimedean w ∧ (∀ a, w (Polynomial.C a) = ‖a‖) ∧ w Polynomial.X = r := by
  let v : AbsoluteValue k ℝ := NormedField.toAbsoluteValue k
  have hna : IsNonarchimedean v := fun x y => IsUltrametricDist.norm_add_le_max x y
  have ha := Polynomial.gaussNorm_isAbsoluteValue (v := v) hna hr
  refine ⟨@IsAbsoluteValue.toAbsoluteValue _ _ _ _ _ _ ha, ?_, ?_, ?_⟩
  · exact Polynomial.isNonarchimedean_gaussNorm v hna hr.le
  · intro a; exact Polynomial.gaussNorm_C v r a
  · have := Polynomial.gaussNorm_monomial v r 1 (1 : k)
    rw [Polynomial.monomial_one_one_eq_X] at this
    refine this.trans ?_
    rw [map_one, one_mul, pow_one]
end ann
end Aux84959

theorem OMA.solution : type_of% @OMA.S_mo_84959.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ H _ C R h
    exact Aux84959.part1 C R h
  · intro k _
    refine ⟨Aux84959.C0, Aux84959.R0 k, Aux84959.C0p, fun A _ _ _ => ⟨Equiv.refl (A →ₐ[k] AlgebraicClosure k)⟩, fun _ K _ _ _ => ?_⟩
    letI : Algebra K (AlgebraicClosure k) := (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k).toRingHom.toAlgebra
    haveI : IsScalarTower k K (AlgebraicClosure k) := IsScalarTower.of_algHom (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k)
    exact ⟨(inferInstance : Unique (K →ₐ[k] AlgebraicClosure k))⟩
  · intro k _ _ r hr hne
    refine ⟨Aux84959.gauss k r hr, fun H _ C hC X ⟨e⟩ => ⟨fun x => ?_⟩⟩
    obtain ⟨y, -⟩ := hC X x
    have h0 : IsEmpty (C.points.obj X) := ⟨fun p => hne _ (e p).2⟩
    -- the pieces of an empty discrete object
    have h1 : C.points.obj X ⟶ PEmpty := ↾fun p => (h0.false p).elim
    exact ((C.adj₁.homEquiv _ PEmpty).symm (C.disc.map h1) y).elim
