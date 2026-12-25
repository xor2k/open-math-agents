import OMAStatements.S_mo_240299
import Mathlib

open TensorProduct

namespace OMA_Helpers

open OMA.S_mo_240299

universe u

/-- A finite module over an algebra vanishes when all its fibres over the base vanish. -/
lemma subsingleton_of_fib {R B C : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup C] [Module R C] [Module B C] [IsScalarTower R B C] [Module.Finite B C]
    (h : ∀ (t : PrimeSpectrum R) (c : C), (1 ⊗ₜ c : t.asIdeal.ResidueField ⊗[R] C) = 0) :
    Subsingleton C := by
  rw [← Module.support_eq_empty_iff (R := B), Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
  refine not_subsingleton_iff_nontrivial.mpr hp ?_
  refine subsingleton_of_forall_eq 0 fun z => ?_
  let t : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R B) p
  let f : t.asIdeal.ResidueField →ₐ[R] p.asIdeal.ResidueField :=
    Ideal.ResidueField.mapₐ t.asIdeal p.asIdeal (Algebra.ofId R B) rfl
  let g : t.asIdeal.ResidueField ⊗[R] C →ₗ[R] p.asIdeal.ResidueField ⊗[B] C :=
    TensorProduct.lift (LinearMap.mk₂ R (fun a c => f a ⊗ₜ[B] c)
      (fun a b c => by simp only [map_add, TensorProduct.add_tmul])
      (fun r a c => by simp only [map_smul, TensorProduct.smul_tmul'])
      (fun a b c => by simp only [TensorProduct.tmul_add])
      (fun r a c => by
        rw [← algebraMap_smul B r c, TensorProduct.tmul_smul, algebraMap_smul]))
  have key : ∀ c : C, (1 ⊗ₜ c : p.asIdeal.ResidueField ⊗[B] C) = 0 := by
    intro c
    have h1 : g (1 ⊗ₜ c) = 1 ⊗ₜ c := by
      change f 1 ⊗ₜ[B] c = 1 ⊗ₜ[B] c
      rw [map_one]
    rw [← h1, h t c, map_zero]
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul a c =>
    have : a ⊗ₜ[B] c = a • ((1 : p.asIdeal.ResidueField) ⊗ₜ[B] c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, key, smul_zero]

/-- Fibrewise containment of a kernel with flat cokernel implies containment. -/
lemma ker_le_of_fib {R B E F : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [IsNoetherianRing B] [AddCommGroup E] [Module R E] [Module B E] [IsScalarTower R B E]
    [Module.Finite B E] [AddCommGroup F] [Module R F] [Module B F] [IsScalarTower R B F]
    [Module.Flat R F] (q : E →ₗ[B] F) (hq : Function.Surjective q) (P : Submodule B E)
    (hPK : P ≤ LinearMap.ker q)
    (h : ∀ (t : PrimeSpectrum R) (y : t.asIdeal.ResidueField ⊗[R] E),
      fib t (q.restrictScalars R) y = 0 →
      y ∈ LinearMap.range (fib t (P.subtype.restrictScalars R))) :
    LinearMap.ker q ≤ P := by
  let K := LinearMap.ker q
  let P' : Submodule B K := P.comap K.subtype
  suffices hs : Subsingleton (K ⧸ P') by
    rw [Submodule.Quotient.subsingleton_iff] at hs
    intro y hy
    have : (⟨y, hy⟩ : K) ∈ P' := hs ▸ Submodule.mem_top
    exact this
  refine subsingleton_of_fib (R := R) (B := B) fun t c => ?_
  obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ c
  let s : K →ₗ[R] E := K.subtype.restrictScalars R
  let j : P →ₗ[R] K := (Submodule.inclusion hPK).restrictScalars R
  have hinj : Function.Injective (s.lTensor t.asIdeal.ResidueField) :=
    LinearMap.lTensor_injective_of_exact_of_flat (q.restrictScalars R) hq s
      Subtype.val_injective (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.2⟩) _
  have hy : fib t (q.restrictScalars R) (s.lTensor t.asIdeal.ResidueField (1 ⊗ₜ k)) = 0 := by
    have h2 : q k.1 = 0 := k.2
    change (1 : t.asIdeal.ResidueField) ⊗ₜ[R] (q k.1) = 0
    rw [h2, TensorProduct.tmul_zero]
  obtain ⟨p, hp⟩ := h t _ hy
  have hsj : P.subtype.restrictScalars R = s ∘ₗ j := rfl
  rw [hsj, fib, LinearMap.lTensor_comp, LinearMap.comp_apply] at hp
  have hp' := hinj hp
  have h0 : (P'.mkQ.restrictScalars R) ∘ₗ j = 0 := by
    ext z
    exact (Submodule.Quotient.mk_eq_zero P').mpr z.2
  have h1 : (P'.mkQ.restrictScalars R).lTensor t.asIdeal.ResidueField (1 ⊗ₜ k) = 0 := by
    rw [← hp', ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h0, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  exact h1

/-- Elements of the fibre killed by a surjection come from its kernel. -/
lemma mem_range_of_fib {R V N E : Type u} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E] (φ : V →ₗ[R] N)
    (hφ : Function.Surjective φ) (P : Submodule R E) (a : V →ₗ[R] E)
    (ha : ∀ v ∈ LinearMap.ker φ, a v ∈ P) (t : PrimeSpectrum R)
    (m : t.asIdeal.ResidueField ⊗[R] V) (hm : fib t φ m = 0) :
    fib t a m ∈ LinearMap.range (fib t P.subtype) := by
  have hE := lTensor_exact (R := R) (f := (LinearMap.ker φ).subtype) (g := φ)
    t.asIdeal.ResidueField (LinearMap.exact_subtype_ker_map φ) hφ
  obtain ⟨k, rfl⟩ := (hE m).mp hm
  let w : LinearMap.ker φ →ₗ[R] P :=
    LinearMap.codRestrict P (a ∘ₗ (LinearMap.ker φ).subtype) (fun c => ha c.1 c.2)
  refine ⟨fib t w k, ?_⟩
  have hw : P.subtype ∘ₗ w = a ∘ₗ (LinearMap.ker φ).subtype := rfl
  rw [fib, fib, fib, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hw,
    LinearMap.lTensor_comp, LinearMap.comp_apply]

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {ι : Type u}
  {X : SheafData A R ι}

lemma fib_ev (Q : FlatQuotient X) (t : PrimeSpectrum R) (i : ι) (m) :
    fib t (Q.ev i) (fib t Q.φ m) = fib t ((Q.q i).restrictScalars R) (fib t (X.e i) m) := by
  have : (Q.ev i) ∘ₗ Q.φ = (Q.q i).restrictScalars R ∘ₗ X.e i :=
    LinearMap.ext fun m => Q.ev_φ i m
  rw [fib, fib, fib, fib, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this,
    LinearMap.lTensor_comp, LinearMap.comp_apply]

lemma fib_surj (Q : FlatQuotient X) (t : PrimeSpectrum R) (H : RegularAt Q t) :
    Function.Surjective (fib t Q.φ) := by
  intro n
  have hq : ∀ i, Function.Surjective (fib t ((Q.q i).restrictScalars R)) := fun i =>
    LinearMap.lTensor_surjective _ (Q.q_surj i)
  choose x hx using fun i => hq i (fib t (Q.ev i) n)
  have c1 : ∀ i j y, fib t (Q.qo i j) (fib t (X.resl i j) y) =
      fib t (Q.resl i j) (fib t ((Q.q i).restrictScalars R) y) := by
    intro i j y
    have : Q.qo i j ∘ₗ X.resl i j = Q.resl i j ∘ₗ (Q.q i).restrictScalars R :=
      LinearMap.ext fun m => Q.q_resl i j m
    rw [fib, fib, fib, fib, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this,
      LinearMap.lTensor_comp, LinearMap.comp_apply]
  have c2 : ∀ i j y, fib t (Q.qo i j) (fib t (X.resr i j) y) =
      fib t (Q.resr i j) (fib t ((Q.q j).restrictScalars R) y) := by
    intro i j y
    have : Q.qo i j ∘ₗ X.resr i j = Q.resr i j ∘ₗ (Q.q j).restrictScalars R :=
      LinearMap.ext fun m => Q.q_resr i j m
    rw [fib, fib, fib, fib, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this,
      LinearMap.lTensor_comp, LinearMap.comp_apply]
  have c3 : ∀ i j, fib t (Q.resl i j) (fib t (Q.ev i) n) =
      fib t (Q.resr i j) (fib t (Q.ev j) n) := by
    intro i j
    have : Q.resl i j ∘ₗ Q.ev i = Q.resr i j ∘ₗ Q.ev j :=
      LinearMap.ext fun m => Q.ev_compat i j m
    rw [fib, fib, fib, fib, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this,
      LinearMap.lTensor_comp, LinearMap.comp_apply]
  obtain ⟨g, hg, hg'⟩ := H.h1 x (fun i j => by
    rw [map_sub, c1, c2, hx, hx, c3, sub_self])
  obtain ⟨m, hm⟩ := H.sections (fun i => x i - g i) (fun i j => by
    rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact hg' i j)
  refine ⟨m, ?_⟩
  rw [← sub_eq_zero]
  refine H.sectionsF _ fun i => ?_
  rw [map_sub, fib_ev, hm, map_sub, hx, hg i, sub_zero, sub_self]

lemma phi_surj (Q : FlatQuotient X) (H : ∀ t, RegularAt Q t) : Function.Surjective Q.φ := by
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  refine subsingleton_of_fib (R := R) (B := R) fun t c => ?_
  obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨m, hm⟩ := fib_surj Q t (H t) (1 ⊗ₜ n)
  have h0 : (LinearMap.range Q.φ).mkQ ∘ₗ Q.φ = 0 := LinearMap.range_mkQ_comp _
  have h1 : (LinearMap.range Q.φ).mkQ.lTensor t.asIdeal.ResidueField (1 ⊗ₜ n) = 0 := by
    rw [← hm, fib, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h0, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  simpa using h1

lemma ker_eq [IsNoetherianRing R] (Q : FlatQuotient X) (H : ∀ t, RegularAt Q t) (i : ι) :
    LinearMap.ker (Q.q i) =
      Submodule.span (X.B i) (X.e i '' (LinearMap.ker Q.φ : Set (R ⊗[A] X.M))) := by
  haveI : IsNoetherianRing (X.B i) := Algebra.FiniteType.isNoetherianRing R (X.B i)
  have hPK : Submodule.span (X.B i) (X.e i '' (LinearMap.ker Q.φ : Set (R ⊗[A] X.M))) ≤
      LinearMap.ker (Q.q i) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hm' : Q.φ m = 0 := hm
    change Q.q i (X.e i m) = 0
    rw [← Q.ev_φ, hm', map_zero]
  refine le_antisymm (ker_le_of_fib (R := R) (Q.q i) (Q.q_surj i) _ hPK fun t y hy => ?_) hPK
  refine (Submodule.span_le (p := (LinearMap.range (fib t
    ((Submodule.span (X.B i) (X.e i '' (LinearMap.ker Q.φ : Set (R ⊗[A] X.M)))).subtype.restrictScalars
      R))))).mpr ?_ ((H t).generated i y hy)
  rintro _ ⟨b, x, hx, hx', rfl⟩
  obtain ⟨m, hm⟩ := (H t).sections x hx
  have hφ : fib t Q.φ m = 0 := (H t).sectionsF _ fun l => by rw [fib_ev, hm, hx' l]
  have key := mem_range_of_fib Q.φ (phi_surj Q H)
    ((Submodule.span (X.B i) (X.e i '' (LinearMap.ker Q.φ : Set (R ⊗[A] X.M)))).restrictScalars R)
    ((LinearMap.lsmul (X.B i) (X.E i) b).restrictScalars R ∘ₗ X.e i)
    (fun v hv => Submodule.smul_mem _ b (Submodule.subset_span ⟨v, hv, rfl⟩)) t m hφ
  have hc : fib t ((LinearMap.lsmul (X.B i) (X.E i) b).restrictScalars R ∘ₗ X.e i) m =
      fib t ((LinearMap.lsmul (X.B i) (X.E i) b).restrictScalars R) (fib t (X.e i) m) :=
    LinearMap.lTensor_comp_apply _ _ _ m
  rw [hc, hm i] at key
  exact key

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_240299.main := by
  intro A R _ _ _ _ ι X
  refine ⟨fun Q H => ⟨OMA_Helpers.phi_surj Q H, OMA_Helpers.ker_eq Q H⟩, ?_⟩
  intro Q Q' H H' h i
  rw [OMA_Helpers.ker_eq Q H i, OMA_Helpers.ker_eq Q' H' i, h]
