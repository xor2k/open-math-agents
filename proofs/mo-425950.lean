import OMAStatements.S_mo_425950
open OMA.S_mo_425950
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

namespace Descent425950

open scoped TensorProduct
open Polynomial

abbrev k (p : ℕ) := ULift.{u} (ZMod p)
abbrev K (p : ℕ) [Fact p.Prime] := AlgebraicClosure (k.{u} p)

variable (p : ℕ) [Fact p.Prime]

lemma fp_fixed (x : k.{u} p) : x ^ p = x :=
  ULift.ext _ _ (ZMod.pow_card x.down)

noncomputable def sigma : K.{u} p →ₐ[k.{u} p] K.{u} p :=
  { frobenius (K p) p with
    commutes' := fun x => by
      change algebraMap (k p) (K p) x ^ p = _
      rw [← map_pow, fp_fixed] }

lemma fixed_scalar (x : K.{u} p) (hx : sigma p x = x) :
    ∃ a : k.{u} p, algebraMap (k p) (K p) a = x := by
  classical
  let f : (K.{u} p)[X] := X ^ p - X
  have hp := (Fact.out : p.Prime).one_lt
  have hd : f.natDegree = p := by
    have hlt : (X : (K.{u} p)[X]).natDegree < (X ^ p : (K.{u} p)[X]).natDegree := by
      simpa using hp
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow p)
  have hn : f ≠ 0 := by
    intro h
    simp [h] at hd
    omega
  let s : Finset (K.{u} p) := Finset.univ.image (algebraMap (k p) (K p))
  have hs : s ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hn]
    simp [f, IsRoot, ← map_pow, fp_fixed]
  have hc : s.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (k p) (K p)).injective]
    simp [ZMod.card]
  have he : s = f.roots.toFinset := Finset.eq_of_subset_of_card_le hs (by
    rw [hc]
    exact ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (le_of_eq hd))
  have hmem : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hn]
    simpa [f, IsRoot, sigma, frobenius_def] using sub_eq_zero.mpr hx
  rw [← he] at hmem
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
  exact ⟨a, ha⟩

noncomputable instance (priority := 2000) : Module (k.{u} p) (K.{u} p) :=
  Algebra.toModule

variable (A : Type u) [CommRing A] [Algebra (k.{u} p) A]

abbrev T := K.{u} p ⊗[k.{u} p] A

noncomputable def incl : A →+* T p A := Algebra.TensorProduct.includeRight.toRingHom

noncomputable def tau : T p A →+* T p A :=
  (Algebra.TensorProduct.map (sigma p) (AlgHom.id (k p) A)).toRingHom

@[simp] lemma tau_tmul (x : K.{u} p) (a : A) :
    tau p A (x ⊗ₜ[k p] a) = sigma p x ⊗ₜ[k p] a := by
  exact Algebra.TensorProduct.map_tmul _ _ _ _

@[simp] lemma tau_incl (a : A) : tau p A (incl p A a) = incl p A a := by
  change tau p A (1 ⊗ₜ[k p] a) = _
  rw [tau_tmul, map_one]
  rfl

set_option maxHeartbeats 2000000 in
lemma tensor_equalizer :
    Function.Injective (incl p A) ∧
    ∀ x : T p A, tau p A x = x → ∃ a, incl p A a = x := by
  classical
  let b := Module.Free.chooseBasis (k p) A
  let c := Algebra.TensorProduct.basis (K p) b
  have hc (x : T p A) (i : Module.Free.ChooseBasisIndex (k p) A) :
      c.repr (tau p A x) i = sigma p (c.repr x i) := by
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      have hzero : c.repr 0 i = 0 := congrArg (fun w => w i) c.repr.map_zero
      exact hzero.trans ((map_zero (sigma p)).trans hzero.symm).symm
    | tmul x a =>
      rw [tau_tmul]
      change ((Algebra.TensorProduct.basis (K p) b).repr (sigma p x ⊗ₜ[k p] a)) i =
        sigma p (((Algebra.TensorProduct.basis (K p) b).repr (x ⊗ₜ[k p] a)) i)
      rw [Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.basis_repr_tmul]
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul, AlgHom.commutes]
    | add x y hx hy =>
      have hl (z w : T p A) : c.repr (z+w) i = c.repr z i + c.repr w i :=
        congrArg (fun v => v i) (c.repr.map_add z w)
      calc
        c.repr (tau p A (x+y)) i = c.repr (tau p A x + tau p A y) i :=
          congrArg (fun z : T p A => c.repr z i) ((tau p A).map_add x y)
        _ = c.repr (tau p A x) i + c.repr (tau p A y) i := hl _ _
        _ = _ := by rw [hx, hy, hl, map_add]
  have hi (a : A) (i : Module.Free.ChooseBasisIndex (k p) A) :
      c.repr (incl p A a) i = algebraMap (k p) (K p) (b.repr a i) := by
    change c.repr (1 ⊗ₜ[k p] a) i = _
    simp [c, Algebra.TensorProduct.basis_repr_tmul]
  refine ⟨?_, ?_⟩
  · intro a a' h
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    apply (algebraMap (k p) (K p)).injective
    simpa only [hi] using congrArg (fun x => c.repr x i) h
  · intro x hx
    have H (i) : ∃ a : k p, algebraMap (k p) (K p) a = c.repr x i :=
      fixed_scalar p _ (by rw [← hc, hx])
    choose a ha using H
    let w : Module.Free.ChooseBasisIndex (k p) A →₀ k p :=
      Finsupp.onFinset (c.repr x).support a (by
        intro i hi
        by_contra hn
        have hzero := Finsupp.notMem_support_iff.mp hn
        apply hi
        apply (algebraMap (k p) (K p)).injective
        rw [ha, hzero, map_zero])
    refine ⟨b.repr.symm w, c.repr.injective ?_⟩
    apply Finsupp.ext
    intro i
    simp [hi, w, ha]

open Function

lemma sigma_period (x : K.{u} p) : ∃ n > 0, IsPeriodicPt (sigma p) n x := by
  classical
  let L := IntermediateField.adjoin (k p) ({x} : Set (K p))
  letI : FiniteDimensional (k p) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  letI : Finite L := Module.finite_of_finite (k p)
  let z : L := ⟨x, IntermediateField.mem_adjoin_simple_self (k p) x⟩
  let g : L → L := fun a => a ^ p
  let f : ℕ → L := fun n => g^[n] z
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hg : Injective g := by
    intro a b h
    apply Subtype.ext
    have hh : sigma p (a : K p) = sigma p (b : K p) := congrArg Subtype.val h
    exact (sigma p).injective hh
  have hi {i j : ℕ} (hij : i < j) (he : f i = f j) :
      ∃ n > 0, IsPeriodicPt g n z := by
    refine ⟨j-i, by omega, ?_⟩
    apply hg.iterate i
    change g^[i] (g^[j-i] z) = g^[i] z
    rw [← iterate_add_apply, show i + (j-i) = j by omega]
    exact he.symm
  obtain ⟨n, hn, hz⟩ := (lt_or_gt_of_ne hij).elim (fun h => hi h he) (fun h => hi h he.symm)
  refine ⟨n, hn, ?_⟩
  have hh : Semiconj (fun a : L => (a : K p)) g (sigma p) := fun _ => rfl
  exact ((hh.iterate_right n z).symm.trans (congrArg Subtype.val hz))

lemma tau_period (x : T p A) : ∃ n > 0, IsPeriodicPt (tau p A) n x := by
  have hadd (x y : T p A) (n : ℕ) :
      (tau p A)^[n] (x+y) = (tau p A)^[n] x + (tau p A)^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply', ih, map_add]
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, Nat.one_pos, map_zero _⟩
  | tmul x a =>
    obtain ⟨n, hn, hx⟩ := sigma_period p x
    have hs : Semiconj (fun b => b ⊗ₜ[k p] a) (sigma p) (tau p A) :=
      fun b => (tau_tmul p A b a).symm
    exact ⟨n, hn, (hs.iterate_right n x).symm.trans (congrArg (fun b : K p => b ⊗ₜ[k p] a) hx)⟩
  | add x y hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, hy⟩ := hy
    refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
    change (tau p A)^[n*m] (x+y) = x+y
    rw [hadd, hx.mul_const m, Nat.mul_comm n m, hy.mul_const n]

lemma basis_descent (U : TopologicalSpace.Opens (PrimeSpectrum (T p A)))
    (hU : ∀ q, PrimeSpectrum.comap (tau p A) q ∈ U ↔ q ∈ U)
    (x : PrimeSpectrum (T p A)) (hx : x ∈ U) :
    ∃ a : A, incl p A a ∉ x.asIdeal ∧
      ∀ q : PrimeSpectrum (T p A), incl p A a ∉ q.asIdeal → q ∈ U := by
  classical
  obtain ⟨_, ⟨t, rfl⟩, ht, hsub⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hx
  obtain ⟨n, hn, hp⟩ := tau_period p A t
  let c : ℕ → T p A := fun i => (tau p A)^[i] t
  let P : (T p A)[X] := ∏ i ∈ Finset.range n, (X - C (c i))
  let Q : (T p A)[X] := P - X^n
  have hc (i : ℕ) : tau p A (c i) = c (i+1) := (iterate_succ_apply' _ _ _).symm
  have hP : P.map (tau p A) = P := by
    obtain ⟨m, hm⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    have hcn : c n = c 0 := hp
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hc]
    simp only [hm] at hcn ⊢
    conv_rhs => rw [Finset.prod_range_succ']
    rw [Finset.prod_range_succ, hcn]
  have hQ : Q.map (tau p A) = Q := by
    simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hP]
  have hx' : t ∉ x.asIdeal := ht
  have hne : Q.map (Ideal.Quotient.mk x.asIdeal) ≠ 0 := by
    letI := x.isPrime
    intro h
    let e := Ideal.Quotient.mk x.asIdeal
    have he : P.map e = X^n := by
      apply sub_eq_zero.mp
      simpa only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using h
    have h0 : P.eval t = 0 := by
      rw [show P = _ from rfl, Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
      simp [c]
    have H := congrArg (Polynomial.eval (e t)) he
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero] at H
    have H' : (e t)^n = 0 := by simpa using H.symm
    have hmem : t ^ n ∈ x.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa only [map_pow] using H')
    exact hx' ((x.isPrime.pow_mem_iff_mem n hn).mp hmem)
  have hex : ∃ i, Q.coeff i ∉ x.asIdeal := by
    by_contra! h
    apply hne
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
  obtain ⟨i, hi⟩ := hex
  have hfix : tau p A (Q.coeff i) = Q.coeff i := by
    rw [← Polynomial.coeff_map, hQ]
  obtain ⟨a, ha⟩ := (tensor_equalizer p A).2 _ hfix
  refine ⟨a, ha ▸ hi, ?_⟩
  intro q hq
  by_contra hW
  have hall (z : PrimeSpectrum (T p A)) (hz : z ∉ U) (j : ℕ) : c j ∈ z.asIdeal := by
    induction j generalizing z with
    | zero =>
      by_contra hn
      exact hz (hsub ((PrimeSpectrum.mem_basicOpen _ _).mpr hn))
    | succ j ih =>
      rw [← hc]
      exact ih _ (fun h => hz ((hU _).mp h))
  let e := Ideal.Quotient.mk q.asIdeal
  have hz : Q.map e = 0 := by
    have hmap (j : ℕ) : e (c j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hall q hW j)
    simp [Q, P, Polynomial.map_prod, hmap]
  apply hq
  rw [ha, ← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, hz, Polynomial.coeff_zero]

noncomputable abbrev sp (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

noncomputable abbrev sm {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    sp S ⟶ sp R := Spec.map (CommRingCat.ofHom f)

lemma sm_comp {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    (f : R →+* S) (g : S →+* B) : sm (g.comp f) = sm g ≫ sm f := by
  exact Scheme.Spec.map_comp (CommRingCat.ofHom g).op (CommRingCat.ofHom f).op

noncomputable abbrev leftIncl : K.{u} p →+* T p A := Algebra.TensorProduct.includeLeftRingHom

lemma tensor_pb : IsPullback (sm (incl p A)) (sm (leftIncl p A))
    (sm (algebraMap (k p) A)) (closureToPrimeField p) :=
  ((CommRingCat.isPushout_tensorProduct (k p) (K p) A).op.map Scheme.Spec)

lemma tensor_fst : sm (tau p A) ≫ sm (incl p A) = sm (incl p A) := by
  rw [← sm_comp]
  exact congrArg sm (RingHom.ext (tau_incl p A))

lemma tensor_snd : sm (tau p A) ≫ sm (leftIncl p A) =
    sm (leftIncl p A) ≫ closureFrobenius p := by
  change _ = _ ≫ sm (frobenius (K p) p)
  rw [← sm_comp, ← sm_comp]
  congr 1

lemma base_flat : Flat (closureToPrimeField.{u} p) := by
  change Flat (sm (algebraMap (k p) (K p)))
  infer_instance

lemma base_surj : AlgebraicGeometry.Surjective (closureToPrimeField.{u} p) := by
  change AlgebraicGeometry.Surjective (sm (algebraMap (k p) (K p)))
  infer_instance

lemma pb_surj {X Y : Scheme.{u}} {y : Y ⟶ primeFieldSpec p}
    {q : X ⟶ Y} {r : X ⟶ closureSpec p}
    (h : IsPullback q r y (closureToPrimeField p)) : AlgebraicGeometry.Surjective q := by
  letI := base_surj.{u} p
  have he : q = h.isoPullback.hom ≫ pullback.fst y (closureToPrimeField p) := by simp
  rw [he]
  infer_instance

lemma pb_epi {X Y : Scheme.{u}} {y : Y ⟶ primeFieldSpec p}
    {q : X ⟶ Y} {r : X ⟶ closureSpec p}
    (h : IsPullback q r y (closureToPrimeField p)) : Epi q := by
  letI := base_flat.{u} p
  letI := pb_surj p h
  have he : q = h.isoPullback.hom ≫ pullback.fst y (closureToPrimeField p) := by simp
  haveI : Flat q := by
    rw [he]
    infer_instance
  exact Flat.epi_of_flat_of_surjective q

lemma affine_factor {Z : Scheme.{u}} [IsAffine Z]
    (f : sp (T p A) ⟶ Z) (hf : sm (tau p A) ≫ f = f) :
    ∃ g : sp A ⟶ Z, sm (incl p A) ≫ g = f := by
  obtain ⟨m, hm⟩ := Scheme.Spec.map_surjective (f ≫ Z.isoSpec.hom)
  let m' : Γ(Z, ⊤) →+* T p A := m.unop.hom
  change sm m' = _ at hm
  have he : (tau p A).comp m' = m' := by
    have H : sm ((tau p A).comp m') = sm m' := by
      rw [sm_comp, hm, ← Category.assoc, hf]
    exact congrArg (fun t => t.unop.hom) (Scheme.Spec.map_injective H)
  have h (a : Γ(Z, ⊤)) : ∃ b, incl p A b = m' a :=
    (tensor_equalizer p A).2 _ (DFunLike.congr_fun he a)
  choose g hg using h
  have inj := (tensor_equalizer p A).1
  let g' : Γ(Z, ⊤) →+* A :=
    { toFun := g
      map_zero' := inj (by simp [hg])
      map_one' := inj (by simp [hg])
      map_add' := fun a b => inj (by simp [hg])
      map_mul' := fun a b => inj (by simp [hg]) }
  refine ⟨sm g' ≫ Z.isoSpec.inv, ?_⟩
  have hh : (incl p A).comp g' = m' := RingHom.ext hg
  rw [← Category.assoc, ← sm_comp, hh, hm]
  simp

section Geometry

variable {X Y Z : Scheme.{u}} {y : Y ⟶ primeFieldSpec p}
  {q : X ⟶ Y} {r : X ⟶ closureSpec p}
  {s : X ⟶ X}

lemma chart (h : IsPullback q r y (closureToPrimeField p))
    (hsq : s ≫ q = q) (hsr : s ≫ r = r ≫ closureFrobenius p)
    (j : sp A ⟶ Y) (hj : j ≫ y = sm (algebraMap (k p) A)) :
    ∃ l : sp (T p A) ⟶ X,
      IsPullback l (sm (incl p A)) q j ∧
      sm (tau p A) ≫ l = l ≫ s := by
  have hh := tensor_pb p A
  rw [← hj] at hh
  have w : (sm (incl p A) ≫ j) ≫ y = sm (leftIncl p A) ≫ closureToPrimeField p := by
    simpa only [Category.assoc] using hh.w
  let l := h.lift (sm (incl p A) ≫ j) (sm (leftIncl p A)) w
  have lq : l ≫ q = sm (incl p A) ≫ j := h.lift_fst _ _ _
  have lr : l ≫ r = sm (leftIncl p A) := h.lift_snd _ _ _
  rw [← lr] at hh
  refine ⟨l, (IsPullback.of_right hh.flip lq h.flip), h.hom_ext ?_ ?_⟩
  · simp only [Category.assoc, hsq, lq]
    rw [← Category.assoc, tensor_fst]
  · simp only [Category.assoc, hsr, lr]
    rw [← Category.assoc, tensor_snd, lr]

lemma range_pb {D E : Scheme.{u}} {l : D ⟶ X} {d : D ⟶ E} {j : E ⟶ Y}
    (hh : IsPullback l d q j) : Set.range l = q ⁻¹' Set.range j := by
  have he : l = hh.isoPullback.hom ≫ pullback.fst q j := by simp
  rw [← Scheme.Pullback.range_fst, he]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨hh.isoPullback.hom z,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,hw⟩ := hh.isoPullback.hom.surjective z
    exact ⟨w,by rw [Scheme.Hom.comp_apply,hw]⟩

lemma affine_nbhd (h : IsPullback q r y (closureToPrimeField p))
    (hsq : s ≫ q = q) (hsr : s ≫ r = r ≫ closureFrobenius p)
    (f : X ⟶ Z) (hf : s ≫ f = f) (x : X) (V : Z.Opens)
    (hx : f x ∈ V) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ q x ∈ U ∧
      ∀ t : X, q t ∈ U → f t ∈ V := by
  classical
  obtain ⟨U, hU, hxu, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (Y.isBasis_affineOpens) (show q x ∈ (⊤ : Y.Opens) from trivial)
  change IsAffineOpen U at hU
  let j := hU.fromSpec
  obtain ⟨m, hm⟩ := Scheme.Spec.map_surjective (j ≫ y)
  let a : k.{u} p →+* Γ(Y,U) := m.unop.hom
  letI : Algebra (k p) Γ(Y,U) := a.toAlgebra
  have hj : j ≫ y = sm (algebraMap (k p) Γ(Y,U)) := hm.symm
  obtain ⟨l, hl, hls⟩ := chart p _ h hsq hsr j hj
  have hrl : Set.range l = q ⁻¹' (U : Set Y) := by
    rw [range_pb hl, show Set.range j = (U : Set Y) from hU.range_fromSpec]
  obtain ⟨b, hb⟩ : x ∈ Set.range l := by rw [hrl]; exact hxu
  let W := (l ≫ f) ⁻¹ᵁ V
  have hW (z : PrimeSpectrum (T p Γ(Y,U))) :
      PrimeSpectrum.comap (tau p Γ(Y,U)) z ∈ W ↔ z ∈ W := by
    have hh : sm (tau p Γ(Y,U)) ≫ l ≫ f = l ≫ f := by
      rw [← Category.assoc, hls, Category.assoc, hf]
    change (l ≫ f) (sm (tau p Γ(Y,U)) z) ∈ V ↔ (l ≫ f) z ∈ V
    have hz : (l ≫ f) (sm (tau p Γ(Y,U)) z) = (l ≫ f) z :=
      congrArg (fun t : sp (T p Γ(Y,U)) ⟶ Z => t z) hh
    exact hz ▸ Iff.rfl
  have hbW : b ∈ W := by
    change f (l b) ∈ V
    rw [hb]
    exact hx
  obtain ⟨c, hc, hcv⟩ := basis_descent p Γ(Y,U) W hW b hbW
  let D : (sp Γ(Y,U)).Opens := PrimeSpectrum.basicOpen c
  let O : Y.Opens := ⟨j '' (D : Set (sp Γ(Y,U))), j.isOpenEmbedding.isOpenMap _ D.isOpen⟩
  have hxo : q x ∈ O := by
    refine ⟨sm (incl p Γ(Y,U)) b, hc, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hl.w, Scheme.Hom.comp_apply, hb]
  obtain ⟨B,hB,hxB,hBO⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (Y.isBasis_affineOpens) hxo
  refine ⟨B,hB,hxB,?_⟩
  intro t ht
  obtain ⟨z,hz,hzt⟩ := hBO ht
  have htU : q t ∈ U := by
    have hh : q t ∈ Set.range j := ⟨z,hzt⟩
    rwa [show Set.range j = (U : Set Y) from hU.range_fromSpec] at hh
  obtain ⟨b',hb'⟩ : t ∈ Set.range l := by rw [hrl]; exact htU
  have e : sm (incl p Γ(Y,U)) b' = z := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← hl.w, Scheme.Hom.comp_apply, hb', hzt]
  have hv := hcv b' (show sm (incl p Γ(Y,U)) b' ∈ D from e.symm ▸ hz)
  change f (l b') ∈ V at hv
  simpa only [hb'] using hv

lemma affine_local (h : IsPullback q r y (closureToPrimeField p))
    (hsq : s ≫ q = q) (hsr : s ≫ r = r ≫ closureFrobenius p)
    (f : X ⟶ Z) (hf : s ≫ f = f)
    (U : Y.Opens) (hU : IsAffineOpen U) (V : Z.Opens) (hV : IsAffineOpen V)
    (hUV : ∀ t : X, q t ∈ U → f t ∈ V) :
    ∃ g : U.toScheme ⟶ Z, ∀ {D : Scheme.{u}} (a : D ⟶ U.toScheme) (b : D ⟶ X),
      a ≫ U.ι = b ≫ q → a ≫ g = b ≫ f := by
  classical
  let j := hU.fromSpec
  obtain ⟨m, hm⟩ := Scheme.Spec.map_surjective (j ≫ y)
  let a : k.{u} p →+* Γ(Y,U) := m.unop.hom
  letI : Algebra (k p) Γ(Y,U) := a.toAlgebra
  have hj : j ≫ y = sm (algebraMap (k p) Γ(Y,U)) := hm.symm
  obtain ⟨l, hl, hls⟩ := chart p _ h hsq hsr j hj
  have ht : ⊤ ≤ (l ≫ f) ⁻¹ᵁ V := by
    intro b _
    apply hUV (l b)
    rw [← Scheme.Hom.comp_apply, hl.w, Scheme.Hom.comp_apply]
    have hh : j (sm (incl p Γ(Y,U)) b) ∈ Set.range j := ⟨_,rfl⟩
    rwa [show Set.range j = (U : Set Y) from hU.range_fromSpec] at hh
  obtain ⟨f', hff⟩ : ∃ f' : sp (T p Γ(Y,U)) ⟶ sp Γ(Z,V), f' ≫ hV.fromSpec = l ≫ f := by
    apply Exists.intro (IsOpenImmersion.lift hV.fromSpec (l ≫ f) _)
    · apply IsOpenImmersion.lift_fac
    · rw [hV.range_fromSpec]
      rintro _ ⟨b,rfl⟩
      exact ht (show b ∈ (⊤ : (sp (T p Γ(Y,U))).Opens) from trivial)
  have he : sm (tau p Γ(Y,U)) ≫ f' = f' := by
    apply (cancel_mono hV.fromSpec).mp
    rw [Category.assoc, hff, ← Category.assoc, hls, Category.assoc, hf]
  obtain ⟨g, hg⟩ := affine_factor p Γ(Y,U) f' he
  refine ⟨hU.isoSpec.hom ≫ g ≫ hV.fromSpec, ?_⟩
  intro D aa b hab
  have w : b ≫ q = (aa ≫ hU.isoSpec.hom) ≫ j := by
    dsimp only [j]
    rw [Category.assoc, ← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc, hab]
  let d := hl.lift b (aa ≫ hU.isoSpec.hom) w
  have d1 : d ≫ l = b := hl.lift_fst _ _ _
  have d2 : d ≫ sm (incl p Γ(Y,U)) = aa ≫ hU.isoSpec.hom := hl.lift_snd _ _ _
  rw [← Category.assoc, ← d2, Category.assoc, ← Category.assoc (sm (incl p Γ(Y,U))),
    hg, hff, ← Category.assoc, d1]

end Geometry

set_option maxHeartbeats 3000000 in
lemma descend (p : ℕ) [Fact p.Prime] {X Y Z : Scheme.{u}}
    {y : Y ⟶ primeFieldSpec p} {q : X ⟶ Y} {r : X ⟶ closureSpec p}
    (h : IsPullback q r y (closureToPrimeField p))
    {s : X ⟶ X} (hsq : s ≫ q = q) (hsr : s ≫ r = r ≫ closureFrobenius p)
    (f : X ⟶ Z) (hf : s ≫ f = f) : ∃ g : Y ⟶ Z, q ≫ g = f := by
  classical
  let J := {a : Y.Opens × Z.Opens // IsAffineOpen a.1 ∧ IsAffineOpen a.2 ∧
    ∀ x : X, q x ∈ a.1 → f x ∈ a.2}
  let U (i : J) := i.1.1
  let j (i : J) := (U i).ι
  have hc (z : Y) : ∃ i : J, z ∈ U i := by
    letI := pb_surj p h
    obtain ⟨x, rfl⟩ := q.surjective z
    obtain ⟨V,hV,hx,-⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      Z.isBasis_affineOpens (show f x ∈ (⊤ : Z.Opens) from trivial)
    obtain ⟨W,hW,hw,hh⟩ := affine_nbhd p h hsq hsr f hf x V hx
    exact ⟨⟨(W,V), hW,hV,hh⟩,hw⟩
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers J (fun i => (U i).toScheme) j
    (fun z => by obtain ⟨i,hi⟩ := hc z; exact ⟨i,⟨z,hi⟩,rfl⟩)
  have he (i : J) := affine_local p h hsq hsr f hf (U i) i.2.1 i.1.2 i.2.2.1 i.2.2.2
  choose g hg using he
  have glue (i k : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f k) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f k) ≫ g k := by
    let a := pullback.fst (j i) (j k)
    let b := pullback.snd (j i) (j k)
    let z := (a ≫ j i) ≫ y
    let c := pullback.fst z (closureToPrimeField p)
    let d := pullback.snd z (closureToPrimeField p)
    letI := pb_epi p (IsPullback.of_hasPullback z (closureToPrimeField p))
    let l := h.lift (c ≫ a ≫ j i) d (by
      have hh : c ≫ z = d ≫ closureToPrimeField p := pullback.condition
      simpa only [z, Category.assoc] using hh)
    have hl : l ≫ q = c ≫ a ≫ j i := h.lift_fst _ _ _
    have h1 := hg i (c ≫ a) l (by rw [Category.assoc, hl])
    have h2 := hg k (c ≫ b) l (by
      rw [Category.assoc, hl, ← pullback.condition (f := j i) (g := j k)])
    apply (cancel_epi c).mp
    change c ≫ a ≫ g i = c ≫ b ≫ g k
    simpa only [Category.assoc] using h1.trans h2.symm
  let G := 𝒰.glueMorphisms g glue
  refine ⟨G, ?_⟩
  let 𝒱 : X.OpenCover := Scheme.Cover.mkOfCovers J
    (fun i => pullback q (j i)) (fun i => pullback.fst q (j i))
    (fun x => by
      obtain ⟨i,hi⟩ := hc (q x)
      obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback x ⟨q x,hi⟩ rfl
        (f := q) (g := j i)
      exact ⟨i,z,hz⟩)
  apply 𝒱.hom_ext
  intro i
  have hG : j i ≫ G = g i := 𝒰.ι_glueMorphisms g glue i
  change pullback.fst q (j i) ≫ q ≫ G = pullback.fst q (j i) ≫ f
  rw [← Category.assoc, pullback.condition, Category.assoc, hG]
  exact hg i _ _ pullback.condition.symm

lemma model_pb (p : ℕ) [Fact p.Prime]
    {Y : Over (primeFieldSpec.{u} p)} {X : Over (closureSpec.{u} p)}
    (e : (Over.pullback (closureToPrimeField p)).obj Y ≅ X) :
    IsPullback (e.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p))
      X.hom Y.hom (closureToPrimeField p) := by
  let h := IsPullback.of_hasPullback Y.hom (closureToPrimeField p)
  let e' := (Over.forget (closureSpec p)).mapIso e.symm
  exact h.of_iso' e' (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rfl) (by exact Over.w e.inv) (by simp) (by simp)

end Descent425950

open Descent425950

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_425950.main := by
  intro p hp Y Z X eY eZ H
  obtain ⟨s,hsY,hsZ⟩ := H
  rcases hsY with ⟨hY,hr⟩
  rcases hsZ with ⟨hZ,_⟩
  let q := eY.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)
  let r := eZ.inv.left ≫ pullback.fst Z.hom (closureToPrimeField p)
  have hq : IsPullback q X.hom Y.hom (closureToPrimeField p) := model_pb p eY
  have hr' : IsPullback r X.hom Z.hom (closureToPrimeField p) := model_pb p eZ
  obtain ⟨f,hf⟩ := descend p hq hY hr r hZ
  obtain ⟨g,hg⟩ := descend p hr' hZ hr q hY
  letI := pb_epi p hq
  letI := pb_epi p hr'
  have fw : f ≫ Z.hom = Y.hom := by
    apply (cancel_epi q).mp
    rw [← Category.assoc,hf,hr'.w,hq.w]
  have gw : g ≫ Y.hom = Z.hom := by
    apply (cancel_epi r).mp
    rw [← Category.assoc,hg,hq.w,hr'.w]
  refine ⟨⟨Over.homMk f fw, Over.homMk g gw, ?_, ?_⟩⟩
  · apply Over.OverMorphism.ext
    change f ≫ g = 𝟙 _
    apply (cancel_epi q).mp
    rw [← Category.assoc,hf,hg,Category.comp_id]
  · apply Over.OverMorphism.ext
    change g ≫ f = 𝟙 _
    apply (cancel_epi r).mp
    rw [← Category.assoc,hg,hf,Category.comp_id]
