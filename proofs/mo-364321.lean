import OMAStatements.S_mo_364321
open OMA.S_mo_364321
open Polynomial TensorProduct

namespace PeriodExample

noncomputable def between {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : R →ₗ[R] M) (g : R →ₗ[R] N)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    M ≃ₗ[R] N :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg))

lemma cover {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (f : R →ₗ[R] M) (hf : Function.Surjective f)
    (hn : ∀ a ∈ f.ker, IsNilpotent a) : IsProjectiveCover f := by
  refine ⟨inferInstance, hf, ?_⟩
  intro N h
  have h1 : (1 : R) ∈ N ⊔ f.ker := by rw [h]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have hu : IsUnit a := by
    have hh := (hn b hb).isUnit_one_sub
    convert hh using 1
    exact eq_sub_of_add_eq hab
  rcases hu with ⟨u, rfl⟩
  have h1' : (1 : R) ∈ N := by
    simpa [smul_eq_mul] using N.smul_mem (↑u⁻¹ : R) ha
  exact top_unique fun r _ => by simpa [smul_eq_mul] using N.smul_mem r h1'

lemma liftP {R P M N : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Projective R P] (f : P →ₗ[R] M) (g : N →ₗ[R] M)
    (hg : Function.Surjective g) :
    ∃ h : P →ₗ[R] N, g.comp h = f := by
  exact Module.projective_lifting_property g f hg

lemma coverKer {R P Q M : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
    {f : P →ₗ[R] M} {g : Q →ₗ[R] M} (hf : IsProjectiveCover f)
    (hg : IsProjectiveCover g) : Nonempty (f.ker ≃ₗ[R] g.ker) := by
  letI := hf.1
  letI := hg.1
  obtain ⟨u, hu⟩ := liftP f g hg.2.1
  have hsur : Function.Surjective u := by
    apply LinearMap.range_eq_top.mp
    apply hg.2.2
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := hf.2.1 (g x)
    refine Submodule.mem_sup.mpr ⟨u y, ⟨y, rfl⟩, x - u y, ?_, by abel⟩
    change g (x - u y) = 0
    rw [map_sub, show g (u y) = f y from LinearMap.congr_fun hu y, hy, sub_self]
  obtain ⟨v, hv⟩ := liftP (LinearMap.id : Q →ₗ[R] Q) u hsur
  have hvf : f.comp v = g := by rw [← hu, LinearMap.comp_assoc, hv, LinearMap.comp_id]
  have hvsur : Function.Surjective v := by
    apply LinearMap.range_eq_top.mp
    apply hf.2.2
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := hg.2.1 (f x)
    refine Submodule.mem_sup.mpr ⟨v y, ⟨y, rfl⟩, x - v y, ?_, by abel⟩
    change f (x - v y) = 0
    rw [map_sub, show f (v y) = g y from LinearMap.congr_fun hvf y, hy, sub_self]
  have hvinv : Function.LeftInverse u v := fun x => LinearMap.congr_fun hv x
  have huinj : Function.Injective u := (hvinv.rightInverse_of_surjective hvsur).injective
  let w' := (u.comp f.ker.subtype).codRestrict g.ker (fun x => by
    change g (u x) = 0
    rw [show g (u x) = f x from LinearMap.congr_fun hu x]
    exact x.property)
  refine ⟨LinearEquiv.ofBijective w' ⟨?_, ?_⟩⟩
  · intro x y he
    exact Subtype.ext (huinj (congrArg Subtype.val he))
  · intro x
    obtain ⟨y, hy⟩ := hsur x
    have hfy : f y = 0 := by
      rw [← LinearMap.congr_fun hu y]
      change g (u y) = 0
      rw [hy]
      exact x.property
    exact ⟨⟨y, hfy⟩, Subtype.ext hy⟩

lemma coverPost {R P M N : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : P →ₗ[R] M) (hf : IsProjectiveCover f) (e : M ≃ₗ[R] N) :
    IsProjectiveCover (e.toLinearMap.comp f) := by
  have he : (e.toLinearMap.comp f).ker = f.ker := by
    ext x
    simp
  exact ⟨hf.1, e.surjective.comp hf.2.1, fun p h => hf.2.2 p (he ▸ h)⟩

lemma firstKer {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : R →ₗ[R] M) (hf : IsProjectiveCover f)
    (h : IsSyzygy R M 1 N) : Nonempty (f.ker ≃ₗ[R] N) := by
  obtain ⟨L, _, _, P, _, _, g, ⟨e⟩, hg, ⟨eg⟩⟩ := h
  have he : (e.toLinearMap.comp f).ker = f.ker := by ext x; simp
  obtain ⟨w⟩ := coverKer (coverPost f hf e) hg
  rw [← he]
  exact ⟨w.trans eg⟩

noncomputable def mulMap {R : Type} [CommRing R] (a : R) : R →ₗ[R] R :=
  LinearMap.toSpanSingleton R R a

lemma mulMap_apply {R : Type} [CommRing R] (a x : R) : mulMap a x = x * a := rfl

lemma kernelPoly {D : Type} [CommRing D] {p q : D[X]} (hp : p.Monic)
    (x : AdjoinRoot (p * q)) :
    x * AdjoinRoot.mk (p * q) p = 0 ↔
      ∃ y : AdjoinRoot (p * q), y * AdjoinRoot.mk (p * q) q = x := by
  obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective x
  constructor
  · rw [← map_mul, AdjoinRoot.mk_eq_zero]
    rintro ⟨w, hw⟩
    refine ⟨AdjoinRoot.mk _ w, ?_⟩
    rw [← map_mul]
    congr 1
    apply hp.isRegular.right
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hw.symm
  · rintro ⟨y, hy⟩
    rw [← hy, mul_assoc, ← map_mul, mul_comm q p, AdjoinRoot.mk_self, mul_zero]


lemma twoSteps {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (f : R →ₗ[R] M) (g : R →ₗ[R] f.ker)
    (hf : IsProjectiveCover f) (hg : IsProjectiveCover g)
    (e : g.ker ≃ₗ[R] M) : IsSyzygy R M 2 M :=
  ⟨f.ker, _, _, R, _, _, g,
    ⟨M, _, _, R, _, _, f, ⟨LinearEquiv.refl R M⟩, hf, ⟨LinearEquiv.refl R f.ker⟩⟩,
    hg, ⟨e⟩⟩


abbrev K := RatFunc (ZMod 2)
noncomputable def t : K := algebraMap ((ZMod 2)[X]) K X
noncomputable def g : K[X] := X ^ 2 - C t
noncomputable def F : K[X] := g * g
abbrev A := AdjoinRoot F

lemma gMonic : g.Monic := by
  unfold g
  exact monic_X_pow_sub_C _ (by decide)

lemma degG : g.natDegree = 2 := by simp [g]

lemma gIrred : Irreducible g := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degG]
    decide
  intro x hx
  have he : x ^ 2 = t := by
    exact sub_eq_zero.mp (by simpa [g, IsRoot] using hx)
  let i := algebraMap ((ZMod 2)[X]) K
  have hd : i x.denom ≠ 0 := fun h =>
    RatFunc.denom_ne_zero x ((RatFunc.algebraMap_injective _) (h.trans (map_zero i).symm))
  have hx' : i x.num / i x.denom = x := RatFunc.num_div_denom x
  have h : x.num ^ 2 = X * x.denom ^ 2 := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    change i _ = i _
    rw [map_mul, map_pow, map_pow, ← div_eq_iff (pow_ne_zero 2 hd), ← div_pow, hx']
    exact he
  have hd' : x.denom ^ 2 ≠ 0 := pow_ne_zero _ (RatFunc.denom_ne_zero x)
  have hh := congrArg natDegree h
  rw [natDegree_pow, natDegree_mul X_ne_zero hd', natDegree_X, natDegree_pow] at hh
  omega

lemma fMonic : F.Monic := gMonic.mul gMonic

lemma degF : F.natDegree = 4 := by
  rw [F, natDegree_mul gMonic.ne_zero gMonic.ne_zero, degG]

noncomputable def aRoot : A := AdjoinRoot.root F

noncomputable def eps : A := AdjoinRoot.mk F g

lemma epsSq : eps * eps = 0 := by
  rw [eps, ← map_mul]
  exact AdjoinRoot.mk_self

lemma two_zero (R : Type) [CommRing R] [Algebra K R] : (2 : R) = 0 := by
  have h := congrArg (algebraMap K R) (CharP.cast_eq_zero K 2)
  change algebraMap K R ((2 : ℕ) : K) = algebraMap K R 0 at h
  rw [map_natCast, map_zero] at h
  exact h

lemma sq_add {R : Type} [CommRing R] [Algebra K R] (x y : R) :
    (x + y)^2 = x^2 + y^2 := by
  have ht := two_zero R
  rw [add_sq, ht, zero_mul, zero_mul, add_zero]

lemma fourth_add {R : Type} [CommRing R] [Algebra K R] (x y : R) :
    (x + y)^4 = x^4 + y^4 := by
  simpa only [← pow_mul] using
    (show ((x + y)^2)^2 = (x^2)^2 + (y^2)^2 by rw [sq_add, sq_add])

lemma fourth_sub {R : Type} [CommRing R] [Algebra K R] (x y : R) :
    (x - y)^4 = x^4 - y^4 := by
  have hz : ∀ a : R, -a = a := by
    intro a
    apply neg_eq_iff_add_eq_zero.mpr
    have ht := two_zero R
    rw [← two_mul, ht, zero_mul]
  simp only [sub_eq_add_neg, hz, fourth_add]

lemma aRel : aRoot ^ 4 = algebraMap K A (t ^ 2) := by
  have h := AdjoinRoot.mk_self (f := F)
  change AdjoinRoot.mk F (g * g) = 0 at h
  rw [g, map_mul, map_sub, map_pow] at h
  change (aRoot ^ 2 - algebraMap K A t) * (aRoot ^ 2 - algebraMap K A t) = 0 at h
  have ht := two_zero A
  rw [← pow_two, sub_sq, ht, zero_mul, zero_mul, sub_zero, ← pow_mul, ← map_pow] at h
  have hz : aRoot ^ (2 * 2) + algebraMap K A (t ^ 2) = 0 := h
  apply eq_of_sub_eq_zero
  have hn : -(algebraMap K A (t ^ 2)) = algebraMap K A (t ^ 2) := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_mul, ht, zero_mul]
  rw [sub_eq_add_neg, hn]
  exact hz

lemma symmA : IsSymmetricAlgebra K A := by
  let phi := (lcoeff K 3).comp (AdjoinRoot.modByMonicHom fMonic)
  refine ⟨phi, fun a b => congrArg phi (mul_comm a b), ?_⟩
  intro a ha
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  let r := p %ₘ F
  have hp : AdjoinRoot.mk F r = AdjoinRoot.mk F p := by
    have hh := congrArg (AdjoinRoot.mk F) (modByMonic_add_div p F)
    simpa [r, AdjoinRoot.mk_self] using hh
  rw [← hp] at ha ⊢
  by_contra hn
  have hr : r ≠ 0 := fun h => hn (by simp [h])
  have hd : r.natDegree < 4 := by
    rw [← degF]
    exact natDegree_modByMonic_lt p fMonic (fun h => by
      have hh := congrArg natDegree h
      rw [degF, natDegree_one] at hh
      omega)
  let d := 3 - r.natDegree
  have hd3 : (r * X ^ d).natDegree = 3 := by
    rw [natDegree_mul_X_pow d hr]
    dsimp [d]
    omega
  have hh := ha (AdjoinRoot.mk F (X ^ d))
  rw [← map_mul] at hh
  change ((AdjoinRoot.modByMonicHom fMonic) (AdjoinRoot.mk F (r * X ^ d))).coeff 3 = 0 at hh
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff fMonic).2, ← hd3, coeff_natDegree] at hh
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hr (pow_ne_zero _ X_ne_zero))) hh
  · apply degree_lt_degree
    rw [hd3, degF]
    decide


lemma A_nontriv : Nontrivial A := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have hh : AdjoinRoot.mk F 1 = 0 := (map_one _).trans h
  have hu := isUnit_iff_dvd_one.mpr (AdjoinRoot.mk_eq_zero.mp hh)
  exact gIrred.not_isUnit (isUnit_of_mul_isUnit_left hu)

set_option maxHeartbeats 1500000 in
lemma simple_period (S : Type) [AddCommGroup S] [Module A S] (hs : IsSimpleModule A S) :
    HasPeriod A S 1 := by
  letI := hs
  letI : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨s, hs0⟩ := exists_ne (0 : S)
  let f := LinearMap.toSpanSingleton A S s
  have hf : Function.Surjective f := by
    intro x
    have hx : x ∈ A ∙ s := by rw [IsSimpleModule.span_singleton_eq_top A hs0]; trivial
    exact Submodule.mem_span_singleton.mp hx
  have hz : eps • s = 0 := by
    by_contra hn
    have hx : s ∈ A ∙ (eps • s) := by
      rw [IsSimpleModule.span_singleton_eq_top A hn]
      trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    apply hn
    calc
      eps • s = eps • (a • (eps • s)) := by rw [ha]
      _ = a • ((eps * eps) • s) := by rw [smul_smul, mul_comm eps a, ← mul_smul, ← mul_smul, mul_assoc]
      _ = 0 := by rw [epsSq, zero_smul, smul_zero]
  have hk (x : A) : f x = 0 ↔ ∃ y : A, y * eps = x := by
    constructor
    · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
      intro hx
      by_cases hp : g ∣ p
      · obtain ⟨q, rfl⟩ := hp
        exact ⟨AdjoinRoot.mk F q, by rw [eps, ← map_mul, mul_comm]⟩
      · have hc : IsCoprime g p := by
          exact (gIrred.coprime_iff_not_dvd).2 hp
        obtain ⟨a, b, hab⟩ := hc
        have h1 := congrArg (AdjoinRoot.mk F) hab
        simp only [map_add, map_mul, map_one] at h1
        exfalso
        apply hs0
        change AdjoinRoot.mk F p • s = 0 at hx
        calc
          s = (1 : A) • s := (one_smul A s).symm
          _ = 0 := by rw [← h1, add_smul, mul_smul, mul_smul, ← eps, hz, hx, smul_zero, smul_zero, add_zero]
    · rintro ⟨y, rfl⟩
      change (y * eps) • s = 0
      rw [mul_smul, hz, smul_zero]
  have hcov : IsProjectiveCover f := cover f hf (fun a ha => by
    obtain ⟨b, rfl⟩ := (hk a).mp ha
    exact ⟨2, by rw [mul_pow, pow_two eps, epsSq, mul_zero]⟩)
  let m := (mulMap eps).codRestrict f.ker (fun a => (hk (a * eps)).2 ⟨a, rfl⟩)
  have he : m.ker = f.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hk]
    have h' : x * eps = 0 ↔ ∃ y : A, y * eps = x := kernelPoly gMonic x
    exact (show m x = 0 ↔ x * eps = 0 from
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩).trans h'
  have hm : Function.Surjective m := by
    intro x
    obtain ⟨a, ha⟩ := (hk x).1 x.property
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨by decide, ⟨S, _, _, A, _, _, f, ⟨LinearEquiv.refl A S⟩, hcov,
    ⟨(between f m hf hm he.symm).symm⟩⟩, ?_⟩
  omega


abbrev E := A ⊗[K] Aᵐᵒᵖ
noncomputable def L : A →ₐ[K] E := Algebra.TensorProduct.includeLeft
noncomputable def opA : A →ₐ[K] Aᵐᵒᵖ where
  toFun := MulOpposite.op
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := congrArg MulOpposite.op (mul_comm a b)
  commutes' _ := rfl

noncomputable def unopA : Aᵐᵒᵖ →ₐ[K] A where
  toFun := MulOpposite.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm b.unop a.unop
  commutes' _ := rfl

noncomputable def J : A →ₐ[K] E := Algebra.TensorProduct.includeRight.comp opA

noncomputable abbrev FX : A[X] := X * X^3
abbrev B := AdjoinRoot FX
noncomputable def z : B := AdjoinRoot.root FX
noncomputable def c : A →ₐ[K] B := AdjoinRoot.ofAlgHom K FX

lemma z4 : z ^ 4 = 0 := by
  have h := AdjoinRoot.mk_self (f := FX)
  change AdjoinRoot.mk FX (X * X ^ 3) = 0 at h
  rw [map_mul, map_pow, ← pow_succ'] at h
  exact h

lemma rel_map {T : Type} [CommRing T] [Algebra K T] (f : A →ₐ[K] T) :
    (f aRoot)^4 = algebraMap K T (t^2) := by
  simpa only [map_pow, AlgHom.commutes] using congrArg f aRel

lemma d4 : (J aRoot - L aRoot)^4 = 0 := by
  rw [fourth_sub, rel_map J, rel_map L, sub_self]

noncomputable def fromB : B →ₐ[K] E :=
  AdjoinRoot.liftAlgHom FX L (J aRoot - L aRoot) (by
    simp only [FX, eval₂_mul, eval₂_X, eval₂_X_pow, ← pow_succ']
    exact d4)

lemma fromB_z : fromB z = J aRoot - L aRoot := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

lemma fromB_c (a : A) : fromB (c a) = L a := by
  change fromB (AdjoinRoot.mk FX (C a)) = _
  unfold fromB
  rw [AdjoinRoot.liftAlgHom_mk, eval₂_C]
  rfl

noncomputable def jB : A →ₐ[K] B :=
  AdjoinRoot.liftAlgHom F (Algebra.ofId K B) (z + c aRoot) (by
    have hr : (z + c aRoot)^4 = algebraMap K B (t^2) := by
      rw [fourth_add, z4, zero_add, rel_map]
    have ht := two_zero B
    simp only [F, g, eval₂_mul, eval₂_sub, eval₂_X_pow, eval₂_C]
    rw [← pow_two, sub_sq, ht, zero_mul, zero_mul, sub_zero, ← pow_mul, ← map_pow]
    change (z + c aRoot)^4 + algebraMap K B (t^2) = 0
    rw [hr, ← two_mul, ht, zero_mul])

lemma jB_root : jB aRoot = z + c aRoot := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

noncomputable def toB : E →ₐ[K] B :=
  Algebra.TensorProduct.lift c (jB.comp unopA) (fun _ _ => Commute.all _ _)

lemma toB_L (a : A) : toB (L a) = c a := by
  change toB (a ⊗ₜ[K] (1 : Aᵐᵒᵖ)) = _
  simp [toB, Algebra.TensorProduct.lift_tmul]

lemma toB_J (a : A) : toB (J a) = jB a := by
  change toB ((1 : A) ⊗ₜ[K] MulOpposite.op a) = _
  rw [toB, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

lemma env_ext {T : Type} [CommRing T] [Algebra K T] {u v : E →ₐ[K] T}
    (hL : u (L aRoot) = v (L aRoot)) (hJ : u (J aRoot) = v (J aRoot)) :
    u = v := by
  apply Algebra.TensorProduct.ext
  · exact AdjoinRoot.algHom_ext hL
  · have he : u.comp J = v.comp J := AdjoinRoot.algHom_ext hJ
    apply AlgHom.ext
    intro x
    exact AlgHom.congr_fun he x.unop

lemma b_ext {T : Type} [CommRing T] [Algebra K T] {u v : B →ₐ[K] T}
    (hc : ∀ a, u (c a) = v (c a)) (hz : u z = v z) : u = v := by
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    exact congrArg₂ (· * ·) (hc a) (congrArg (· ^ n) hz)

noncomputable def envEquiv : E ≃+* B :=
  { toB.toRingHom with
    invFun := fromB
    left_inv := by
      have h : fromB.comp toB = AlgHom.id K E := by
        apply env_ext
        · change fromB (toB (L aRoot)) = L aRoot
          rw [toB_L, fromB_c]
        · change fromB (toB (J aRoot)) = J aRoot
          rw [toB_J, jB_root, map_add, fromB_z, fromB_c, sub_add_cancel]
      exact AlgHom.congr_fun h
    right_inv := by
      have h : toB.comp fromB = AlgHom.id K B := by
        apply b_ext
        · intro a
          change toB (fromB (c a)) = c a
          rw [fromB_c, toB_L]
        · change toB (fromB z) = z
          rw [fromB_z, map_sub, toB_J, toB_L, jB_root, add_sub_cancel_right]
      exact AlgHom.congr_fun h }

noncomputable def ev : B →ₐ[K] A :=
  AdjoinRoot.liftAlgHom FX (AlgHom.id K A) 0 (by
    simp [FX, eval₂_mul])

lemma ev_z : ev z = 0 := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

lemma ev_c (a : A) : ev (c a) = a := by
  change ev (AdjoinRoot.mk FX (C a)) = _
  unfold ev
  rw [AdjoinRoot.liftAlgHom_mk, eval₂_C]
  rfl

lemma ev_toB_J (a : A) : ev (toB (J a)) = a := by
  rw [toB_J]
  have h : ev.comp jB = AlgHom.id K A := by
    apply AdjoinRoot.algHom_ext
    change ev (jB aRoot) = aRoot
    rw [jB_root, map_add, ev_z, ev_c, zero_add]
  exact AlgHom.congr_fun h a

lemma env_smul (x : E) (a : A) : envAction K A x a = ev (toB x) * a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]
  | tmul b d =>
    have h : b ⊗ₜ[K] d = L b * J d.unop := by
      change b ⊗ₜ[K] d = (b ⊗ₜ[K] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[K] d)
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hh : envAction K A (b ⊗ₜ[K] d) = Algebra.lmul K A b * rmulOp K A d := by
      exact Algebra.TensorProduct.lift_tmul (Algebra.lmul K A) (rmulOp K A)
        (fun x y => by
          show Algebra.lmul K A x * rmulOp K A y = rmulOp K A y * Algebra.lmul K A x
          ext v
          simp [rmulOp, mul_assoc]) b d
    rw [hh, Module.End.mul_apply, h, map_mul, map_mul, toB_L, ev_c, ev_toB_J]
    simp [rmulOp, mul_comm, mul_left_comm, mul_assoc]


noncomputable def d : E := J aRoot - L aRoot

lemma toB_d : envEquiv d = z := by
  change toB (J aRoot - L aRoot) = z
  rw [map_sub, toB_J, toB_L, jB_root, add_sub_cancel_right]

lemma ev_ker (x : B) : ev x = 0 ↔ ∃ y : B, y * z = x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  constructor
  · intro h
    have hc : p.coeff 0 = 0 := by
      unfold ev at h
      rw [AdjoinRoot.liftAlgHom_mk] at h
      simpa using h
    obtain ⟨q, rfl⟩ := (X_dvd_iff).2 hc
    exact ⟨AdjoinRoot.mk FX q, by rw [show z = AdjoinRoot.mk FX X from rfl, ← map_mul, mul_comm]⟩
  · rintro ⟨y, hy⟩
    rw [← hy, map_mul, ev_z, mul_zero]

lemma d_nil : d ^ 4 = 0 := d4

lemma d_ann (x : E) : x * d = 0 ↔ ∃ y : E, y * d^3 = x := by
  have hh := kernelPoly (monic_X (R := A)) (envEquiv x)
  change envEquiv x * z = 0 ↔ ∃ y : B, y * z^3 = envEquiv x at hh
  constructor
  · intro h
    have h' := congrArg envEquiv h
    rw [map_mul, toB_d, map_zero] at h'
    obtain ⟨y, hy⟩ := hh.mp h'
    obtain ⟨v, rfl⟩ := envEquiv.surjective y
    exact ⟨v, envEquiv.injective (by rwa [map_mul, map_pow, toB_d])⟩
  · rintro ⟨y, rfl⟩
    rw [mul_assoc, ← pow_succ, d_nil, mul_zero]

lemma d3_ann (x : E) : x * d^3 = 0 ↔ ∃ y : E, y * d = x := by
  constructor
  · intro h
    have h' := congrArg envEquiv h
    rw [map_mul, map_pow, toB_d, map_zero] at h'
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (envEquiv x)
    rw [← hp] at h'
    change AdjoinRoot.mk FX p * (AdjoinRoot.mk FX X)^3 = 0 at h'
    rw [← map_pow, ← map_mul, AdjoinRoot.mk_eq_zero] at h'
    obtain ⟨q, hq⟩ := h'
    have hq' : p = q * X := by
      apply ((monic_X (R := A)).pow 3).isRegular.right
      simpa only [FX, mul_assoc, mul_comm, mul_left_comm] using hq
    refine ⟨envEquiv.symm (AdjoinRoot.mk FX q), envEquiv.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, toB_d, ← hp, hq', map_mul]
    rfl
  · rintro ⟨y, rfl⟩
    rw [mul_assoc, ← pow_succ', d_nil, mul_zero]

lemma dSq_ne : d * d ≠ 0 := by
  letI := A_nontriv
  intro h
  have hh := congrArg envEquiv h
  rw [map_mul, toB_d, map_zero] at hh
  change AdjoinRoot.mk FX X * AdjoinRoot.mk FX X = 0 at hh
  rw [← map_mul, AdjoinRoot.mk_eq_zero] at hh
  obtain ⟨q, hq⟩ := hh
  have hne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact ((monic_X (R := A)).mul monic_X).ne_zero hq
  have hfx : FX = (X : A[X]) ^ 4 := (pow_succ' X 3).symm
  have hd := congrArg natDegree hq
  rw [hfx, mul_comm (X ^ 4) q, natDegree_mul_X_pow 4 hne, ← pow_two, natDegree_X_pow] at hd
  omega

set_option maxHeartbeats 6000000 in
lemma env_period : HasAlgebraPeriod K A 2 ∧ ¬ HasAlgebraPeriod K A 1 := by
  letI : Module E A := Module.compHom A (envAction K A).toRingHom
  change HasPeriod E A 2 ∧ ¬ HasPeriod E A 1
  let f := LinearMap.toSpanSingleton E A (1 : A)
  have hf (x : E) : f x = ev (envEquiv x) := by
    change envAction K A x 1 = _
    rw [env_smul, mul_one]
    rfl
  have hfs : Function.Surjective f := fun a => ⟨L a, by
    rw [hf]
    change ev (toB (L a)) = a
    rw [toB_L, ev_c]⟩
  have hk (x : E) : f x = 0 ↔ ∃ y : E, y * d = x := by
    rw [hf, ev_ker]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨v, rfl⟩ := envEquiv.surjective y
      exact ⟨v, envEquiv.injective (by rwa [map_mul, toB_d])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨envEquiv y, by rw [map_mul, toB_d]⟩
  have hfc : IsProjectiveCover f := cover f hfs (fun a ha => by
    obtain ⟨b, rfl⟩ := (hk a).mp ha
    exact ⟨4, by rw [mul_pow, d_nil, mul_zero]⟩)
  let m := (mulMap d).codRestrict f.ker (fun a => (hk (a * d)).2 ⟨a, rfl⟩)
  have hms : Function.Surjective m := fun a => by
    obtain ⟨b, hb⟩ := (hk a).1 a.property
    exact ⟨b, Subtype.ext hb⟩
  have hm (x : E) : m x = 0 ↔ x * d = 0 := by
    constructor
    · exact fun h => congrArg Subtype.val h
    · exact fun h => Subtype.ext h
  have hmc : IsProjectiveCover (R := E) (P := E) (M := f.ker) m := by
    apply cover (R := E) (M := f.ker) m hms
    intro a ha
    obtain ⟨b, rfl⟩ := (d_ann a).mp ((hm a).mp (LinearMap.mem_ker.mp ha))
    exact ⟨4, by rw [mul_pow, ← pow_mul, Nat.mul_comm 3 4, pow_mul, d_nil]; simp⟩
  let w := (mulMap (d^3)).codRestrict m.ker
    (fun a => (hm _).2 ((d_ann _).2 ⟨a, rfl⟩))
  have hws : Function.Surjective w := fun a => by
    obtain ⟨b, hb⟩ := (d_ann a).1 ((hm a).1 a.property)
    exact ⟨b, Subtype.ext hb⟩
  have hw : w.ker = f.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hk, ← d3_ann]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hno : ¬ IsSyzygy E A 1 A := by
    intro hs
    obtain ⟨e⟩ := firstKer f hfc hs
    let x : f.ker := ⟨d, (hk d).2 ⟨1, one_mul _⟩⟩
    have hz : d • e x = 0 := by
      change envAction K A d (e x) = 0
      rw [env_smul]
      change ev (envEquiv d) * e x = 0
      rw [toB_d, ev_z, zero_mul]
    have hn : d • x = 0 := e.injective (by rwa [map_smul, map_zero])
    exact dSq_ne (congrArg Subtype.val hn)
  refine ⟨⟨by decide, ?_, ?_⟩, fun h => hno h.2.1⟩
  · have heq : m.ker ≃ₗ[E] A := between (R := E) (M := m.ker) (N := A) w f hws hfs hw
    exact twoSteps (R := E) (M := A) f m hfc hmc heq
  · intro k hk₀ hk₂
    have h : k = 1 := by omega
    subst k
    exact hno

end PeriodExample

open PeriodExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364321.main) := by
  intro h
  letI : Nontrivial A := A_nontriv
  letI : Module.Finite K A := (AdjoinRoot.powerBasis fMonic.ne_zero).finite
  exact env_period.2 (h K A 1 symmA simple_period ⟨2, env_period.1⟩)
