import OMAStatements.S_mo_122345
open OMA.S_mo_122345

namespace OMATranspose

open Polynomial

lemma separatingFunctional {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : ∃ l : V →ₗ[F] F, l v ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace F V
  have h : b.repr v ≠ 0 := by simpa using hv
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra! h'
    exact h (Finsupp.ext h')
  exact ⟨b.coord i, hi⟩

lemma primePowerPairing {F : Type*} [Field F] (p : F[X]) (hp : Irreducible p)
    (n : ℕ) :
    let I : Ideal F[X] := Ideal.span {p ^ n}
    ∃ l : (F[X] ⧸ I) →ₗ[F] F, ∀ x : F[X] ⧸ I, x ≠ 0 →
      ∃ y, l (y * x) ≠ 0 := by
  classical
  cases n with
  | zero =>
    dsimp only
    refine ⟨0, ?_⟩
    intro x hx
    exfalso
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simp
  | succ k =>
    intro I
    let q := Ideal.Quotient.mk I
    have hc : q (p ^ k) ≠ 0 := by
      intro h
      have hd : p ^ (k + 1) ∣ p ^ k :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
      have := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp hd
      omega
    obtain ⟨l, hl⟩ := separatingFunctional (F := F) hc
    refine ⟨l, ?_⟩
    intro x hx
    let J : Ideal F[X] := (Ideal.span {x}).comap q
    obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal J
    have hd' : J = Ideal.span {d} := hd
    have hpow : p ^ (k + 1) ∈ J := by
      change q (p ^ (k + 1)) ∈ Ideal.span {x}
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
      exact (Ideal.span {x}).zero_mem
    have hdiv : d ∣ p ^ (k + 1) := Ideal.mem_span_singleton.mp (hd' ▸ hpow)
    obtain ⟨j, hj, ha⟩ := (dvd_prime_pow hp.prime _).mp hdiv
    have hjk : j ≤ k := by
      by_contra! hjk
      have he : j = k + 1 := by omega
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x
      have hm : r ∈ J := by
        change q r ∈ Ideal.span {x}
        rw [hr]
        exact Ideal.subset_span (Set.mem_singleton _)
      have hrd : d ∣ r := Ideal.mem_span_singleton.mp (hd' ▸ hm)
      have hpdiv : p ^ (k + 1) ∣ r := (he ▸ ha.symm.dvd).trans hrd
      exact hx (hr ▸ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hpdiv))
    have hm : p ^ k ∈ J := by
      rw [hd']
      exact Ideal.mem_span_singleton.mpr (ha.dvd.trans (pow_dvd_pow p hjk))
    change q (p ^ k) ∈ Ideal.span {x} at hm
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm
    exact ⟨y, by simpa [mul_comm y x, ← hy] using hl⟩

universe u v

lemma polynomialModel {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : ι → F[X]) (n : ι → ℕ),
      (∀ i, Irreducible (p i)) ∧
      ∃ e : V ≃ₗ[F] ((i : ι) → F[X] ⧸ (Ideal.span {p i ^ n i} : Ideal F[X])),
        ∀ x i, e (f x) i = (Polynomial.X : F[X]) • e x i := by
  classical
  let W := Module.AEval F V f
  let a : V ≃ₗ[F] W := Module.AEval.of F V f
  let : Module.Finite F W := Module.Finite.of_surjective a.toLinearMap a.surjective
  letI : Module.Finite F[X] W := Module.Finite.of_restrictScalars_finite F F[X] W
  have ht : Module.IsTorsion F[X] W := by
    intro w
    refine ⟨⟨minpoly F f, ?_⟩, ?_⟩
    · exact mem_nonZeroDivisors_iff_ne_zero.mpr (minpoly.ne_zero_of_finite F f)
    · change (Polynomial.aeval f (minpoly F f)) (show V from w) = 0
      rw [minpoly.aeval]
      rfl
  obtain ⟨ι, hi, p, hp, n, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion ht
  let E : W ≃ₗ[F[X]] ((i : ι) → F[X] ⧸ (Ideal.span {p i ^ n i} : Ideal F[X])) :=
    e.trans (DirectSum.linearEquivFunOnFintype F[X] ι _)
  have he (x : V) : a (f x) = (Polynomial.X : F[X]) • a x := by
    change f x = (Polynomial.aeval f Polynomial.X) x
    rw [Polynomial.aeval_X]
  refine ⟨ι, hi, p, n, hp, a.trans (E.restrictScalars F), ?_⟩
  intro x i
  change E (a (f x)) i = (Polynomial.X : F[X]) • E (a x) i
  rw [he, map_smul]
  rfl

lemma balancedPairing {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) :
    ∃ B : V →ₗ[F] V →ₗ[F] F,
      (∀ x y, B (f x) y = B x (f y)) ∧
      (∀ y, (∀ x, B x y = 0) → y = 0) := by
  classical
  obtain ⟨ι, hi, p, n, hp, e, he⟩ := polynomialModel f
  let Q : ι → Type _ := fun i => F[X] ⧸ (Ideal.span {p i ^ n i} : Ideal F[X])
  have hl : ∀ i, ∃ l : Q i →ₗ[F] F, ∀ x : Q i, x ≠ 0 → ∃ y, l (y * x) ≠ 0 :=
    fun i => primePowerPairing (p i) (hp i) (n i)
  choose l hl using hl
  let B : V →ₗ[F] V →ₗ[F] F := by
    refine LinearMap.mk₂ F (fun x y => ∑ i, l i (e x i * e y i)) ?_ ?_ ?_ ?_
    all_goals
      intros
      simp [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        Finset.sum_add_distrib, Finset.mul_sum]
  have hB (x y : V) : B x y = ∑ i, l i (e x i * e y i) := rfl
  refine ⟨B, ?_, ?_⟩
  · intro x y
    simp only [hB, he]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc, mul_smul_comm]
  · intro y hy
    by_contra hne
    obtain ⟨i, hiy⟩ : ∃ i, e y i ≠ 0 := by
      by_contra! h
      apply hne
      apply e.injective
      ext i
      simpa using h i
    obtain ⟨z, hz⟩ := hl i (e y i) hiy
    obtain ⟨x, hx⟩ := e.surjective (Function.update (0 : (i : ι) → Q i) i z)
    apply hz
    have h := hy x
    rw [hB, hx, Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp

lemma sumSingles {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (v : ι → F) :
    (∑ i, v i • Pi.single i (1 : F)) = v := by
  ext i
  simp [Pi.single_apply, Finset.sum_ite_eq]

end OMATranspose

theorem OMA.solution : type_of% @OMA.S_mo_122345.main := by
  intro F _ n A
  classical
  let V := Fin n → F
  let f : V →ₗ[F] V := Matrix.toLin' A.transpose
  let g : V →ₗ[F] V := Matrix.toLin' A
  obtain ⟨B, hb, hnd⟩ := OMATranspose.balancedPairing f
  let L : V →ₗ[F] V := LinearMap.pi fun i => B (Pi.single i 1)
  have hL (x : V) (i : Fin n) : L x i = B (Pi.single i 1) x := rfl
  have hLi : Function.Injective L := by
    intro y z hyz
    apply sub_eq_zero.mp
    have hy : L (y - z) = 0 := by rw [map_sub, hyz, sub_self]
    have hz (i : Fin n) : L (y - z) i = 0 := congrFun hy i
    apply hnd (y - z)
    intro x
    conv_lhs => rw [← OMATranspose.sumSingles x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← hL,
      hz, smul_zero, Finset.sum_const_zero]
  have hcomm : g ∘ₗ L = L ∘ₗ f := by
    apply LinearMap.ext
    intro x
    funext i
    change (A.mulVec (L x)) i = B (Pi.single i 1) (f x)
    rw [← hb, ← OMATranspose.sumSingles (f (Pi.single i 1))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← hL]
    change (∑ j, A i j * L x j) = ∑ j, f (Pi.single i 1) j * L x j
    apply Finset.sum_congr rfl
    intro j _
    change A i j * L x j = (A.transpose.mulVec (Pi.single i 1)) j * L x j
    simp [Matrix.mulVec_single]
  have hLs : Function.Surjective L := by
    exact LinearMap.surjective_of_injective hLi
  let S : V ≃ₗ[F] V := LinearEquiv.ofBijective L ⟨hLi, hLs⟩
  let P := LinearMap.toMatrix' L
  let Q := LinearMap.toMatrix' S.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    change LinearMap.toMatrix' L * LinearMap.toMatrix' S.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have h : L ∘ₗ S.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact S.apply_symm_apply x
    rw [h, LinearMap.toMatrix'_id]
  have hQP : Q * P = 1 := by
    change LinearMap.toMatrix' S.symm.toLinearMap * LinearMap.toMatrix' L = 1
    rw [← LinearMap.toMatrix'_comp]
    have h : S.symm.toLinearMap ∘ₗ L = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact S.symm_apply_apply x
    rw [h, LinearMap.toMatrix'_id]
  have hP : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hAP : A * P = P * A.transpose := by
    have h := congrArg (fun T => LinearMap.toMatrix' T) hcomm
    change LinearMap.toMatrix' (g ∘ₗ L) = LinearMap.toMatrix' (L ∘ₗ f) at h
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h
    have hg : LinearMap.toMatrix' g = A := Matrix.toLin'.symm_apply_apply A
    have hf : LinearMap.toMatrix' f = A.transpose := Matrix.toLin'.symm_apply_apply A.transpose
    rw [hg, hf] at h
    exact h
  refine ⟨P, hP, ?_⟩
  calc
    A = A * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP), mul_one]
    _ = P * A.transpose * P⁻¹ := by rw [← mul_assoc, hAP]
