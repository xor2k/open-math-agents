import OMAStatements.S_mo_121246
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

namespace OMA.S_mo_121246.Sol

open MvPolynomial DirectSum

private lemma part1 (K : Type) [CommRing K] (σ : Type) [Fintype σ]
    (d : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous d) :
    eulerDeriv K σ f = (d : K) • f := by
  change Derivation.coeFnAddMonoidHom (∑ i : σ, (X i : MvPolynomial σ K) • pderiv i) f =
    (d : K) • f
  rw [map_sum]
  simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply,
    smul_eq_mul]
  rw [hf.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul K]

private lemma part2_mem (K : Type) [CommRing K] (σ : Type) [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (hI : IsHomogeneousIdeal I)
    (f : MvPolynomial σ K) (hf : f ∈ I) :
    eulerDeriv K σ f ∈ I := by
  rw [← sum_homogeneousComponent f, map_sum]
  refine I.sum_mem fun d _ => ?_
  rw [part1 K σ d _ (homogeneousComponent_isHomogeneous d f), smul_eq_C_mul]
  exact I.mul_mem_left _ (hI f hf d)

private lemma part2 (K : Type) [CommRing K] (σ : Type) [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (hI : IsHomogeneousIdeal I) :
    (∀ f ∈ I, eulerDeriv K σ f ∈ I) ∧
    ∃ D : Derivation K (MvPolynomial σ K ⧸ I) (MvPolynomial σ K ⧸ I),
      ∀ f : MvPolynomial σ K,
        D (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (eulerDeriv K σ f) := by
  refine ⟨part2_mem K σ I hI, ?_⟩
  let Dlin : (MvPolynomial σ K ⧸ I) →ₗ[K] (MvPolynomial σ K ⧸ I) :=
    { toFun := Quotient.lift (fun f => Ideal.Quotient.mk I (eulerDeriv K σ f)) fun a b hab => by
        have h : a - b ∈ I := (Submodule.quotientRel_def I).mp hab
        have h' : eulerDeriv K σ a - eulerDeriv K σ b ∈ I := by
          rw [← map_sub]
          exact part2_mem K σ I hI (a - b) h
        exact Ideal.Quotient.eq.mpr h'
      map_add' := fun x y => by
        refine Quotient.inductionOn₂ x y fun a b => ?_
        change Ideal.Quotient.mk I (eulerDeriv K σ (a + b)) =
          Ideal.Quotient.mk I (eulerDeriv K σ a) + Ideal.Quotient.mk I (eulerDeriv K σ b)
        rw [map_add, map_add]
      map_smul' := fun c x => by
        refine Quotient.inductionOn x fun a => ?_
        change Ideal.Quotient.mk I (eulerDeriv K σ (c • a)) =
          c • Ideal.Quotient.mk I (eulerDeriv K σ a)
        rw [Derivation.map_smul]
        exact map_smul (Ideal.Quotient.mkₐ K I) c (eulerDeriv K σ a) }
  refine ⟨Derivation.mk' Dlin fun x y => ?_, fun f => rfl⟩
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change Ideal.Quotient.mk I (eulerDeriv K σ (a * b)) =
    Ideal.Quotient.mk I a • Ideal.Quotient.mk I (eulerDeriv K σ b) +
    Ideal.Quotient.mk I b • Ideal.Quotient.mk I (eulerDeriv K σ a)
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul]

private lemma homogeneousComponent_of_isHomogeneous {K : Type} [CommRing K] {σ : Type}
    {d k : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous k) :
    homogeneousComponent d f = if d = k then f else 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  have hcoeff (hm : m.degree ≠ k) : coeff m f = 0 := by
    by_contra hn
    exact hm (by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hf hn)
  by_cases hdk : d = k
  · subst k
    by_cases hm : m.degree = d
    · simp [hm]
    · simp [hm, hcoeff hm]
  · by_cases hm : m.degree = d
    · simp [hm, hdk, hcoeff (hm.trans_ne hdk)]
    · simp [hm, hdk]

private lemma part3 (K : Type) [CommRing K] :
    (pluckerQuadric24 K).IsHomogeneous 2 ∧
    eulerDeriv K (Fin 6) (pluckerQuadric24 K) = (2 : K) • pluckerQuadric24 K ∧
    IsHomogeneousIdeal (Ideal.span {pluckerQuadric24 K}) := by
  have hQ : (pluckerQuadric24 K).IsHomogeneous 2 := by
    unfold pluckerQuadric24
    exact (((isHomogeneous_X K 0).mul (isHomogeneous_X K 5)).sub
      ((isHomogeneous_X K 1).mul (isHomogeneous_X K 4))).add
      ((isHomogeneous_X K 2).mul (isHomogeneous_X K 3))
  refine ⟨hQ, part1 K (Fin 6) 2 _ hQ, ?_⟩
  intro f hf d
  rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
  rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
  refine (Ideal.span {pluckerQuadric24 K}).sum_mem fun e _ => ?_
  rw [homogeneousComponent_of_isHomogeneous (hQ.mul (homogeneousComponent_isHomogeneous e g))]
  split_ifs
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · exact Ideal.zero_mem _

private lemma weightEulerOp_of (K : Type) [CommRing K]
    (M : ℤ → Type) [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)]
    (l : ℤ) (x : M l) :
    weightEulerOp K M (DirectSum.of M l x) = (l : K) • DirectSum.of M l x := by
  change weightEulerOp K M (DirectSum.lof K ℤ M l x) =
    (l : K) • DirectSum.lof K ℤ M l x
  rw [weightEulerOp, DirectSum.toModule_lof, LinearMap.smul_apply]

private lemma weightEulerOp_apply_component (K : Type) [CommRing K]
    (M : ℤ → Type) [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)]
    (m : ⨁ j : ℤ, M j) (j : ℤ) :
    (weightEulerOp K M m) j = (j : K) • m j := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [weightEulerOp_of, DirectSum.smul_apply]
    by_cases hij : j = i
    · subst j
      rfl
    · rw [DirectSum.of_eq_of_ne i j x hij, smul_zero, smul_zero]
  | add m₁ m₂ hm₁ hm₂ =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, smul_add, hm₁, hm₂]

private lemma part4_eigen (K : Type) [Field K] [CharZero K]
    (M : ℤ → Type) [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)]
    (l : ℤ) (m : ⨁ j : ℤ, M j) :
    weightEulerOp K M m = (l : K) • m ↔ ∃ x : M l, m = DirectSum.of M l x := by
  constructor
  · intro hm
    refine ⟨m l, DirectSum.ext fun j => ?_⟩
    by_cases hj : j = l
    · subst j
      simp
    · rw [DirectSum.of_eq_of_ne l j (m l) hj]
      have hcomp := congrArg (fun v : ⨁ i : ℤ, M i => v j) hm
      change (weightEulerOp K M m) j = ((l : K) • m) j at hcomp
      rw [weightEulerOp_apply_component, DirectSum.smul_apply] at hcomp
      have hsub : ((j : K) - (l : K)) • m j = 0 := by
        rw [sub_smul, hcomp, sub_self]
      have hne : (j : K) - (l : K) ≠ 0 := by
        intro h0
        exact hj (Int.cast_injective (sub_eq_zero.mp h0))
      exact (smul_eq_zero.mp hsub).resolve_left hne
  · rintro ⟨x, rfl⟩
    exact weightEulerOp_of K M l x

private lemma part4_unique (K : Type) [Field K] [CharZero K]
    (M : ℤ → Type) [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)]
    (T : (⨁ j : ℤ, M j) →ₗ[K] (⨁ j : ℤ, M j))
    (hT : ∀ (l : ℤ) (x : M l), T (DirectSum.of M l x) = (l : K) • DirectSum.of M l x) :
    T = weightEulerOp K M := by
  refine DirectSum.linearMap_ext K fun l => LinearMap.ext fun x => ?_
  change T (DirectSum.of M l x) = weightEulerOp K M (DirectSum.of M l x)
  rw [hT, weightEulerOp_of]

private lemma part4_leibniz (K : Type) [Field K] [CharZero K]
    (M : ℤ → Type) [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)]
    (σ : Type) [Fintype σ]
    (act : MvPolynomial σ K → (⨁ j : ℤ, M j) → (⨁ j : ℤ, M j))
    (hact : IsGradedAction act)
    (f : MvPolynomial σ K) (m : ⨁ j : ℤ, M j) :
    weightEulerOp K M (act f m) =
      act (eulerDeriv K σ f) m + act f (weightEulerOp K M m) := by
  rcases hact with ⟨hadd_f, hadd_m, hsmul_f, hdeg⟩
  have hzero_f (m' : ⨁ j : ℤ, M j) : act 0 m' = 0 := by
    have h := hadd_f 0 0 m'
    rw [zero_add] at h
    exact add_eq_left.mp h.symm
  have hzero_m (g : MvPolynomial σ K) : act g 0 = 0 := by
    have h := hadd_m g 0 0
    rw [add_zero] at h
    exact add_eq_left.mp h.symm
  have h_homog (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d)
      (m' : ⨁ j : ℤ, M j) :
      weightEulerOp K M (act g m') =
        act (eulerDeriv K σ g) m' + act g (weightEulerOp K M m') := by
    induction m' using DirectSum.induction_on with
    | zero => simp only [hzero_m, map_zero, add_zero]
    | of l x =>
      obtain ⟨y, hy⟩ := hdeg d g hg l x
      have hL : weightEulerOp K M (act g (DirectSum.of M l x)) =
          ((l + d : ℤ) : K) • act g (DirectSum.of M l x) := by
        rw [hy, weightEulerOp_of]
      let gAdd : (⨁ j : ℤ, M j) →+ (⨁ j : ℤ, M j) :=
        { toFun := act g
          map_zero' := hzero_m g
          map_add' := hadd_m g }
      have hR : act g ((l : K) • DirectSum.of M l x) =
          (l : K) • act g (DirectSum.of M l x) := by
        change gAdd ((l : K) • DirectSum.of M l x) = (l : K) • gAdd (DirectSum.of M l x)
        simpa only [Int.cast_smul_eq_zsmul K] using gAdd.map_zsmul l (DirectSum.of M l x)
      rw [hL, part1 K σ d g hg, hsmul_f, weightEulerOp_of, hR,
        Int.cast_add, Int.cast_natCast, add_smul, add_comm]
    | add m₁ m₂ hm₁ hm₂ =>
      simp only [hadd_m, map_add, hm₁, hm₂]
      abel
  have hsum (s : Finset ℕ) (F : ℕ → MvPolynomial σ K)
      (hF : ∀ d ∈ s, (F d).IsHomogeneous d) :
      weightEulerOp K M (act (∑ d ∈ s, F d) m) =
        act (eulerDeriv K σ (∑ d ∈ s, F d)) m + act (∑ d ∈ s, F d) (weightEulerOp K M m) := by
    classical
    induction s using Finset.induction with
    | empty => simp [hzero_f]
    | @insert d s hd ih =>
      simp only [Finset.sum_insert hd, hadd_f, map_add]
      rw [h_homog d (F d) (hF d (Finset.mem_insert_self d s)) m]
      rw [ih fun e he => hF e (Finset.mem_insert_of_mem he)]
      abel
  rw [← sum_homogeneousComponent f]
  exact hsum _ _ fun d _ => homogeneousComponent_isHomogeneous d f

private lemma part5 (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : Nat.Prime p) :
    eulerDeriv K (Fin 1) ((X 0 : MvPolynomial (Fin 1) K) ^ p) = 0 ∧
    ¬ ((X 0 : MvPolynomial (Fin 1) K) ^ p).IsHomogeneous 0 := by
  have hhom : ((X 0 : MvPolynomial (Fin 1) K) ^ p).IsHomogeneous p := by
    simpa using (isHomogeneous_X K 0).pow p
  constructor
  · rw [part1 K (Fin 1) p _ hhom, CharP.cast_eq_zero, zero_smul]
  · intro h0
    have hc : coeff (Finsupp.single 0 p) ((X 0 : MvPolynomial (Fin 1) K) ^ p) = 1 := by
      rw [X_pow_eq_monomial, coeff_monomial, if_pos rfl]
    have hdeg : (Finsupp.single (0 : Fin 1) p).degree = 0 := by
      rw [Finsupp.degree_eq_weight_one]
      exact h0 (hc ▸ one_ne_zero)
    rw [Finsupp.degree_single] at hdeg
    exact hp.ne_zero hdeg

end OMA.S_mo_121246.Sol

theorem OMA.solution : type_of% @OMA.S_mo_121246.main := by
  refine ⟨OMA.S_mo_121246.Sol.part1, OMA.S_mo_121246.Sol.part2,
    OMA.S_mo_121246.Sol.part3, ?_, OMA.S_mo_121246.Sol.part5⟩
  intro K _ _ M _ _
  exact ⟨OMA.S_mo_121246.Sol.part4_eigen K M,
    OMA.S_mo_121246.Sol.part4_unique K M,
    OMA.S_mo_121246.Sol.part4_leibniz K M⟩
