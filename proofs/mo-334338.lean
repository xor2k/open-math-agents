import OMAStatements.S_mo_334338
import Mathlib

namespace OMA_Helpers
open MvPolynomial

lemma dim_le {k σ : Type} [Field k] [IsAlgClosed k] [Fintype σ] :
    (Fintype.card σ : ℕ∞) ≤ (vanishingIdeal k {(0 : σ → k)} : Ideal (MvPolynomial σ k)).height := by
  have h1 : ringKrullDim (MvPolynomial σ k) ≤
      ((vanishingIdeal k {(0 : σ → k)} : Ideal (MvPolynomial σ k)).height : WithBot ℕ∞) := by
    rw [ringKrullDim_le_iff_isMaximal_height_le]
    intro M hM
    obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hM
    let e : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
      AlgEquiv.ofAlgHom (aeval (fun i => X i + C (x i))) (aeval (fun i => X i - C (x i)))
        (by ext i; simp [← algebraMap_eq]) (by ext i; simp [← algebraMap_eq])
    have h2 : (vanishingIdeal k {x} : Ideal (MvPolynomial σ k)) =
        (vanishingIdeal k {(0 : σ → k)}).comap (e.toRingEquiv : _ ≃+* _) := by
      ext p
      rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff]
      have : (aeval (0 : σ → k)).comp (e : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) = aeval x := by
        ext i; simp [e]
      rw [← this]; rfl
    rw [h2, RingEquiv.height_comap]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h1
  exact_mod_cast h1

lemma common_zero {k σ : Type} [Field k] [IsAlgClosed k] [Fintype σ] {r d : ℕ}
    (f : Fin r → MvPolynomial σ k) (hf : ∀ j, (f j).IsHomogeneous d) (hd : 0 < d)
    (hr : r < Fintype.card σ) : ∃ x : σ → k, x ≠ 0 ∧ ∀ j, eval x (f j) = 0 := by
  by_contra! hcon
  have h0 : ∀ j, eval (0 : σ → k) (f j) = 0 := fun j => by
    have := (hf j).coeff_eq_zero (d := 0) (by simpa using hd.ne)
    simpa [← constantCoeff_eq] using this
  have hz : zeroLocus k (Ideal.span (Set.range f)) = {(0 : σ → k)} := by
    rw [zeroLocus_span]
    ext x
    simp only [Set.forall_mem_range, Set.mem_setOf_eq, Set.mem_singleton_iff, aeval_eq_eval]
    constructor
    · intro h
      by_contra hx
      obtain ⟨j, hj⟩ := hcon x hx
      exact hj (h j)
    · rintro rfl; exact h0
  have hrad := vanishingIdeal_zeroLocus_eq_radical (K := k) (Ideal.span (Set.range f))
  rw [hz] at hrad
  have hmin : (vanishingIdeal k {(0 : σ → k)} : Ideal (MvPolynomial σ k)) ∈
      (Ideal.span (Set.range f)).minimalPrimes := by
    refine ⟨⟨inferInstance, hrad ▸ Ideal.le_radical⟩, ?_⟩
    rintro q ⟨hq, hq'⟩ -
    rw [hrad]
    exact hq.radical_le_iff.2 hq'
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range f) hmin
  have h2 := dim_le (k := k) (σ := σ)
  have h3 : (Set.range f).ncard ≤ r := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
    simp [Set.ncard_univ]
  have h4 := h2.trans h1
  have h5 : Fintype.card σ ≤ (Set.range f).ncard := by exact_mod_cast h4
  omega

/-- coefficientwise homogeneous with degree bound -/
def P {k σ : Type} [Field k] (d D : ℕ) (p : Polynomial (MvPolynomial σ k)) : Prop :=
  (∀ m, (p.coeff m).IsHomogeneous d) ∧ p.natDegree ≤ D

lemma P_mul {k σ : Type} [Field k] {d D d' D' : ℕ} {p q : Polynomial (MvPolynomial σ k)}
    (hp : P d D p) (hq : P d' D' q) : P (d + d') (D + D') (p * q) := by
  refine ⟨fun m => ?_, Polynomial.natDegree_mul_le_of_le hp.2 hq.2⟩
  rw [Polynomial.coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun i _ => (hp.1 _).mul (hq.1 _)

lemma P_one {k σ : Type} [Field k] : P 0 0 (1 : Polynomial (MvPolynomial σ k)) := by
  refine ⟨fun m => ?_, by simp⟩
  rw [Polynomial.coeff_one]
  split_ifs
  · exact isHomogeneous_one _ _
  · exact isHomogeneous_zero _ _ _

lemma P_sum {k σ ι : Type} [Field k] {d D : ℕ} (s : Finset ι)
    (p : ι → Polynomial (MvPolynomial σ k)) (h : ∀ i ∈ s, P d D (p i)) :
    P d D (∑ i ∈ s, p i) := by
  refine ⟨fun m => ?_, Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).2⟩
  rw [Polynomial.finsetSum_coeff]
  exact IsHomogeneous.sum _ _ _ fun i hi => (h i hi).1 _

lemma P_pow {k σ : Type} [Field k] {N : ℕ} {p : Polynomial (MvPolynomial σ k)}
    (hp : P 1 N p) (e : ℕ) : P e (e * N) (p ^ e) := by
  induction e with
  | zero => simpa using P_one
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact P_mul ih hp

lemma P_prod {k σ ι : Type} [Field k] {N : ℕ} (s : Finset ι)
    (p : ι → Polynomial (MvPolynomial σ k)) (h : ∀ i, P 1 N (p i)) (e : ι → ℕ) :
    P (∑ i ∈ s, e i) ((∑ i ∈ s, e i) * N) (∏ i ∈ s, p i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]
    exact P_mul (P_pow (h a) _) ih

lemma core {k : Type} [Field k] [IsAlgClosed k] (n d : ℕ)
    (F : MvPolynomial (Fin n) (Polynomial k)) (hF : F.IsHomogeneous d) (hd : 0 < d) (hn : d < n) :
    ∃ s : Fin n → Polynomial k, s ≠ 0 ∧ eval s F = 0 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ m ∈ F.support, (F.coeff m).natDegree ≤ N :=
    ⟨F.support.sup fun m => (F.coeff m).natDegree,
      fun m hm => Finset.le_sup (f := fun m => (F.coeff m).natDegree) hm⟩
  let R := MvPolynomial (Fin n × Fin (N + 1)) k
  let S : Fin n → Polynomial R := fun i =>
    ∑ j : Fin (N + 1), Polynomial.C (X (i, j)) * Polynomial.X ^ (j : ℕ)
  let G : Polynomial R := eval₂ (Polynomial.mapRingHom (C : k →+* R)) S F
  have hS : ∀ i, P 1 N (S i) := fun i => by
    refine P_sum _ _ fun j _ => ⟨fun m => ?_, ?_⟩
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hG : P d (N + d * N) G := by
    simp only [G, eval₂_eq]
    refine P_sum _ _ fun m hm => ?_
    have h1 : ∑ i ∈ m.support, m i = d := by
      have := hF (mem_support_iff.1 hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    have h2 : P 0 N (Polynomial.mapRingHom (C : k →+* R) (F.coeff m)) := by
      refine ⟨fun a => ?_, ?_⟩
      · rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
        exact isHomogeneous_C _ _
      · exact Polynomial.natDegree_map_le.trans (hN m hm)
    have := P_mul h2 (P_prod m.support S hS m)
    rwa [h1, zero_add] at this
  obtain ⟨a, ha, hz⟩ := common_zero (k := k) (r := N + d * N + 1) (fun j => G.coeff j)
    (fun j => hG.1 j) hd (by simp; nlinarith)
  let s : Fin n → Polynomial k := fun i =>
    ∑ j : Fin (N + 1), Polynomial.C (a (i, j)) * Polynomial.X ^ (j : ℕ)
  have hs : Polynomial.mapRingHom (eval a) G = eval s F := by
    simp only [G]
    rw [eval₂_comp_left]
    change _ = eval₂ (RingHom.id _) s F
    congr 1
    · ext x <;> simp
    · funext i
      simp [S, s, Polynomial.map_sum]
  refine ⟨s, fun h => ha ?_, ?_⟩
  · funext ⟨i, j⟩
    have := congrArg (fun p => Polynomial.coeff p (j : ℕ)) (congrFun h i)
    simpa [s, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj] using this
  · rw [← hs]
    ext m
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hm : m < N + d * N + 1
    · exact hz ⟨m, hm⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hG.2; omega), map_zero]

lemma eval_scale {R : Type} [CommRing R] {n d : ℕ} (F : MvPolynomial (Fin n) R)
    (hF : F.IsHomogeneous d) (g : R) (s : Fin n → R) :
    eval (fun i => g * s i) F = g ^ d * eval s F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i ∈ m.support, m i = d := by
    have := hF (mem_support_iff.1 hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma eval_push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    (F : MvPolynomial (Fin n) A) (s : Fin n → A) :
    eval (fun i => f (s i)) (map f F) = f (eval s F) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]; rfl

lemma part2 {k : Type} [Field k] [IsAlgClosed k] (n d : ℕ)
    (F : MvPolynomial (Fin n) (Polynomial k)) (hF : F.IsHomogeneous d) (hd : 0 < d) (hn : d < n) :
    ∃ s : Fin n → Polynomial k, eval s F = 0 ∧ ∀ t : k, (fun i => (s i).eval t) ≠ 0 ∧
      eval (fun i => (s i).eval t) (map (Polynomial.evalRingHom t) F) = 0 := by
  classical
  obtain ⟨s, hs, hz⟩ := core n d F hF hd hn
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hs
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd s (s := Finset.univ) ⟨i0, Finset.mem_univ _⟩
  generalize Finset.univ.gcd s = c at hg
  have hs' : s = fun i => c * g i := funext fun i => hg i (Finset.mem_univ _)
  have hne : c ≠ 0 := fun h => hi0 (by
    rw [hg i0 (Finset.mem_univ _), h, zero_mul]; rfl)
  have hgz : eval g F = 0 := by
    rw [hs', eval_scale F hF] at hz
    exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hne)
  refine ⟨g, hgz, fun t => ⟨fun h => ?_, ?_⟩⟩
  · have : (Polynomial.X - Polynomial.C t) ∣ Finset.univ.gcd g :=
      Finset.dvd_gcd fun i _ => Polynomial.dvd_iff_isRoot.2 (congrFun h i)
    rw [hg1] at this
    exact Polynomial.not_isUnit_X_sub_C t (isUnit_of_dvd_one this)
  · have := eval_push (Polynomial.evalRingHom t) F g
    rw [hgz, map_zero] at this
    exact this

lemma part1 {k : Type} [Field k] [IsAlgClosed k] (n d : ℕ)
    (F : MvPolynomial (Fin n) (RatFunc k)) (hF : F.IsHomogeneous d) (hd : 0 < d) (hn : d < n) :
    ∃ x : Fin n → RatFunc k, x ≠ 0 ∧ eval x F = 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial k))
    F.support (fun m => F.coeff m)
  have hb' : ∀ m, ∃ c : Polynomial k, m ∈ F.support →
      algebraMap _ (RatFunc k) c = algebraMap _ (RatFunc k) (b : Polynomial k) * F.coeff m := by
    intro m
    by_cases hm : m ∈ F.support
    · obtain ⟨c, hc⟩ := hb m hm
      exact ⟨c, fun _ => by rw [hc, Algebra.smul_def]⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose c hc using hb'
  let F' : MvPolynomial (Fin n) (Polynomial k) := ∑ m ∈ F.support, monomial m (c m)
  have h1 : map (algebraMap _ (RatFunc k)) F' =
      C (algebraMap _ (RatFunc k) (b : Polynomial k)) * F := by
    conv_rhs => rw [F.as_sum, Finset.mul_sum]
    simp only [F', map_sum, map_monomial, C_mul_monomial]
    exact Finset.sum_congr rfl fun m hm => by rw [hc m hm]
  have h2 : F'.IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m hm =>
    isHomogeneous_monomial _ (by
      have := hF (mem_support_iff.1 hm)
      change ∑ i ∈ m.support, m i = d
      simpa [Finsupp.weight_apply, Finsupp.sum] using this)
  obtain ⟨s, hs, hz⟩ := core n d F' h2 hd hn
  have hinj := IsFractionRing.injective (Polynomial k) (RatFunc k)
  refine ⟨fun i => algebraMap _ (RatFunc k) (s i), fun h => hs ?_, ?_⟩
  · funext i
    exact hinj (by simpa using congrFun h i)
  · have := eval_push (algebraMap _ (RatFunc k)) F' s
    rw [hz, h1, map_zero, map_mul, eval_C] at this
    refine (mul_eq_zero.1 this).resolve_left fun h => ?_
    exact nonZeroDivisors.coe_ne_zero b (hinj (by simpa using h))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_334338.main := by
  intro k _ _
  refine ⟨fun n d F => part1 n d F, fun n d F => part2 n d F, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_334338.twist
    refine MvPolynomial.IsHomogeneous.sub ?_ ?_
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (Polynomial.X : Polynomial k)).mul
        (MvPolynomial.isHomogeneous_X_pow (R := Polynomial k) (1 : Fin 2) 2)
  · intro t
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by norm_num)
    refine ⟨![z, 1], fun h => by simpa using congrFun h 1, ?_⟩
    simp [OMA.S_mo_334338.twist, hz]
  · intro x hx
    simp only [OMA.S_mo_334338.twist, map_sub, map_mul, map_pow, MvPolynomial.map_X,
      MvPolynomial.map_C, MvPolynomial.eval_X, MvPolynomial.eval_C, RatFunc.algebraMap_X] at hx
    have h1 : x 1 = 0 := by
      by_contra h1
      have hx' : x 0 * x 0 = RatFunc.X * (x 1 * x 1) := by linear_combination hx
      have h0 : x 0 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hx'
        exact mul_ne_zero RatFunc.X_ne_zero (mul_ne_zero h1 h1) hx'.symm
      have := congrArg RatFunc.intDegree hx'
      rw [RatFunc.intDegree_mul h0 h0, RatFunc.intDegree_mul RatFunc.X_ne_zero (mul_ne_zero h1 h1),
        RatFunc.intDegree_mul h1 h1, RatFunc.intDegree_X] at this
      omega
    have h0 : x 0 = 0 := by simpa [h1] using hx
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X) (n := 2) (by norm_num)
    refine ⟨![z, 1], fun h => by simpa using congrFun h 1, ?_⟩
    simp [OMA.S_mo_334338.twist, hz]
