import OMAStatements.S_mo_27935

open OMA.S_mo_27935

namespace OMA.P_mo_27935

section charts
variable {B K : Type} [CommRing B] [Field K] [Algebra B K]

theorem div_mem {J : Ideal B} {a j : B} (hj : j ∈ J) :
    algebraMap B K j / algebraMap B K a ∈ chart K J a :=
  Algebra.subset_adjoin ⟨j, hj, rfl⟩

theorem chart_mono {J J' : Ideal B} (h : J ≤ J') (a : B) : chart K J a ≤ chart K J' a :=
  Algebra.adjoin_mono fun _ ⟨j, hj, hz⟩ => ⟨j, h hj, hz⟩

theorem chart_map {A : Type} [CommRing A] (φ : A →+* B) (I : Ideal A) (a : B) :
    chart K (I.map φ) a = Algebra.adjoin B {z | ∃ i ∈ I, z = algebraMap B K (φ i) / algebraMap B K a} := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    refine Submodule.span_induction (p := fun j _ => algebraMap B K j / algebraMap B K a ∈
      Algebra.adjoin B {z | ∃ i ∈ I, z = algebraMap B K (φ i) / algebraMap B K a}) ?_ ?_ ?_ ?_ hj
    · rintro _ ⟨i, hi, rfl⟩
      exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
    · rw [map_zero, zero_div]; exact Subalgebra.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add, add_div]; exact Subalgebra.add_mem _ hx hy
    · intro b x _ hx
      rw [smul_eq_mul, map_mul, mul_div_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) hx
  · refine Algebra.adjoin_mono ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨φ i, Ideal.mem_map_of_mem φ hi, rfl⟩

theorem nchart_eq {J J' : Ideal B} {a : B} (h : J ≤ J')
    (hint : ∀ j ∈ J', IsIntegral (chart K J a) (algebraMap B K j / algebraMap B K a)) :
    nchart K J a = nchart K J' a := by
  have key : chart K J' a ≤ (integralClosure (chart K J a) K).restrictScalars B := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hint j hj
  ext z
  constructor
  · rintro ⟨p, hp, hz⟩
    exact ⟨p.map (Subalgebra.inclusion (chart_mono h a)).toRingHom, hp.map _, by
      rw [Polynomial.eval₂_map]; exact hz⟩
  · rintro ⟨p, hp, hz⟩
    let ι : chart K J' a →+* integralClosure (chart K J a) K :=
      RingHom.codRestrict (algebraMap (chart K J' a) K) (integralClosure (chart K J a) K)
        (fun c => key c.2)
    have h1 : IsIntegral (integralClosure (chart K J a) K) z :=
      ⟨p.map ι, hp.map _, by rw [Polynomial.eval₂_map]; exact hz⟩
    exact isIntegral_trans (R := chart K J a) z h1

theorem integral_of_reduction {J J' : Ideal B} (n : ℕ) (hfg : J'.FG)
    (hr : J * J' ^ n = J' ^ (n + 1)) {a : B} (ha' : a ∈ J') (ha : algebraMap B K a ≠ 0)
    {j : B} (hj : j ∈ J') : IsIntegral (chart K J a) (algebraMap B K j / algebraMap B K a) := by
  classical
  let g : B →ₗ[B] K := (LinearMap.mulRight B ((algebraMap B K a)⁻¹ ^ n)) ∘ₗ Algebra.linearMap B K
  have hg : ∀ b, g b = algebraMap B K b * (algebraMap B K a)⁻¹ ^ n := fun b => rfl
  let N : Submodule (chart K J a) K := Submodule.span _ (g '' (J' ^ n : Ideal B))
  have hNfg : N.FG := by
    obtain ⟨S, hS⟩ := (Submodule.FG.pow hfg n : (J' ^ n).FG)
    refine ⟨S.image g, ?_⟩
    apply le_antisymm
    · refine Submodule.span_mono ?_
      rw [Finset.coe_image]
      exact Set.image_mono (hS ▸ Submodule.subset_span)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨b, hb, rfl⟩
      have hb' : b ∈ Submodule.span B (S : Set B) := hS ▸ hb
      have h2 : g b ∈ (Submodule.span B (S : Set B)).map g := ⟨b, hb', rfl⟩
      rw [Submodule.map_span] at h2
      rw [Finset.coe_image]
      exact Submodule.span_le_restrictScalars B (chart K J a) _ h2
  refine isIntegral_of_smul_mem_submodule N ?_ hNfg _ ?_
  · intro h0
    have h1 : g (a ^ n) ∈ N := Submodule.subset_span ⟨a ^ n, Ideal.pow_mem_pow ha' n, rfl⟩
    rw [h0, Submodule.mem_bot, hg, map_pow, ← mul_pow, mul_inv_cancel₀ ha, one_pow] at h1
    exact one_ne_zero h1
  · intro w hw
    refine Submodule.span_induction (p := fun w _ => (algebraMap B K j / algebraMap B K a) • w ∈ N)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨b, hb, rfl⟩
      have h1 : j * b ∈ J * J' ^ n := by
        rw [hr, pow_succ']; exact Ideal.mul_mem_mul hj hb
      have h2 : ∀ c ∈ J * J' ^ n, (algebraMap B K a)⁻¹ * g c ∈ N := by
        intro c hc
        refine Submodule.mul_induction_on hc ?_ ?_
        · intro i hi b hb
          have h3 := N.smul_mem ⟨_, div_mem (K := K) (a := a) hi⟩ (Submodule.subset_span ⟨b, hb, rfl⟩)
          convert h3 using 1
          rw [hg, map_mul]
          change _ = (algebraMap B K i / algebraMap B K a) * g b
          rw [hg]; ring
        · intro x y hx hy
          rw [map_add, mul_add]; exact N.add_mem hx hy
      have h3 := h2 _ h1
      convert h3 using 1
      rw [hg, hg, map_mul, smul_eq_mul]; ring
    · rw [smul_zero]; exact N.zero_mem
    · intro x y _ _ hx hy
      rw [smul_add]; exact N.add_mem hx hy
    · intro c x _ hx
      rw [smul_comm]; exact N.smul_mem c hx

theorem covering {J J' : Ideal B} (n : ℕ) (hr : J * J' ^ n = J' ^ (n + 1)) {a : B} (ha' : a ∈ J')
    (ha : algebraMap B K a ≠ 0) : (1 : K) ∈ Submodule.span (chart K J' a)
      {z | ∃ j ∈ J, z = algebraMap B K j / algebraMap B K a} := by
  set N := Submodule.span (chart K J' a) {z | ∃ j ∈ J, z = algebraMap B K j / algebraMap B K a}
  have hpow : ∀ (n : ℕ), ∀ b ∈ J' ^ n, algebraMap B K b / algebraMap B K a ^ n ∈ chart K J' a := by
    intro n
    induction n with
    | zero => intro b _; rw [pow_zero, div_one]; exact Subalgebra.algebraMap_mem _ b
    | succ n ih =>
      intro b hb
      rw [pow_succ] at hb
      refine Submodule.mul_induction_on hb ?_ ?_
      · intro x hx y hy
        have h1 := Subalgebra.mul_mem _ (ih x hx) (div_mem (K := K) (a := a) hy)
        convert h1 using 1
        rw [map_mul, pow_succ]; field_simp
      · intro x y hx hy
        rw [map_add, add_div]; exact Subalgebra.add_mem _ hx hy
  have h1 : ∀ c ∈ J * J' ^ n, algebraMap B K c / algebraMap B K a ^ (n + 1) ∈ N := by
    intro c hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro i hi b hb
      have h3 := N.smul_mem ⟨_, hpow n b hb⟩ (Submodule.subset_span ⟨i, hi, rfl⟩)
      convert h3 using 1
      change _ = (algebraMap B K b / algebraMap B K a ^ n) * (algebraMap B K i / algebraMap B K a)
      rw [map_mul, pow_succ]; field_simp
    · intro x y hx hy
      rw [map_add, add_div]; exact N.add_mem hx hy
  have h2 := h1 (a ^ (n + 1)) (hr ▸ Ideal.pow_mem_pow ha' _)
  rwa [map_pow, div_self (pow_ne_zero _ ha)] at h2

theorem chart_pow (J : Ideal B) (e : ℕ) (he : 1 ≤ e) {a : B} (haJ : a ∈ J)
    (ha : algebraMap B K a ≠ 0) : chart K (J ^ e) (a ^ e) = chart K J a := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    change algebraMap B K j / algebraMap B K (a ^ e) ∈ chart K J a
    rw [map_pow]
    clear he
    induction e generalizing j with
    | zero => rw [pow_zero, div_one]; exact Subalgebra.algebraMap_mem _ j
    | succ n ih =>
      rw [pow_succ] at hj
      refine Submodule.mul_induction_on hj ?_ ?_
      · intro x hx y hy
        have h1 := Subalgebra.mul_mem _ (ih x hx) (div_mem (K := K) (a := a) hy)
        convert h1 using 1
        rw [map_mul, pow_succ]; field_simp
      · intro x y hx hy
        rw [map_add, add_div]; exact Subalgebra.add_mem _ hx hy
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    refine Algebra.subset_adjoin ⟨j * a ^ (e - 1), ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
      rw [pow_succ']
      exact Ideal.mul_mem_mul hj (Ideal.pow_mem_pow haJ _)
    · obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
      rw [Nat.add_sub_cancel, map_mul, map_pow, map_pow, pow_succ]; field_simp

theorem reduction (u w : B) (e : ℕ) :
    Ideal.span {u ^ e, w ^ e} ≤ Ideal.span {u, w} ^ e ∧
    Ideal.span {u ^ e, w ^ e} * (Ideal.span {u, w} ^ e) ^ 1 = (Ideal.span {u, w} ^ e) ^ (1 + 1) := by
  have h1 : Ideal.span {u ^ e, w ^ e} ≤ Ideal.span {u, w} ^ e := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) e
    · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) e
  refine ⟨h1, le_antisymm ?_ ?_⟩
  · rw [pow_succ' _ 1]; exact Ideal.mul_mono_left h1
  · rw [pow_one, ← pow_mul, Ideal.span_insert, Ideal.span_insert, ← Submodule.add_eq_sup,
      ← Submodule.add_eq_sup, add_pow, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    set U := Ideal.span {u}
    set W := Ideal.span {w}
    rw [Ideal.sum_eq_sup]
    refine Finset.sup_le fun i hi => ?_
    refine Ideal.mul_le_left.trans ?_
    have hi' : i ≤ e * (1 + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hU : U ≤ U + W := le_sup_left
    have hW : W ≤ U + W := le_sup_right
    rcases le_total e i with h | h
    · calc U ^ i * W ^ (e * (1 + 1) - i) = U ^ e * (U ^ (i - e) * W ^ (e * (1 + 1) - i)) := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ (U ^ e + W ^ e) * ((U + W) ^ (i - e) * (U + W) ^ (e * (1 + 1) - i)) :=
            Ideal.mul_mono le_sup_left (Ideal.mul_mono (Ideal.pow_right_mono hU _) (Ideal.pow_right_mono hW _))
        _ = (U ^ e + W ^ e) * (U + W) ^ e := by rw [← pow_add]; congr 2; omega
    · calc U ^ i * W ^ (e * (1 + 1) - i) = W ^ e * (U ^ i * W ^ (e - i)) := by
            rw [mul_left_comm, ← pow_add]; congr 2; omega
        _ ≤ (U ^ e + W ^ e) * ((U + W) ^ i * (U + W) ^ (e - i)) :=
            Ideal.mul_mono le_sup_right (Ideal.mul_mono (Ideal.pow_right_mono hU _) (Ideal.pow_right_mono hW _))
        _ = (U ^ e + W ^ e) * (U + W) ^ e := by rw [← pow_add]; congr 2; omega

theorem nchart_pow (u w : B) (e : ℕ) (he : 1 ≤ e) {a : B} (ha : algebraMap B K a ≠ 0)
    (haJ : a ∈ Ideal.span {u, w}) (hae : a ^ e ∈ Ideal.span {u ^ e, w ^ e}) :
    nchart K (Ideal.span {u ^ e, w ^ e}) (a ^ e) = nchart K (Ideal.span {u, w}) a := by
  obtain ⟨h1, h2⟩ := reduction u w e
  have h3 : algebraMap B K (a ^ e) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ha
  have hfg : (Ideal.span {u, w} ^ e).FG :=
    Submodule.FG.pow (Submodule.fg_span ((Set.finite_singleton w).insert u)) e
  rw [nchart_eq h1 fun j hj => integral_of_reduction 1 hfg h2 (h1 hae) h3 hj]
  unfold nchart
  rw [chart_pow _ e he haJ ha]
end charts

section node
open MvPolynomial
variable (k : Type) [Field k] (m : ℕ)

theorem prime_node (hm : 2 ≤ m) :
    Prime (X 0 * X 1 - X 2 ^ m : MvPolynomial (Fin 3) k) := by
  have h : Irreducible ((X 1 : MvPolynomial (Fin 3) k) * X 0 + (- X 2 ^ m)) := by
    refine irreducible_mul_X_add _ _ 0 (X_ne_zero 1) ?_ ?_ ?_
    · rw [vars_X]; simp
    · intro h
      rw [vars_neg] at h
      have := vars_pow _ _ h
      rw [vars_X] at this
      simp at this
    · have hp : Prime (X 1 : MvPolynomial (Fin 3) k) := X_prime
      refine (hp.irreducible.isRelPrime_iff_not_dvd).2 ?_
      rw [dvd_neg]
      intro h
      have := hp.dvd_of_dvd_pow h
      rw [X_dvd_X] at this
      simp at this
  have h2 := h.prime
  convert h2 using 1
  ring

theorem dom (hm : 2 ≤ m) : IsDomain (Node k m) := by
  have hp := prime_node k m hm
  exact (Ideal.Quotient.isDomain_iff_prime _).2 ((Ideal.span_singleton_prime hp.ne_zero).2 hp)

/-- The arc sending u, v, t to monomials in two variables. -/
noncomputable def arc : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![X 0 ^ 2 * X 1 ^ 3, X 0 ^ (3 * m - 2) * X 1 ^ (2 * m - 3), X 0 ^ 3 * X 1 ^ 2]

theorem arc_rel (hm : 2 ≤ m) : arc k m (X 0 * X 1 - X 2 ^ m) = 0 := by
  unfold arc
  rw [map_sub, map_mul, map_pow, aeval_X, aeval_X, aeval_X]
  change (X 0 ^ 2 * X 1 ^ 3) * (X 0 ^ (3 * m - 2) * X 1 ^ (2 * m - 3)) - (X 0 ^ 3 * X 1 ^ 2) ^ m = 0
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show 2 + (3 * m - 2) = 3 * m by omega, show 3 + (2 * m - 3) = 2 * m by omega, sub_self]

/-- The arc on the node. -/
noncomputable def narc (hm : 2 ≤ m) : Node k m →+* MvPolynomial (Fin 2) k :=
  Ideal.Quotient.lift _ (arc k m).toRingHom (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    change arc k m _ = 0
    rw [map_mul, arc_rel k m hm, mul_zero])

theorem narc_u (hm : 2 ≤ m) : narc k m hm (u k m) = X 0 ^ 2 * X 1 ^ 3 := by
  change arc k m (X 0) = _
  unfold arc; rw [aeval_X]; rfl

theorem narc_t (hm : 2 ≤ m) : narc k m hm (t k m) = X 0 ^ 3 * X 1 ^ 2 := by
  change arc k m (X 2) = _
  unfold arc; rw [aeval_X]; rfl

/-- Polynomials in u and t. -/
noncomputable def ut : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k := aeval ![X 0, X 2]

theorem arc_ut_injective : Function.Injective (fun g => arc k m (ut k g)) := by
  let E : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun s =>
    Finsupp.single 0 (2 * s 0 + 3 * s 1) + Finsupp.single 1 (3 * s 0 + 2 * s 1)
  have hE : Function.Injective E := by
    intro s s' h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp [E] at h0 h1
    ext i
    fin_cases i
    · change s 0 = s' 0; omega
    · change s 1 = s' 1; omega
  have hmon : ∀ s c, arc k m (ut k (monomial s c)) = monomial (E s) c := by
    intro s c
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_mul, map_mul, map_mul]
    unfold ut arc
    simp only [map_pow, aeval_X, aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [E, Finsupp.add_apply, Finsupp.single_apply]
    simp only [Fin.isValue, if_true, if_false, zero_ne_one, one_ne_zero, add_zero, zero_add]
    ring
  have hsum : ∀ g, arc k m (ut k g) = AddMonoidAlgebra.mapDomain E g := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | monomial s c => rw [hmon]; exact (AddMonoidAlgebra.mapDomain_single).symm
    | add p q hp hq => rw [map_add, map_add, hp, hq]; exact (AddMonoidAlgebra.mapDomain_add _ _ _).symm
  intro g g' h
  apply AddMonoidAlgebra.mapDomain_injective hE
  rw [← hsum, ← hsum]; exact h

theorem narc_injective (hm : 2 ≤ m) : Function.Injective (narc k m hm) := by
  haveI := dom k m hm
  have hu : u k m ≠ 0 := by
    intro h
    have h1 := narc_u k m hm
    rw [h, map_zero] at h1
    exact mul_ne_zero (pow_ne_zero 2 (X_ne_zero 0)) (pow_ne_zero 3 (X_ne_zero 1)) h1.symm
  have huv : u k m * Ideal.Quotient.mk _ (X 1) = t k m ^ m := by
    unfold u t
    rw [← map_mul, ← map_pow]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
  have hred : ∀ f : MvPolynomial (Fin 3) k, ∃ (N : ℕ) (g : MvPolynomial (Fin 2) k),
      u k m ^ N * Ideal.Quotient.mk _ f = Ideal.Quotient.mk _ (ut k g) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, by unfold ut; rw [aeval_C, pow_zero, one_mul]; rfl⟩
    | add p q hp hq =>
      obtain ⟨N, g, hg⟩ := hp
      obtain ⟨M, h, hh⟩ := hq
      refine ⟨N + M, X 0 ^ M * g + X 0 ^ N * h, ?_⟩
      rw [map_add (ut k), map_mul (ut k), map_mul (ut k), map_pow, map_pow, map_add, map_add, map_mul, map_mul, ← hg, ← hh]
      have : Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 - X 2 ^ m : MvPolynomial (Fin 3) k)}) (ut k (X 0)) = u k m := by
        unfold ut; rw [aeval_X]; rfl
      rw [map_pow, map_pow, this]; ring
    | mul_X p i hp =>
      obtain ⟨N, g, hg⟩ := hp
      have h0 : Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 - X 2 ^ m : MvPolynomial (Fin 3) k)}) (ut k (X 0)) = u k m := by
        unfold ut; rw [aeval_X]; rfl
      have h2 : Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 - X 2 ^ m : MvPolynomial (Fin 3) k)}) (ut k (X 1)) = t k m := by
        unfold ut; rw [aeval_X]; rfl
      fin_cases i
      · refine ⟨N, g * X 0, ?_⟩
        rw [map_mul (ut k), map_mul, map_mul, ← hg, h0, mul_assoc]; rfl
      · refine ⟨N + 1, g * X 1 ^ m, ?_⟩
        rw [map_mul (ut k), map_mul, map_mul, ← hg, map_pow, map_pow, h2, ← huv, pow_succ]
        change _ * (_ * Ideal.Quotient.mk _ (X 1)) = _
        ring
      · refine ⟨N, g * X 1, ?_⟩
        rw [map_mul (ut k), map_mul, map_mul, ← hg, h2, mul_assoc]; rfl
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨N, g, hg⟩ := hred f
  have h1 : arc k m (ut k g) = 0 := by
    change narc k m hm (Ideal.Quotient.mk _ (ut k g)) = 0
    rw [← hg, map_mul, hb, mul_zero]
  have h2 : g = 0 := arc_ut_injective k m (by change arc k m (ut k g) = arc k m (ut k 0); rw [h1]; simp)
  rw [h2, map_zero, map_zero] at hg
  exact (mul_eq_zero.1 hg).resolve_left (pow_ne_zero N hu)

theorem not_principal (e : ℕ) (hm : 2 ≤ m) (he : 2 ≤ e) (K : Type) [Field K] [Algebra (Node k m) K]
    [IsFractionRing (Node k m) K] (r : K)
    (hr : r = algebraMap (Node k m) K (u k m) / algebraMap (Node k m) K (t k m)) :
    ¬ ∃ s1 ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m),
          ∃ s2 ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m), s1 + s2 = 1 ∧
            s1 * r ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m) ∧
            s2 * r⁻¹ ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m) := by
  haveI := dom k m hm
  let P := MvPolynomial (Fin 2) k
  let L := FractionRing P
  have hinj : Function.Injective ((algebraMap P L).comp (narc k m hm)) :=
    (IsFractionRing.injective P L).comp (narc_injective k m hm)
  let Θ : K →+* L := IsFractionRing.lift hinj
  have hΘ : ∀ b, Θ (algebraMap (Node k m) K b) = algebraMap P L (narc k m hm b) := fun b =>
    IsFractionRing.lift_algebraMap hinj b
  let x : L := algebraMap P L (X 0)
  let y : L := algebraMap P L (X 1)
  have hx : x ≠ 0 := by
    change algebraMap P L _ ≠ 0
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero 0
  have hy : y ≠ 0 := by
    change algebraMap P L _ ≠ 0
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero 1
  have hu : Θ (algebraMap (Node k m) K (u k m)) = x ^ 2 * y ^ 3 := by
    rw [hΘ, narc_u, map_mul, map_pow, map_pow]
  have ht : Θ (algebraMap (Node k m) K (t k m)) = x ^ 3 * y ^ 2 := by
    rw [hΘ, narc_t, map_mul, map_pow, map_pow]
  have hC : ∀ c ∈ chart K (Ideal.span {u k m ^ e, t k m}) (t k m), Θ c ∈ (algebraMap P L).range := by
    intro c hc
    refine Algebra.adjoin_induction (p := fun c _ => Θ c ∈ (algebraMap P L).range) ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hj
      refine ⟨narc k m hm a * (X 0 ^ (2 * e - 3) * X 1 ^ (3 * e - 2)) + narc k m hm b, ?_⟩
      rw [map_div₀, map_add (algebraMap (Node k m) K), map_mul (algebraMap (Node k m) K),
        map_mul (algebraMap (Node k m) K), map_pow (algebraMap (Node k m) K), map_add Θ, map_mul Θ,
        map_mul Θ, map_pow Θ, hu, ht, hΘ, hΘ, map_add, map_mul, map_mul, map_pow, map_pow]
      change _ * (x ^ _ * y ^ _) + _ = _
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 2 hy)), mul_pow, ← pow_mul, ← pow_mul,
        show 2 * e = (2 * e - 3) + 3 by omega, show 3 * e = (3 * e - 2) + 2 by omega, pow_add x, pow_add y,
        show (2 * e - 3 + 3) - 3 = 2 * e - 3 by omega, show (3 * e - 2 + 2) - 2 = 3 * e - 2 by omega]
      ring
    · intro b; exact ⟨_, (hΘ b).symm⟩
    · intro a b _ _ ha hb; rw [map_add]; exact Subring.add_mem _ ha hb
    · intro a b _ _ ha hb; rw [map_mul]; exact Subring.mul_mem _ ha hb
  have hN : ∀ c ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m), ∃ p : P, algebraMap P L p = Θ c := by
    rintro c ⟨p, hp, hc⟩
    let C := chart K (Ideal.span {u k m ^ e, t k m}) (t k m)
    let ψ : C →+* (algebraMap P L).range := (Θ.comp (algebraMap C K)).codRestrict _ (fun c => hC c.1 c.2)
    have h1 : IsIntegral (algebraMap P L).range (Θ c) := by
      refine ⟨p.map ψ, hp.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have h2 := congrArg Θ hc
      rw [map_zero, Polynomial.hom_eval₂] at h2
      have h5 : (algebraMap (algebraMap P L).range L).comp ψ = Θ.comp (algebraMap C K) := by
        ext a; rfl
      rw [h5]
      exact h2
    have h2 : IsIntegral P (Θ c) := by
      obtain ⟨q, hq, hqc⟩ := h1
      let ε : P ≃+* (algebraMap P L).range :=
        RingEquiv.ofBijective (algebraMap P L).rangeRestrict
          ⟨fun a b hab => IsFractionRing.injective P L (congrArg Subtype.val hab),
            (algebraMap P L).rangeRestrict_surjective⟩
      refine ⟨q.map ε.symm.toRingHom, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      convert hqc using 2
      ext a
      obtain ⟨b, rfl⟩ := ε.surjective a
      change algebraMap P L (ε.symm (ε b)) = algebraMap P L b
      rw [ε.symm_apply_apply]
    exact IsIntegrallyClosed.isIntegral_iff.1 h2
  have hΘr : Θ r = y / x := by
    rw [hr, map_div₀, hu, ht, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 2 hy)) hx]; ring
  rintro ⟨s1, h1, s2, h2, h12, h3, h4⟩
  obtain ⟨p1, hp1⟩ := hN s1 h1
  obtain ⟨p2, hp2⟩ := hN s2 h2
  obtain ⟨q1, hq1⟩ := hN _ h3
  obtain ⟨q2, hq2⟩ := hN _ h4
  have hPinj := IsFractionRing.injective P L
  have e1 : p1 * X 1 = q1 * X 0 := by
    apply hPinj
    rw [map_mul, map_mul, hp1, hq1, map_mul, hΘr]
    change Θ s1 * y = Θ s1 * (y / x) * x
    rw [mul_assoc, div_mul_cancel₀ _ hx]
  have e2 : p2 * X 0 = q2 * X 1 := by
    apply hPinj
    rw [map_mul, map_mul, hp2, hq2, map_mul, map_inv₀, hΘr]
    change Θ s2 * x = Θ s2 * (y / x)⁻¹ * y
    rw [inv_div, mul_assoc, div_mul_cancel₀ _ hy]
  have e3 : p1 + p2 = 1 := by
    apply hPinj
    rw [map_add, map_one, hp1, hp2, ← map_add, h12, map_one]
  have hX0 : Prime (X 0 : P) := X_prime
  have hX1 : Prime (X 1 : P) := X_prime
  have d1 : (X 0 : P) ∣ p1 := (hX0.dvd_or_dvd (Dvd.intro_left q1 e1.symm)).resolve_right (by
    rw [X_dvd_X]; simp)
  have d2 : (X 1 : P) ∣ p2 := (hX1.dvd_or_dvd (Dvd.intro_left q2 e2.symm)).resolve_right (by
    rw [X_dvd_X]; simp)
  obtain ⟨a, rfl⟩ := d1
  obtain ⟨b, rfl⟩ := d2
  have := congrArg (constantCoeff (R := k) (σ := Fin 2)) e3
  simp at this
end node

end OMA.P_mo_27935

open OMA.P_mo_27935

theorem OMA.solution : type_of% @OMA.S_mo_27935.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B K _ _ _ _ φ I a
    exact chart_map φ I (φ a)
  · intro B K _ _ _ J J' n hfg hle hr
    exact ⟨fun a ha h0 => nchart_eq hle fun j hj => integral_of_reduction n hfg hr (hle ha) h0 hj,
      fun a ha h0 => covering n hr ha h0⟩
  · intro B K _ _ _ J e he a haJ ha
    exact chart_pow J e he haJ ha
  · intro A B K _ _ _ _ φ x s u e j he hx hu hs
    have h1 : (Ideal.span {x, s ^ (e * j)}).map φ = Ideal.span {u ^ e, (φ s ^ j) ^ e} := by
      rw [Ideal.map_span, Set.image_pair, hx, map_pow, ← pow_mul, mul_comm j e]
    have h2 : algebraMap B K (φ s ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hs
    have h3 : φ (s ^ (e * j)) = (φ s ^ j) ^ e := by rw [map_pow, ← pow_mul, mul_comm j e]
    rw [h1, hx, h3]
    exact ⟨nchart_pow u _ e he hu (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)),
      nchart_pow u _ e he h2 (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))⟩
  · intro k _ m e hm he
    refine ⟨dom k m hm, fun K _ _ _ => ?_⟩
    exact not_principal k m e hm he K _ rfl
