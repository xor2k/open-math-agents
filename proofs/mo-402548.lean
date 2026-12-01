import OMAStatements.S_mo_402548

open Polynomial
open scoped PowerSeries

namespace McAdam

noncomputable section

variable {k : Type} [Field k]

private abbrev D (k : Type) := PowerSeries k
private abbrev A (k : Type) [Semiring k] := Polynomial (D k)
private abbrev B (k : Type) [Semiring k] := Polynomial (A k)

local instance : CommRing (D k) := inferInstance
local instance : CommRing (A k) := inferInstance
local instance : CommRing (B k) := inferInstance

private abbrev t : D k := PowerSeries.X

private abbrev a : A k := C (t (k := k))

private abbrev b : A k := X * (X - 1)

private abbrev relation : B k := C (a (k := k)) * X - C (b (k := k))

private lemma adic : IsAdicComplete (IsLocalRing.maximalIdeal (D k)) (D k) := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

private lemma prime_t : Prime (t (k := k)) := by
  apply (Ideal.span_singleton_prime PowerSeries.X_ne_zero).mp
  rw [← PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

private lemma relation_prime : Prime (relation (k := k)) := by
  have ha : Prime (a (k := k)) := Polynomial.prime_C_iff.mpr prime_t
  have hab : ¬ a (k := k) ∣ b (k := k) := by
    intro h
    have := (C_dvd_iff_dvd_coeff _ _).mp h 2
    have hb : (b (k := k)).coeff 2 = 1 := by
      simp only [b, mul_sub, mul_one, coeff_sub, ← pow_two, coeff_X_pow, coeff_X]
      norm_num
    rw [hb] at this
    exact prime_t.not_isUnit (isUnit_iff_dvd_one.mpr this)
  have hrel : IsRelPrime (a (k := k)) (-(b (k := k))) :=
    ha.irreducible.isRelPrime_iff_not_dvd.mpr fun hh => hab hh.of_neg_right
  have hp := (irreducible_C_mul_X_add_C ha.ne_zero hrel).prime
  simpa only [relation, sub_eq_add_neg, map_neg] using hp

private abbrev residue : D k →+* IsLocalRing.ResidueField (D k) := IsLocalRing.residue (D k)

private lemma reduction_nonzero {f : A k} (hf : ¬ a (k := k) ∣ f) :
    (f : PowerSeries (D k)).map residue ≠ 0 := by
  intro h
  apply hf
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have hi := congrArg (PowerSeries.coeff i) h
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, map_zero] at hi
  rw [← Ideal.mem_span_singleton, ← PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hi

/-- A primitive polynomial has a factor distinguished at zero, with complementary
factor having unit constant coefficient. -/
private lemma primitive_factor {f : A k} (hf : ¬ a (k := k) ∣ f) :
    ∃ g q : A k, f = g * q ∧ (g.map residue).eval 1 = 1 ∧ IsUnit (residue (q.coeff 0)) := by
  let := adic (k := k)
  obtain ⟨g, u, hu⟩ :=
    PowerSeries.exists_isWeierstrassFactorization (reduction_nonzero hf)
  have hg := hu.isDistinguishedAt
  have hdeg : g.degree =
      (((g : PowerSeries (D k)).map residue).order.toNat : WithBot ℕ) := by
    change g.degree = (((g : PowerSeries (D k)).map (Ideal.Quotient.mk _)).order.toNat : WithBot ℕ)
    convert hg.degree_eq_coe_lift_order_map g 1
      (by
        rw [PowerSeries.constantCoeff_one, ← Ideal.ne_top_iff_one]
        exact Ideal.IsMaximal.ne_top inferInstance)
      (by simp) using 1
    rw [ENat.lift_eq_toNat_of_lt_top]
  have hrem := (degree_modByMonic_lt f hg.monic).trans_eq hdeg
  have heq : (g : PowerSeries (D k)) * (↑(f /ₘ g) : PowerSeries (D k)) +
      (↑(f %ₘ g) : PowerSeries (D k)) = (g : PowerSeries (D k)) * u + (↑(0 : A k) : PowerSeries (D k)) := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_add, add_comm, modByMonic_add_div,
      hu.eq_mul, Polynomial.coe_zero, add_zero]
  obtain ⟨hq, hr⟩ := hg.isWeierstrassDivisorAt'.eq_of_mul_add_eq_mul_add hrem
    (by rw [degree_zero]; exact WithBot.bot_lt_coe _) heq
  refine ⟨g, f /ₘ g, ?_, ?_, ?_⟩
  · have h := modByMonic_add_div f g
    rwa [hr, zero_add, eq_comm] at h
  · change (g.map (Ideal.Quotient.mk _)).eval 1 = 1
    rw [hg.map_eq_X_pow]
    simp
  · rw [← Polynomial.constantCoeff_coe, hq]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hu.isUnit).map _

/-- The only possible common nonzero prime of the two specializations contains the
uniformizer. -/
private lemma contains_uniformizer {J : Ideal (A k)} (hJ : J.IsPrime) (hne : J ≠ ⊥)
    (h0 : ∀ f ∈ J, (f.map residue).eval 0 = 0)
    (h1 : ∀ f ∈ J, (f.map residue).eval 1 = 0) : a (k := k) ∈ J := by
  obtain ⟨f, hf, hprim⟩ := hJ.exists_mem_prime_of_ne_bot hne
  by_contra ht
  have hndvd : ¬ a (k := k) ∣ f := by
    rintro ⟨q, rfl⟩
    exact ht ((J.mul_unit_mem_iff_mem
      ((hprim.irreducible.isUnit_or_isUnit rfl).resolve_left
        (Polynomial.prime_C_iff.mpr (prime_t (k := k))).not_isUnit)).mp hf)
  obtain ⟨g, q, rfl, hg, hq⟩ := primitive_factor hndvd
  rcases hJ.mem_or_mem hf with hm | hm
  · exact zero_ne_one ((h1 g hm).symm.trans hg)
  · apply hq.ne_zero
    rw [coeff_zero_eq_eval_zero]
    simpa using h0 q hm

private abbrev I : Ideal (B k) := Ideal.span {relation (k := k)}

private instance : (I (k := k)).IsPrime :=
  (Ideal.span_singleton_prime (relation_prime (k := k)).ne_zero).mpr relation_prime

private abbrev R : Type := (B k) ⧸ (I (k := k))

private abbrev proj : B k →+* R (k := k) := Ideal.Quotient.mk _

private abbrev inc : A k →+* R (k := k) := proj.comp C

private abbrev x : R (k := k) := inc X
private abbrev z : R (k := k) := proj X
private abbrev uniformizer : R (k := k) := inc a

private lemma eqn : uniformizer (k := k) * z = x * (x - 1) := by
  have h := (Ideal.Quotient.eq_zero_iff_mem).2
    (Ideal.subset_span (Set.mem_singleton (relation (k := k))))
  change proj (relation (k := k)) = 0 at h
  simpa only [relation, b, map_sub, map_mul, map_one, sub_eq_zero,
    RingHom.comp_apply] using h

private abbrev F (k : Type) [Field k] := IsLocalRing.ResidueField (PowerSeries k)

private def specializeCoeff (c : D k) : A k →+* F (k := k) := residue.comp (evalRingHom c)

private def specializeRaw (c : D k) : B k →+* Polynomial (F (k := k)) :=
  mapRingHom (specializeCoeff c)

private lemma specialize_relation {c : D k} (hc : c = 0 ∨ c = 1) :
    specializeRaw c relation = 0 := by
  rcases hc with rfl | rfl <;>
    simp [specializeRaw, specializeCoeff, relation, b, a, t, residue,
      PowerSeries.maximalIdeal_eq_span_X]

private def branch (c : D k) (hc : c = 0 ∨ c = 1) :
    R (k := k) →+* Polynomial (F (k := k)) :=
  Ideal.Quotient.lift _ (specializeRaw c) fun _ hf =>
    (show I (k := k) ≤ RingHom.ker (specializeRaw c) from
      (Ideal.span_singleton_le_iff_mem _).mpr (specialize_relation hc)) hf

private def point (c : D k) (hc : c = 0 ∨ c = 1) : R (k := k) →+* F (k := k) :=
  (evalRingHom 0).comp (branch c hc)

private lemma branch_inc (c : D k) (hc : c = 0 ∨ c = 1) (f : A k) :
    branch c hc (inc f) = C (specializeCoeff c f) := by
  change specializeRaw c (C f) = _
  simp [specializeRaw]

private lemma branch_z (c : D k) (hc : c = 0 ∨ c = 1) :
    branch c hc z = X := by
  change specializeRaw c X = _
  simp [specializeRaw]

private lemma point_inc (c : D k) (hc : c = 0 ∨ c = 1) (f : A k) :
    point c hc (inc f) = (f.map residue).eval (residue c) := by
  change eval 0 (branch c hc (inc f)) = _
  rw [branch_inc, eval_C, eval_map, eval₂_at_apply]
  rfl

private lemma point_x (c : D k) (hc : c = 0 ∨ c = 1) : point c hc x = residue c := by
  rw [x, point_inc, Polynomial.map_X, eval_X]

/-- Every element becomes a polynomial in the first variable after multiplication
by a suitable power of the uniformizer. -/
private lemma clear_powers (r : R (k := k)) :
    ∃ (n : ℕ) (f : A k), uniformizer ^ n * r = inc f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, f, hf⟩ := hp
    obtain ⟨n, g, hg⟩ := hq
    refine ⟨m + n, a ^ n * f + a ^ m * g, ?_⟩
    change uniformizer ^ (m + n) * proj (p + q) = _
    change uniformizer ^ m * proj p = _ at hf
    change uniformizer ^ n * proj q = _ at hg
    rw [map_add, mul_add, pow_add, map_add, map_mul, map_mul, map_pow, map_pow,
      ← hf, ← hg]
    change _ = uniformizer ^ n * _ + uniformizer ^ m * _
    ring
  | monomial n f =>
    refine ⟨n, f * b ^ n, ?_⟩
    have e : uniformizer (k := k) * z = inc b := by simpa [b, x] using eqn (k := k)
    change uniformizer ^ n * proj (monomial n f) = _
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    change uniformizer ^ n * (inc f * z ^ n) = inc f * inc b ^ n
    rw [← e, mul_pow]
    ring

private abbrev branchIdeal (c : D k) (hc : c = 0 ∨ c = 1) : Ideal (R (k := k)) :=
  RingHom.ker (branch c hc)

private abbrev pointIdeal (c : D k) (hc : c = 0 ∨ c = 1) : Ideal (R (k := k)) :=
  RingHom.ker (point c hc)

private lemma specializeCoeff_ker (c : D k) :
    RingHom.ker (specializeCoeff c) = Ideal.span {a (k := k), X - C c} := by
  have hker : RingHom.ker (specializeCoeff c) =
      Ideal.comap (evalRingHom c) (IsLocalRing.maximalIdeal (D k)) := by
    ext f
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hker]
  rw [PowerSeries.maximalIdeal_eq_span_X]
  have hm : Ideal.map (evalRingHom c) (Ideal.span {a (k := k)}) = Ideal.span {t (k := k)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [a]
  rw [← hm, Ideal.comap_map_of_surjective _ (eval_surjective c),
    ← RingHom.ker_eq_comap_bot, ker_evalRingHom, ← Ideal.span_insert]

private lemma branchIdeal_eq (c : D k) (hc : c = 0 ∨ c = 1) :
    branchIdeal c hc = Ideal.span {uniformizer (k := k), x - inc (C c)} := by
  rw [← Ideal.map_comap_of_surjective (proj (k := k)) Ideal.Quotient.mk_surjective
    (branchIdeal c hc)]
  change Ideal.map (proj (k := k)) (RingHom.ker (mapRingHom (specializeCoeff c))) = _
  rw [ker_mapRingHom, specializeCoeff_ker, Ideal.map_span, Ideal.map_span]
  congr 1
  simp [inc, x, uniformizer, Set.image_insert_eq, Set.image_singleton]

private lemma branch_surjective (c : D k) (hc : c = 0 ∨ c = 1) :
    Function.Surjective (branch c hc) := by
  intro f
  have hs : Function.Surjective (specializeCoeff c) :=
    Ideal.Quotient.mk_surjective.comp (eval_surjective c)
  obtain ⟨g, hg⟩ := Polynomial.map_surjective _ hs f
  exact ⟨proj g, hg⟩

private lemma pointIdeal_eq (c : D k) (hc : c = 0 ∨ c = 1) :
    pointIdeal c hc = Ideal.span {z (k := k)} ⊔ branchIdeal c hc := by
  change Ideal.comap (branch c hc) (RingHom.ker (evalRingHom 0)) = _
  rw [ker_evalRingHom, C_0, sub_zero]
  have hm : Ideal.map (branch c hc) (Ideal.span {z (k := k)}) = Ideal.span {X} := by
    rw [Ideal.map_span, Set.image_singleton, branch_z]
  rw [← hm, Ideal.comap_map_of_surjective _ (branch_surjective c hc),
    ← RingHom.ker_eq_comap_bot]

private lemma t_ne_zero : uniformizer (k := k) ≠ 0 := by
  let f : B k →+* D k := (evalRingHom 0).comp (evalRingHom 0)
  have he : f (relation (k := k)) = 0 := by simp [f, relation, b]
  let g : R (k := k) →+* D k :=
    Ideal.Quotient.lift _ f fun _ h =>
      (show I (k := k) ≤ RingHom.ker f from (Ideal.span_singleton_le_iff_mem _).mpr he) h
  intro h
  have hh : g (uniformizer (k := k)) = g 0 := congrArg g h
  change f (C a) = g 0 at hh
  simp [f, a] at hh

set_option maxHeartbeats 600000 in
private lemma point_height (c : D k) (hc : c = 0 ∨ c = 1) :
    (pointIdeal c hc).height = 2 := by
  classical
  let J := branchIdeal c hc
  let P := pointIdeal c hc
  have hJ : J.IsPrime := RingHom.ker_isPrime _
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hJ' : J = Ideal.span {uniformizer (k := k), x - inc (C c)} := branchIdeal_eq c hc
  have hP' : P = Ideal.span {z (k := k)} ⊔ J := pointIdeal_eq c hc
  have htJ : uniformizer (k := k) ∈ J := hJ'.symm ▸ Ideal.subset_span (by simp)
  have hzP : z (k := k) ∈ P := by
    rw [hP']
    exact (le_sup_left : Ideal.span {z (k := k)} ≤ _) (Ideal.mem_span_singleton_self _)
  have hJP : J ≤ P := hP'.symm ▸ le_sup_right
  have hlt : J < P := lt_of_le_not_ge hJP fun h =>
    Polynomial.X_ne_zero ((branch_z c hc).symm.trans (h hzP))
  apply le_antisymm
  · let s : Finset (R (k := k)) := {uniformizer, z}
    have hspan : P ∈ (Ideal.span (↑s : Set (R (k := k)))).minimalPrimes := by
      simp only [s, Finset.coe_insert, Finset.coe_singleton]
      refine ⟨⟨hP, Ideal.span_le.mpr ?_⟩, ?_⟩
      · exact Set.insert_subset_iff.mpr ⟨hJP htJ, Set.singleton_subset_iff.mpr hzP⟩
      · intro L ⟨hL, hspan⟩ hLP
        have htL : uniformizer (k := k) ∈ L := hspan (Ideal.subset_span (by simp))
        have hzL : z (k := k) ∈ L := hspan (Ideal.subset_span (by simp))
        have hprod : x * (x - 1) ∈ L := eqn (k := k) ▸ L.mul_mem_right z htL
        have hy : x - inc (C c) ∈ L := by
          rcases hc with rfl | rfl <;> rcases hL.mem_or_mem hprod with hx | hx
          · simpa only [C_0, map_zero, sub_zero] using hx
          · have hh : point (0 : D k) (Or.inl rfl) (x - 1) = 0 := hLP hx
            rw [map_sub, point_x, map_zero, map_one, zero_sub, neg_eq_zero] at hh
            exact (one_ne_zero hh).elim
          · have hh : point (1 : D k) (Or.inr rfl) x = 0 := hLP hx
            rw [point_x, map_one] at hh
            exact (one_ne_zero hh).elim
          · simpa only [C_1, map_one] using hx
        rw [hP', hJ']
        exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hzL)
          (Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨htL, Set.singleton_subset_iff.mpr hy⟩))
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hspan).trans
      (ENat.natCast_le_natCast.mpr ((Finset.card_insert_le _ _).trans (by simp)))
  · have hbot : (⊥ : Ideal (R (k := k))) < J :=
      bot_lt_iff_ne_bot.mpr fun h => t_ne_zero (Ideal.mem_bot.mp (h ▸ htJ))
    have hj := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    rw [Ideal.height_bot, zero_add] at hj
    exact (add_le_add_left hj 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

private lemma common_prime_eq_bot {p : Ideal (R (k := k))} (hp : p.IsPrime)
    (h0 : p ≤ pointIdeal (0 : D k) (Or.inl rfl)) (h1 : p ≤ pointIdeal (1 : D k) (Or.inr rfl)) :
    p = ⊥ := by
  have ht : uniformizer (k := k) ∉ p := by
    intro ht
    have hprod : x * (x - 1) ∈ p := eqn (k := k) ▸ p.mul_mem_right z ht
    rcases hp.mem_or_mem hprod with hx | hx
    · have h : point (1 : D k) (Or.inr rfl) x = 0 := h1 hx
      rw [point_x, map_one] at h
      exact one_ne_zero h
    · have h : point (0 : D k) (Or.inl rfl) (x - 1) = 0 := h0 hx
      rw [map_sub, point_x, map_zero, map_one, zero_sub, neg_eq_zero] at h
      exact one_ne_zero h
  have hJ : Ideal.comap (inc (k := k)) p = ⊥ := by
    by_contra hn
    have hprime : (Ideal.comap (inc (k := k)) p).IsPrime := hp.comap _
    apply ht (contains_uniformizer hprime hn ?_ ?_)
    · intro f hf
      have h : point (0 : D k) (Or.inl rfl) (inc f) = 0 := h0 hf
      simpa only [point_inc, map_zero] using h
    · intro f hf
      have h : point (1 : D k) (Or.inr rfl) (inc f) = 0 := h1 hf
      simpa only [point_inc, map_one] using h
  refine le_antisymm (fun r hr => Ideal.mem_bot.mpr ?_) bot_le
  obtain ⟨n, f, he⟩ := clear_powers r
  have hm : f ∈ Ideal.comap (inc (k := k)) p := by
    change inc f ∈ p
    rw [← he]
    exact p.mul_mem_left _ hr
  rw [hJ] at hm
  rw [Ideal.mem_bot.mp hm, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ t_ne_zero)

private lemma counterexample :
    ∃ (P Q : Ideal (R (k := k))), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
      P.height = 2 ∧ Q.height = 2 ∧
      ∀ p : Ideal (R (k := k)), p.IsPrime → p ≤ P ⊓ Q → p = ⊥ := by
  let P := pointIdeal (0 : D k) (Or.inl rfl)
  let Q := pointIdeal (1 : D k) (Or.inr rfl)
  have different : P ≠ Q := by
    intro he
    have hm : x (k := k) ∈ P := by
      change point (0 : D k) (Or.inl rfl) x = 0
      rw [point_x, map_zero]
    have hn : x (k := k) ∈ Q := he ▸ hm
    change point (1 : D k) (Or.inr rfl) x = 0 at hn
    rw [point_x, map_one] at hn
    exact one_ne_zero hn
  exact ⟨P, Q, RingHom.ker_isPrime _, RingHom.ker_isPrime _, different,
    point_height 0 _, point_height 1 _, fun _ hp h =>
      common_prime_eq_bot hp (le_inf_iff.mp h).1 (le_inf_iff.mp h).2⟩

private lemma refute (k : Type) [Field k] (h : type_of% @OMA.S_mo_402548.main) : False := by
  obtain ⟨P, Q, hP, hQ, hne, hPh, hQh, hcommon⟩ := counterexample (k := k)
  obtain ⟨p, hp, hpne, hpPQ⟩ := h (R (k := k)) P Q hP hQ hne hPh hQh
  exact hpne (hcommon p hp hpPQ)

end
end McAdam

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402548.main) := McAdam.refute ℚ
