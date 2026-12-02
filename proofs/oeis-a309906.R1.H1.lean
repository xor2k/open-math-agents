import OMAReductions.R_oeis_a309906_R1
import Mathlib

/-!
Choose a progression on which each prime up to `n + 1` has the prescribed valuation
in `x^n - 1`. Divide each cyclotomic factor by its contribution at those primes.
-/

namespace OMA.OeisA309906

open Finset Polynomial
open OMA.S_oeis_a309906 (fixedPart)

private def smallPrimes (n : ℕ) : Finset ℕ :=
  (Icc 2 (n + 1)).filter Nat.Prime

private def fixedExponent (n q : ℕ) : ℕ :=
  if q = 2 then
    if n % 2 = 1 then 1 else n.factorization 2 + 2
  else
    if (q - 1) ∣ n then n.factorization q + 1 else 0

private lemma mem_smallPrimes {n q : ℕ} (hq : q.Prime) :
    q ∈ smallPrimes n ↔ q ≤ n + 1 := by
  simp [smallPrimes, hq, hq.two_le]

private lemma prime_of_mem_smallPrimes {n q : ℕ} (hq : q ∈ smallPrimes n) :
    q.Prime :=
  (mem_filter.mp hq).2

private lemma fixedPart_eq_prod {n : ℕ} (hn : 0 < n) :
    fixedPart n = ∏ q ∈ smallPrimes n, q ^ fixedExponent n q := by
  have h2 : 2 ∈ smallPrimes n := (mem_smallPrimes Nat.prime_two).2 (by omega)
  rw [← prod_erase_mul _ _ h2, mul_comm, fixedPart]
  have hodd {q : ℕ} (hq : q ∈ (smallPrimes n).erase 2) :
      2 ∣ q - 1 := by
    have hprime := prime_of_mem_smallPrimes (mem_erase.mp hq).2
    have h := hprime.eq_two_or_odd.resolve_left (mem_erase.mp hq).1
    omega
  by_cases hnodd : n % 2 = 1
  · have hprod : ∏ q ∈ (smallPrimes n).erase 2, q ^ fixedExponent n q = 1 := by
      apply prod_eq_one
      intro q hq
      have hndvd : ¬ (q - 1) ∣ n :=
        fun h => (Nat.odd_iff.mpr hnodd).not_two_dvd_nat ((hodd hq).trans h)
      simp [fixedExponent, (mem_erase.mp hq).1, hndvd]
    rw [hprod]
    simp [hnodd, fixedExponent]
  · have hset :
        ((smallPrimes n).erase 2).filter (fun q => (q - 1) ∣ n) =
          (Icc 3 (n + 1)).filter (fun q => q.Prime ∧ (q - 1) ∣ n) := by
      ext q
      simp only [mem_filter, mem_erase, smallPrimes, mem_Icc]
      constructor
      · rintro ⟨⟨hne, ⟨hlo, hhi⟩, hp⟩, hd⟩
        exact ⟨⟨by omega, hhi⟩, hp, hd⟩
      · rintro ⟨⟨hlo, hhi⟩, hp, hd⟩
        exact ⟨⟨by omega, ⟨by omega, hhi⟩, hp⟩, hd⟩
    rw [if_neg hnodd, show fixedExponent n 2 = n.factorization 2 + 2 by
      simp [fixedExponent, hnodd]]
    congr 1
    rw [← hset, prod_filter]
    apply prod_congr rfl
    intro q hq
    by_cases h : (q - 1) ∣ n <;> simp [fixedExponent, (mem_erase.mp hq).1, h]

private lemma factorization_prime_powers {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (k : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ k p).factorization q = if q ∈ S then k q else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)]
  calc
    _ = ∑ p ∈ S, if p = q then k p else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [(hS p hp).factorization_pow, Finsupp.single_apply]
    _ = _ := by simp

private lemma pow_sub_one_ne_zero {x n : ℕ} (hx : 1 < x) (hn : 0 < n) :
    x ^ n - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hn.ne')

private lemma dvd_pow_sub_one_iff {x m n : ℕ} (hx : 0 < x) :
    m ∣ x ^ n - 1 ↔ (x : ZMod m) ^ n = 1 := by
  rw [← (Nat.modEq_iff_dvd' (Nat.one_le_pow n x hx)),
    ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

private lemma exists_totient_order {m : ℕ} (hm : 1 < m) [IsCyclic (ZMod m)ˣ] :
    ∃ r : ℕ, 1 < r ∧ r.Coprime m ∧ ∀ n : ℕ, m ∣ r ^ n - 1 ↔ m.totient ∣ n := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod m)ˣ)
  let r := (u : ZMod m).val + m
  have hr : 1 < r := by dsimp [r]; omega
  have hcast : (r : ZMod m) = (u : ZMod m) := by simp [r]
  refine ⟨r, hr, (ZMod.isUnit_iff_coprime _ _).mp (hcast.symm ▸ u.isUnit), fun n => ?_⟩
  rw [dvd_pow_sub_one_iff (by omega : 0 < r), hcast, ← Units.val_pow_eq_pow_val,
    ← Units.val_one, ← Units.ext_iff, ← orderOf_dvd_iff_pow_eq_one,
    hu, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private lemma valuation_eq_of_exact_power {q v k : ℕ} (hq : q.Prime) (hv : v ≠ 0)
    (h : q ^ k ∣ v) (h' : ¬ q ^ (k + 1) ∣ v) :
    v.factorization q = k := by
  rw [hq.pow_dvd_iff_le_factorization hv] at h h'
  omega

private lemma exists_residue_two {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, 1 < r ∧ ¬ 2 ∣ r ∧ (r ^ n - 1).factorization 2 = fixedExponent n 2 := by
  refine ⟨3, by decide, by decide, ?_⟩
  by_cases ho : n % 2 = 1
  · have hnodd := Nat.odd_iff.mpr ho
    obtain ⟨j, hj⟩ := hnodd
    have h4 : (3 : ZMod 4) ^ n = 3 := by
      rw [hj, pow_add, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul, pow_one]
    have h2 : (3 : ZMod 2) ^ n = 1 := by rw [show (3 : ZMod 2) = 1 by decide, one_pow]
    simp only [fixedExponent, if_pos ho]
    apply valuation_eq_of_exact_power Nat.prime_two (pow_sub_one_ne_zero (by decide) hn)
    · exact (dvd_pow_sub_one_iff (by decide : 0 < (3 : ℕ))).mpr h2
    · intro hd
      have h := (dvd_pow_sub_one_iff (by decide : 0 < (3 : ℕ))).mp hd
      exact (by decide : (3 : ZMod 4) ≠ 1) (h4.symm.trans h)
  · have he : Even n := Nat.even_iff.mpr (by omega)
    have h := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) hn.ne' he
    have h4 : padicValNat 2 (3 + 1) = 2 := padicValNat.prime_pow (p := 2) 2
    have h2 : padicValNat 2 (3 - 1) = 1 := padicValNat.prime_pow (p := 2) 1
    rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def n Nat.prime_two,
      h4, h2] at h
    simp [fixedExponent, ho]
    omega

private lemma exists_residue_odd_prime {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hq2 : q ≠ 2) :
    ∃ r : ℕ, 1 < r ∧ ¬ q ∣ r ∧ (r ^ n - 1).factorization q = fixedExponent n q := by
  let k := fixedExponent n q
  have := ZMod.isCyclic_units_of_prime_pow q hq hq2 (k + 1)
  obtain ⟨r, hr, hcop, horder⟩ := exists_totient_order
    (m := q ^ (k + 1)) (one_lt_pow₀ hq.one_lt (by omega))
  have hqD : q ∣ q ^ (k + 1) := dvd_pow_self q (by omega)
  have hqr : ¬ q ∣ r :=
    hq.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hqD).symm
  refine ⟨r, hr, hqr, valuation_eq_of_exact_power hq (pow_sub_one_ne_zero hr hn) ?_ ?_⟩
  · by_cases hd : (q - 1) ∣ n
    · have hk : k = n.factorization q + 1 := by simp [k, fixedExponent, hq2, hd]
      have hcop' : r.Coprime (q ^ k) :=
        hcop.coprime_dvd_right (pow_dvd_pow q (by omega))
      have ht : (q ^ k).totient ∣ n := by
        rw [hk, Nat.totient_prime_pow_succ hq]
        have hq1 := hq.one_lt
        have hqpred : ¬ q ∣ q - 1 :=
          fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) h)) (by omega)
        exact ((hq.coprime_iff_not_dvd.mpr hqpred).pow_left _).mul_dvd_of_dvd_of_dvd
          ((hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl) hd
      obtain ⟨j, hj⟩ := ht
      apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < r))).mp
      have hpow : r ^ n = (r ^ (q ^ k).totient) ^ j := by rw [← pow_mul, ← hj]
      rw [hpow]
      simpa using ((Nat.ModEq.pow_totient hcop').pow j).symm
    · have hk : k = 0 := by simp [k, fixedExponent, hq2, hd]
      change q ^ k ∣ r ^ n - 1
      simp [hk]
  · change ¬ q ^ (k + 1) ∣ r ^ n - 1
    rw [horder, Nat.totient_prime_pow_succ hq]
    intro h
    have hd := (dvd_mul_left (q - 1) (q ^ k)).trans h
    have hk : k = n.factorization q + 1 := by simp [k, fixedExponent, hq2, hd]
    have hpow := (dvd_mul_right (q ^ k) (q - 1)).trans h
    have hle := (hq.pow_dvd_iff_le_factorization hn.ne').mp hpow
    omega

private lemma exists_progression {n : ℕ} (hn : 0 < n) :
    ∃ a M : ℕ, 1 < a ∧ 0 < M ∧ fixedPart n ∣ M ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ smallPrimes n)) ∧
      ∀ t q : ℕ, q ∈ smallPrimes n →
        ¬ q ∣ a + M * t ∧
        ((a + M * t) ^ n - 1).factorization q = fixedExponent n q := by
  classical
  let modulus : ℕ → ℕ := fun q => q ^ (fixedExponent n q + 1)
  let M := ∏ q ∈ smallPrimes n, modulus q
  have hmodulus : ∀ q ∈ smallPrimes n, 0 < modulus q :=
    fun _ hq => pow_pos (prime_of_mem_smallPrimes hq).pos _
  have hM : 0 < M := prod_pos hmodulus
  have hex : ∀ q : ℕ, ∃ r : ℕ, q ∈ smallPrimes n →
      1 < r ∧ ¬ q ∣ r ∧ (r ^ n - 1).factorization q = fixedExponent n q := by
    intro q
    by_cases hq : q ∈ smallPrimes n
    · by_cases hq2 : q = 2
      · subst q
        obtain ⟨r, hr⟩ := exists_residue_two hn
        exact ⟨r, fun _ => hr⟩
      · obtain ⟨r, hr⟩ := exists_residue_odd_prime hn (prime_of_mem_smallPrimes hq) hq2
        exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose r hr using hex
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r modulus (smallPrimes n)
    (fun q hq => (hmodulus q hq).ne') (by
      intro q hq p hp hne
      exact Nat.coprime_pow_primes _ _ (prime_of_mem_smallPrimes hq)
        (prime_of_mem_smallPrimes hp) hne)
  let a := b + M * 2
  have ha : 1 < a := by dsimp [a]; omega
  refine ⟨a, M, ha, hM, ?_, ?_, ?_⟩
  · rw [fixedPart_eq_prod hn]
    exact prod_dvd_prod_of_dvd _ _ fun q _ => pow_dvd_pow q (Nat.le_succ _)
  · intro q hq
    rw [hq.dvd_iff_one_le_factorization hM.ne',
      factorization_prime_powers (fun _ => prime_of_mem_smallPrimes) (fun q =>
        fixedExponent n q + 1)]
    by_cases h : q ∈ smallPrimes n <;> simp [h]
  · intro t q hq
    have hqP := prime_of_mem_smallPrimes hq
    have hs : modulus q ∣ M := dvd_prod_of_mem modulus hq
    have hcong : a + M * t ≡ r q [MOD modulus q] := by
      simpa only [a, add_zero] using
        ((hb q hq).add (hs.mul_right 2).modEq_zero_nat).add (hs.mul_right t).modEq_zero_nat
    obtain ⟨hr1, hrq, hre⟩ := hr q hq
    have hqD : q ∣ modulus q := dvd_pow_self q (by simp)
    refine ⟨fun h => hrq ((hcong.dvd_iff hqD).mp h), ?_⟩
    have hx : 1 < a + M * t := by omega
    have hpow := (hcong.pow n).sub (Nat.one_le_pow n _ (by omega))
      (Nat.one_le_pow n _ (by omega)) (Nat.ModEq.refl 1)
    apply valuation_eq_of_exact_power hqP (pow_sub_one_ne_zero hx hn)
    · apply (hpow.dvd_iff (pow_dvd_pow q (Nat.le_succ (fixedExponent n q)))).mpr
      exact (hqP.pow_dvd_iff_le_factorization (pow_sub_one_ne_zero hr1 hn)).mpr hre.ge
    · intro hd
      exact (hre ▸ Nat.pow_succ_factorization_not_dvd (pow_sub_one_ne_zero hr1 hn) hqP)
        ((hpow.dvd_iff (dvd_refl (modulus q))).mp hd)

private noncomputable def cyclotomicValue (d x : ℕ) : ℕ :=
  ((cyclotomic d ℤ).eval (x : ℤ)).toNat

private lemma cyclotomicValue_cast (d : ℕ) {x : ℕ} (hx : 1 < x) :
    (cyclotomicValue d x : ℤ) = (cyclotomic d ℤ).eval (x : ℤ) :=
  Int.toNat_of_nonneg (cyclotomic_pos' d (by exact_mod_cast hx)).le

private lemma cyclotomicValue_pos (d : ℕ) {x : ℕ} (hx : 1 < x) :
    0 < cyclotomicValue d x := by
  exact_mod_cast (cyclotomicValue_cast d hx).symm ▸
    (cyclotomic_pos' d (by exact_mod_cast hx) : 0 < (cyclotomic d ℤ).eval (x : ℤ))

private lemma prod_cyclotomicValue {n x : ℕ} (hn : 0 < n) (hx : 1 < x) :
    ∏ d ∈ n.divisors, cyclotomicValue d x = x ^ n - 1 := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_prod, Nat.cast_sub (Nat.one_le_pow n x (by omega : 0 < x)),
    Nat.cast_pow, Nat.cast_one]
  simp_rw [cyclotomicValue_cast _ hx]
  simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] using
    congrArg (fun p : ℤ[X] => p.eval (x : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)

private lemma exists_normalized_poly (p : ℤ[X]) {a M c : ℕ}
    (hM : c ∣ M) (heval : (c : ℤ) ∣ p.eval (a : ℤ)) :
    ∃ f : ℤ[X], C (c : ℤ) * f = p.comp (C (M : ℤ) * X + C (a : ℤ)) := by
  let L : ℤ[X] := C (M : ℤ) * X + C (a : ℤ)
  obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := (a : ℤ))
  have hcomp := congrArg (fun P : ℤ[X] => P.comp L) hg
  have hlin : L - C (a : ℤ) = C (M : ℤ) * X := add_sub_cancel_right _ _
  simp only [sub_comp, C_comp, mul_comp, X_comp, hlin] at hcomp
  obtain ⟨b, hb⟩ := (Int.natCast_dvd_natCast.mpr hM : (c : ℤ) ∣ (M : ℤ))
  obtain ⟨e, he⟩ := heval
  change ∃ f : ℤ[X], C (c : ℤ) * f = p.comp L
  refine ⟨C e + C b * X * g.comp L, ?_⟩
  rw [sub_eq_iff_eq_add] at hcomp
  rw [hcomp, he, hb, C_mul, C_mul]
  ring

private lemma normalized_irreducible {a M c d : ℕ} {f : ℤ[X]}
    (hM : 0 < M) (hc : 0 < c) (hd : 0 < d)
    (hf : C (c : ℤ) * f = (cyclotomic d ℤ).comp (C (M : ℤ) * X + C (a : ℤ))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  let := invertibleOfNonzero hM'
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hf
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, map_cyclotomic,
    Polynomial.map_add, Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast] at hmap
  have hirr : Irreducible ((cyclotomic d ℚ).comp (C (M : ℚ) * X + C (a : ℚ))) := by
    simpa only [algEquivCMulXAddC_apply, ← comp_eq_aeval] using
      (cyclotomic.irreducible_rat hd).map (algEquivCMulXAddC (M : ℚ) (a : ℚ))
  exact (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc'))).mp
    (hmap.symm ▸ hirr)

private lemma normalized_leadingCoeff_pos {a M c d : ℕ} {f : ℤ[X]}
    (hM : 0 < M) (hc : 0 < c)
    (hf : C (c : ℤ) * f = (cyclotomic d ℤ).comp (C (M : ℤ) * X + C (a : ℤ))) :
    0 < f.leadingCoeff := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hlead := congrArg leadingCoeff hf
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by
    rw [natDegree_linear hM'.ne']; decide), (cyclotomic.monic d ℤ).leadingCoeff, one_mul,
    leadingCoeff_linear hM'.ne'] at hlead
  exact pos_of_mul_pos_right (hlead.symm ▸ pow_pos hM' _) hc'.le

private lemma normalized_eval {a M c d : ℕ} {f : ℤ[X]} (hc : 0 < c)
    (hf : C (c : ℤ) * f = (cyclotomic d ℤ).comp (C (M : ℤ) * X + C (a : ℤ)))
    {t : ℕ} (hx : 1 < a + M * t) :
    0 < f.eval (t : ℤ) ∧ cyclotomicValue d (a + M * t) = c * (f.eval (t : ℤ)).toNat := by
  have h := congrArg (fun p : ℤ[X] => p.eval (t : ℤ)) hf
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X] at h
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.add_comm (M * t) a,
    ← cyclotomicValue_cast _ hx] at h
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hx' : (0 : ℤ) < cyclotomicValue d (a + M * t) := by
    exact_mod_cast cyclotomicValue_pos d hx
  have hpos := pos_of_mul_pos_right (h.symm ▸ hx') hc'.le
  refine ⟨hpos, Int.ofNat_inj.mp ?_⟩
  rw [Nat.cast_mul, Int.toNat_of_nonneg hpos.le, h]

private lemma cyclotomic_root_of_dvd {q d x : ℕ} (hx : 1 < x)
    (hd : q ∣ cyclotomicValue d x) :
    (cyclotomic d (ZMod q)).IsRoot (x : ZMod q) := by
  have h : (q : ℤ) ∣ (cyclotomic d ℤ).eval (x : ℤ) := by
    rw [← cyclotomicValue_cast d hx, Int.natCast_dvd_natCast]
    exact hd
  rw [IsRoot.def, ← map_cyclotomic d (Int.castRingHom (ZMod q)), eval_map]
  have hz : (Int.castRingHom (ZMod q)) ((cyclotomic d ℤ).eval (x : ℤ)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [← eval₂_at_apply] at hz
  simpa only [Int.coe_castRingHom, Int.cast_natCast] using hz

private lemma eq_of_dvd_cyclotomicValues {n q d e x : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ n) (hdn : d ∣ n) (hen : e ∣ n) (hx : 1 < x)
    (hd : q ∣ cyclotomicValue d x) (he : q ∣ cyclotomicValue e x) : d = e := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (d : ZMod q) := ⟨fun h => hqn (((ZMod.natCast_eq_zero_iff d q).mp h).trans hdn)⟩
  have : NeZero (e : ZMod q) := ⟨fun h => hqn (((ZMod.natCast_eq_zero_iff e q).mp h).trans hen)⟩
  exact (isRoot_cyclotomic_iff.mp (cyclotomic_root_of_dvd hx hd)).unique
    (isRoot_cyclotomic_iff.mp (cyclotomic_root_of_dvd hx he))

private lemma exists_parameter_avoiding_large_prime {n q a M : ℕ} (hn : 0 < n)
    (hq : q.Prime) (hqn : n + 1 < q) (hqM : ¬ q ∣ M) (ha : 1 < a) :
    ∃ t : ℕ, ¬ q ∣ a + M * t ∧ ¬ q ∣ (a + M * t) ^ n - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr, hcop, horder⟩ := exists_totient_order hq.one_lt
  have hr0 : (r : ZMod q) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff r q).not.mpr (hq.coprime_iff_not_dvd.mp hcop.symm)
  have hrn : (r : ZMod q) ^ n ≠ 1 := by
    intro h
    have hd := (horder n).mp ((dvd_pow_sub_one_iff (by omega : 0 < r)).mpr h)
    rw [Nat.totient_prime hq] at hd
    have := Nat.le_of_dvd hn hd
    omega
  have hM0 : (M : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff M q).not.mpr hqM
  let z : ZMod q := ((r : ZMod q) - (a : ZMod q)) / (M : ZMod q)
  have hz : ((a + M * z.val : ℕ) : ZMod q) = (r : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp
    ring
  refine ⟨z.val, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, hz]
    exact hr0
  · rw [dvd_pow_sub_one_iff (by omega : 0 < a + M * z.val), hz]
    exact hrn

private theorem normalize : OMA.R_oeis_a309906_R1.H1 := by
  classical
  intro n hn
  obtain ⟨a, M, ha, hM, hfixedM, hMprimes, hprogression⟩ := exists_progression hn
  have hx (t : ℕ) : 1 < a + M * t := by omega
  have hfixed_pos : 0 < fixedPart n := by
    rw [fixedPart_eq_prod hn]
    exact prod_pos fun q hq => pow_pos (prime_of_mem_smallPrimes hq).pos _
  have hfixed_factorization (q : ℕ) :
      (fixedPart n).factorization q = if q ∈ smallPrimes n then fixedExponent n q else 0 := by
    rw [fixedPart_eq_prod hn, factorization_prime_powers (fun _ => prime_of_mem_smallPrimes)]
  let c (d : ℕ) : ℕ := ∏ q ∈ smallPrimes n, q ^ (cyclotomicValue d a).factorization q
  have hc_pos (d : ℕ) : 0 < c d :=
    prod_pos fun q hq => pow_pos (prime_of_mem_smallPrimes hq).pos _
  have hc_factorization (d q : ℕ) :
      (c d).factorization q =
        if q ∈ smallPrimes n then (cyclotomicValue d a).factorization q else 0 :=
    factorization_prime_powers (fun _ => prime_of_mem_smallPrimes) _ _
  have hc_dvd (d : ℕ) : c d ∣ cyclotomicValue d a := by
    apply (Nat.factorization_le_iff_dvd (hc_pos d).ne' (cyclotomicValue_pos d ha).ne').mp
    intro q
    rw [hc_factorization]
    split <;> simp
  have hc_prod : ∏ d ∈ n.divisors, c d = fixedPart n := by
    apply Nat.eq_of_factorization_eq' (prod_ne_zero_iff.mpr fun d _ => (hc_pos d).ne')
      hfixed_pos.ne'
    ext q
    rw [Nat.factorization_prod_apply (fun d _ => (hc_pos d).ne'), hfixed_factorization]
    by_cases hq : q ∈ smallPrimes n
    · simp only [hc_factorization, if_pos hq]
      rw [← Nat.factorization_prod_apply (fun d _ => (cyclotomicValue_pos d ha).ne'),
        prod_cyclotomicValue hn ha]
      simpa using (hprogression 0 q hq).2
    · simp [hc_factorization, hq]
  have hpoly : ∀ d : ℕ, ∃ f : ℤ[X], d ∈ n.divisors →
      C (c d : ℤ) * f = (cyclotomic d ℤ).comp (C (M : ℤ) * X + C (a : ℤ)) := by
    intro d
    by_cases hd : d ∈ n.divisors
    · have hcdM : c d ∣ M := (dvd_prod_of_mem c hd).trans (hc_prod.symm ▸ hfixedM)
      have hceval : (c d : ℤ) ∣ (cyclotomic d ℤ).eval (a : ℤ) := by
        rw [← cyclotomicValue_cast d ha, Int.natCast_dvd_natCast]
        exact hc_dvd d
      obtain ⟨f, hf⟩ := exists_normalized_poly (cyclotomic d ℤ) hcdM hceval
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose F hF using hpoly
  let v (t d : ℕ) : ℕ := ((F d).eval (t : ℤ)).toNat
  have hvalues (t d : ℕ) (hd : d ∈ n.divisors) :
      0 < (F d).eval (t : ℤ) ∧ cyclotomicValue d (a + M * t) = c d * v t d :=
    normalized_eval (hc_pos d) (hF d hd) (hx t)
  have hv_cast (t d : ℕ) (hd : d ∈ n.divisors) :
      (v t d : ℤ) = (F d).eval (t : ℤ) :=
    Int.toNat_of_nonneg (hvalues t d hd).1.le
  have hv_pos (t d : ℕ) (hd : d ∈ n.divisors) : 0 < v t d := by
    exact_mod_cast (hv_cast t d hd).symm ▸ (hvalues t d hd).1
  have hproduct (t : ℕ) :
      (a + M * t) ^ n - 1 = fixedPart n * ∏ d ∈ n.divisors, v t d := by
    rw [← prod_cyclotomicValue hn (hx t), ← hc_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun d hd => (hvalues t d hd).2
  have hno_small (t q d : ℕ) (hq : q ∈ smallPrimes n) (hd : d ∈ n.divisors) :
      ¬ q ∣ v t d := by
    have hprime := prime_of_mem_smallPrimes hq
    have he := (hprogression t q hq).2
    rw [hproduct t, Nat.factorization_mul hfixed_pos.ne'
      (prod_ne_zero_iff.mpr fun e he => (hv_pos t e he).ne'),
      Finsupp.add_apply, hfixed_factorization, if_pos hq,
      Nat.factorization_prod_apply (fun e he => (hv_pos t e he).ne')] at he
    have hle : (v t d).factorization q ≤ ∑ e ∈ n.divisors, (v t e).factorization q :=
      single_le_sum (fun e _ => Nat.zero_le ((v t e).factorization q)) hd
    intro hdvd
    have := (hprime.dvd_iff_one_le_factorization (hv_pos t d hd).ne').mp hdvd
    omega
  refine ⟨a, M, F, hM, ?_, ?_, ?_⟩
  · intro d hd
    have hd_pos := Nat.pos_of_mem_divisors hd
    exact ⟨normalized_irreducible hM (hc_pos d) hd_pos (hF d hd),
      normalized_leadingCoeff_pos hM (hc_pos d) (hF d hd)⟩
  · intro q hq
    by_cases hs : q ∈ smallPrimes n
    · refine ⟨0, (hprogression 0 q hs).1, fun d hd => ?_⟩
      rw [← hv_cast 0 d hd, Int.natCast_dvd_natCast]
      exact hno_small 0 q d hs hd
    · have hqn : n + 1 < q := by
        exact lt_of_not_ge (fun h => hs ((mem_smallPrimes hq).2 h))
      obtain ⟨t, hunit, hpow⟩ := exists_parameter_avoiding_large_prime hn hq hqn
        (fun h => hs ((hMprimes q hq).mp h)) ha
      refine ⟨t, hunit, fun d hd => ?_⟩
      rw [← hv_cast t d hd, Int.natCast_dvd_natCast]
      intro hdvd
      apply hpow
      rw [hproduct]
      exact dvd_mul_of_dvd_right (hdvd.trans (dvd_prod_of_mem (v t) hd)) _
  · intro t
    change (a + M * t) ^ n - 1 = fixedPart n * ∏ d ∈ n.divisors, v t d ∧
      (∀ d ∈ n.divisors, (fixedPart n).Coprime (v t d)) ∧
      ∀ d ∈ n.divisors, ∀ e ∈ n.divisors, d ≠ e → (v t d).Coprime (v t e)
    refine ⟨hproduct t, ?_, ?_⟩
    · intro d hd
      apply Nat.coprime_of_dvd
      intro q hq hqfixed
      exact hno_small t q d ((hMprimes q hq).mp (hqfixed.trans hfixedM)) hd
    · intro d hd e he hne
      apply Nat.coprime_of_dvd
      intro q hq hqd hqe
      have hs : q ∉ smallPrimes n := fun h => hno_small t q d h hd hqd
      have hqn : ¬ q ∣ n := fun h =>
        hs ((mem_smallPrimes hq).2 ((Nat.le_of_dvd hn h).trans (Nat.le_succ n)))
      apply hne
      have hd' : q ∣ cyclotomicValue d (a + M * t) := by
        rw [(hvalues t d hd).2]
        exact dvd_mul_of_dvd_right hqd _
      have he' : q ∣ cyclotomicValue e (a + M * t) := by
        rw [(hvalues t e he).2]
        exact dvd_mul_of_dvd_right hqe _
      exact eq_of_dvd_cyclotomicValues hq hqn (Nat.dvd_of_mem_divisors hd)
        (Nat.dvd_of_mem_divisors he) (hx t) hd' he'

end OMA.OeisA309906

theorem OMA.solution : OMA.R_oeis_a309906_R1.H1 :=
  OMA.OeisA309906.normalize
