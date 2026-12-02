import OMAStatements.S_mo_87915

namespace OMA.Mo87915

open Finset

private def Good (n i : ℕ) : Prop :=
  i.Coprime n ∧ (i + 1).Coprime n ∧ (i + 2).Coprime n

private instance (n i : ℕ) : Decidable (Good n i) := by
  unfold Good
  infer_instance

private def residues (n : ℕ) : Finset ℕ := (range n).filter (Good n)

private lemma mem_residues {n i : ℕ} : i ∈ residues n ↔ i < n ∧ Good n i := by
  simp [residues]

-- The coprimality condition depends only on the residue class.
-- adapted from `coprime_mod` in oeis-a091258.lean
private lemma good_modEq {n i j : ℕ} (h : i ≡ j [MOD n]) : Good n i ↔ Good n j := by
  unfold Good
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [h.gcd_eq, (h.add_right 1).gcd_eq, (h.add_right 2).gcd_eq]

private lemma good_mul {a b i : ℕ} : Good (a * b) i ↔ Good a i ∧ Good b i := by
  simp only [Good, Nat.coprime_mul_iff_right]
  tauto

-- Reduction to the two factors gives a bijection for coprime moduli.
-- adapted from `card_roots_mod_prod` in oeis-a374613.lean
private lemma card_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (residues (a * b)).card = (residues a).card * (residues b).card := by
  rw [← card_product]
  refine card_bij (fun i _ => (i % a, i % b)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hai, hbi⟩ := good_mul.mp (mem_residues.mp hi).2
    exact mem_product.mpr
      ⟨mem_residues.mpr ⟨Nat.mod_lt i ha, (good_modEq (Nat.mod_modEq i a)).mpr hai⟩,
       mem_residues.mpr ⟨Nat.mod_lt i hb, (good_modEq (Nat.mod_modEq i b)).mpr hbi⟩⟩
  · intro i hi j hj hij
    have hmod : i ≡ j [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hab).mp (Prod.ext_iff.mp hij)
    exact hmod.eq_of_lt_of_lt (mem_residues.mp hi).1 (mem_residues.mp hj).1
  · rintro ⟨i, j⟩ hij
    obtain ⟨⟨hi, hgi⟩, ⟨hj, hgj⟩⟩ := by
      simpa only [mem_product, mem_residues] using hij
    let r := Nat.chineseRemainder hab i j
    refine ⟨r.val, mem_residues.mpr ⟨Nat.chineseRemainder_lt_mul hab i j ha.ne' hb.ne',
      good_mul.mpr ⟨(good_modEq r.property.1).mpr hgi, (good_modEq r.property.2).mpr hgj⟩⟩,
      Prod.ext ((show r.val % a = i % a from r.property.1).trans (Nat.mod_eq_of_lt hi))
        ((show r.val % b = j % b from r.property.2).trans (Nat.mod_eq_of_lt hj))⟩

-- The three forbidden representatives are 0, p - 1, and p - 2.
private lemma card_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (residues p).card = p - 3 := by
  have heq : residues p = Ico 1 (p - 2) := by
    ext i
    rw [mem_residues, mem_Ico]
    have coprime_iff (j : ℕ) : j.Coprime p ↔ ¬ p ∣ j :=
      Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    simp only [Good, coprime_iff]
    constructor
    · rintro ⟨hi, h0, h1, h2⟩
      have hz : i ≠ 0 := fun he => h0 (he ▸ dvd_zero p)
      have ho : i + 1 ≠ p := fun he => h1 (he ▸ dvd_rfl)
      have ht : i + 2 ≠ p := fun he => h2 (he ▸ dvd_rfl)
      omega
    · rintro ⟨hi, hi'⟩
      exact ⟨by omega, Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  rw [heq, Nat.card_Ico]
  omega

-- Each allowed residue modulo p has p^k lifts modulo p^(k+1).
private lemma card_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (residues (p ^ (k + 1))).card = (residues p).card * p ^ k := by
  have hp0 := hp.pos
  calc
    (residues (p ^ (k + 1))).card = ((residues p) ×ˢ range (p ^ k)).card := ?_
    _ = (residues p).card * p ^ k := by rw [card_product, card_range]
  refine Eq.symm (card_bij (fun (x : ℕ × ℕ) _ => x.1 + p * x.2) ?_ ?_ ?_)
  · rintro ⟨i, j⟩ hij
    obtain ⟨⟨hi, hgi⟩, hj⟩ : (i < p ∧ Good p i) ∧ j < p ^ k := by
      simpa only [mem_product, mem_residues, mem_range] using hij
    refine mem_residues.mpr ⟨?_, ?_⟩
    · rw [pow_succ']
      calc
        i + p * j < p * (j + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ p * p ^ k := Nat.mul_le_mul_left _ (by omega)
    · simp only [Good, Nat.coprime_pow_right_iff (Nat.succ_pos k)]
      change Good p (i + p * j)
      apply (good_modEq (n := p) (j := i) ?_).mpr hgi
      simp [Nat.ModEq]
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' he
    have hi := (mem_residues.mp (mem_product.mp hij).1).1
    have hi' := (mem_residues.mp (mem_product.mp hij').1).1
    change i + p * j = i' + p * j' at he
    have he' := congrArg (· % p) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at he'
    refine Prod.ext he' ?_
    change j = j'
    exact Nat.eq_of_mul_eq_mul_left hp0 (by omega)
  · intro i hi
    obtain ⟨hi, hgi⟩ := mem_residues.mp hi
    have hi' : i < p * p ^ k := by simpa only [pow_succ'] using hi
    refine ⟨(i % p, i / p), mem_product.mpr ⟨mem_residues.mpr ⟨Nat.mod_lt _ hp0, ?_⟩,
      mem_range.mpr (Nat.div_lt_of_lt_mul hi')⟩,
      Nat.mod_add_div _ _⟩
    apply (good_modEq (Nat.mod_modEq i p)).mpr
    simpa only [Good, Nat.coprime_pow_right_iff (Nat.succ_pos k)] using hgi

private lemma count_formula (n : ℕ) (hn : Odd n) :
    ((residues n).card : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - 3 / (p : ℚ)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hn
  | one =>
    have h : residues 1 = {0} := by
      ext i
      simp [mem_residues, Good]
    simp [h]
  | prime_pow p k hp hk =>
    have hpd : p ∣ p ^ k := dvd_pow_self _ hk.ne'
    have hpo := hn.of_dvd_nat hpd
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨j, hj⟩ := hpo
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [card_prime_pow hp k, card_prime hp hp3, Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp,
      prod_singleton, Nat.cast_mul, Nat.cast_sub hp3, Nat.cast_pow, pow_succ]
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast
    field_simp
  | coprime a b ha hb hab iha ihb =>
    rw [card_mul (by omega) (by omega) hab, Nat.cast_mul, iha (hn.of_dvd_nat (dvd_mul_right a b)),
      ihb (hn.of_dvd_nat (dvd_mul_left b a)), hab.primeFactors_mul,
      prod_union hab.disjoint_primeFactors]
    push_cast
    ring

end OMA.Mo87915

theorem OMA.solution : type_of% @OMA.S_mo_87915.main := by
  intro n hn ho
  have hn0 : n ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  have hprimes :
      (Finset.range (n + 1)).filter (fun p => p ∣ n ∧ p.Prime) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors_of_ne_zero hn0]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩,
      fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h.2), h.2, h.1⟩⟩
  rw [hprimes]
  exact OMA.Mo87915.count_formula n ho
