import OMAStatements.S_mo_284627

open OMA.S_mo_284627

namespace OMA.P284627

theorem nat_prod (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hsub : n.primeFactors ⊆ S) :
    ∏ p ∈ S, padicNorm p (n : ℚ) = (n : ℚ)⁻¹ := by
  have h1 : ∀ p ∈ S, padicNorm p (n : ℚ) = ((p : ℚ) ^ (n.factorization p))⁻¹ := by
    intro p hp
    haveI := Fact.mk (hS p hp)
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), padicValRat.of_nat,
      ← Nat.factorization_def n (hS p hp), zpow_neg, zpow_natCast]
  rw [Finset.prod_congr rfl h1, Finset.prod_inv_distrib]
  congr 1
  have h2 : ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) = ∏ p ∈ S, (p : ℚ) ^ (n.factorization p) := by
    apply Finset.prod_subset hsub
    intro p _ hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    rw [hp, pow_zero]
  rw [← h2]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  push_cast
  rfl

theorem abs_eq (x : ℚ) : |x| = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
  rw [Rat.abs_def, Rat.divInt_eq_div]
  push_cast
  simp [Nat.cast_natAbs]

theorem padic_eq (p : ℕ) [Fact p.Prime] (x : ℚ) :
    padicNorm p x = padicNorm p (x.num.natAbs : ℚ) / padicNorm p (x.den : ℚ) := by
  rw [← padicNorm.div, ← abs_eq]
  rcases abs_choice x with h | h <;> rw [h]
  rw [padicNorm.neg]

theorem prod_formula (x : ℚ) (hx : x ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hsub : (x.num.natAbs * x.den).primeFactors ⊆ S) : |x| * ∏ p ∈ S, padicNorm p x = 1 := by
  have hN : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
  have hD : x.den ≠ 0 := x.den_ne_zero
  have hpx : ∀ p ∈ S, padicNorm p x = padicNorm p (x.num.natAbs : ℚ) / padicNorm p (x.den : ℚ) := by
    intro p hp
    haveI := Fact.mk (hS p hp)
    exact padic_eq p x
  rw [Finset.prod_congr rfl hpx, Finset.prod_div_distrib,
    nat_prod _ hN S hS (subset_trans (Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero hN hD)) hsub),
    nat_prod _ hD S hS (subset_trans (Nat.primeFactors_mono (dvd_mul_left _ _) (mul_ne_zero hN hD)) hsub),
    abs_eq]
  have hN' : (x.num.natAbs : ℚ) ≠ 0 := by exact_mod_cast hN
  have hD' : (x.den : ℚ) ≠ 0 := by exact_mod_cast hD
  field_simp

theorem part2 (x : ℚ) (p : ℕ) (hp : p.Prime) (h : ¬ p ∣ x.num.natAbs * x.den) : padicNorm p x = 1 := by
  haveI := Fact.mk hp
  rw [padic_eq, (padicNorm.nat_eq_one_iff _).2 (fun h' => h (dvd_mul_of_dvd_left h' _)),
    (padicNorm.nat_eq_one_iff _).2 (fun h' => h (dvd_mul_of_dvd_right h' _)), div_one]

theorem part3 (a b : ℤ) (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime) :
    max (padicNorm p a) (padicNorm p b) = 1 := by
  haveI := Fact.mk hp
  have hnot : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
    rintro ⟨ha, hb⟩
    obtain ⟨u, v, huv⟩ := hab
    have h1 : (p : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)
    have h2 : p ∣ 1 := by exact_mod_cast h1
    exact hp.ne_one (Nat.dvd_one.mp h2)
  have hpa := padicNorm.of_int (p := p) a
  have hpb := padicNorm.of_int (p := p) b
  by_cases ha : (p : ℤ) ∣ a
  · have hb : ¬ (p : ℤ) ∣ b := fun hb => hnot ⟨ha, hb⟩
    rw [(padicNorm.int_eq_one_iff b).2 hb]
    exact max_eq_right hpa
  · rw [(padicNorm.int_eq_one_iff a).2 ha]
    exact max_eq_left hpb

theorem part1 (x : ℚ) (hx : x ≠ 0) : |x| * ∏ p ∈ (x.num.natAbs * x.den).primeFactors, padicNorm p x = 1 :=
  prod_formula x hx _ (fun p hp => (Nat.mem_primeFactors.1 hp).1) subset_rfl

theorem part4 (a b : ℤ) (hab : IsCoprime a b) (t : ℚ) (ht : t ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hsub : (t.num.natAbs * t.den).primeFactors ⊆ S) :
    max |t * a| |t * b| * ∏ p ∈ S, max (padicNorm p (t * a)) (padicNorm p (t * b)) =
      max |(a : ℚ)| |(b : ℚ)| := by
  have hloc : ∀ p ∈ S, max (padicNorm p (t * a)) (padicNorm p (t * b)) = padicNorm p t := by
    intro p hp
    haveI := Fact.mk (hS p hp)
    rw [padicNorm.mul, padicNorm.mul, ← mul_max_of_nonneg _ _ (padicNorm.nonneg t), part3 a b hab p (hS p hp),
      mul_one]
  rw [Finset.prod_congr rfl hloc, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg t)]
  have := prod_formula t ht S hS hsub
  calc |t| * max |(a : ℚ)| |(b : ℚ)| * ∏ p ∈ S, padicNorm p t
      = max |(a : ℚ)| |(b : ℚ)| * (|t| * ∏ p ∈ S, padicNorm p t) := by ring
    _ = max |(a : ℚ)| |(b : ℚ)| := by rw [this, mul_one]

end OMA.P284627

theorem OMA.solution : type_of% @OMA.S_mo_284627.main :=
  ⟨OMA.P284627.part1, OMA.P284627.part2, OMA.P284627.part3, OMA.P284627.part4⟩
