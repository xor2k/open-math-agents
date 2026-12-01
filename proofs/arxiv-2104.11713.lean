import OMAStatements.S_arxiv_2104_11713

open OMA.S_arxiv_2104_11713
open scoped BigOperators

private lemma divisibility_of_characterWeight {n : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∀ i, 2 ≤ a i) {b₀ : ℤ} {b : Fin (n + 1) → ℤ} {u : ℤ}
    (h : CharacterWeight a b₀ b u) (i : Fin (n + 1)) : (a i : ℤ) ∣ b₀ - b i := by
  have ha₀ : a i ≠ 0 := by
    have hi := ha i
    omega
  have hroot := Complex.isPrimitiveRoot_exp (a i) ha₀
  let ζ : ℂˣ := (hroot.isUnit ha₀).unit
  have hζ : IsPrimitiveRoot ζ (a i) := hroot.isUnit_unit ha₀
  let t (j : Fin (n + 1)) : ℂˣ := if j = i then ζ else 1
  have ht_prod : (∏ j, t j) = ζ := by simp [t]
  have ht_common : ζ⁻¹ * ∏ j, t j = 1 := by rw [ht_prod, inv_mul_cancel]
  have ht_powers (j : Fin (n + 1)) : t j ^ a j = ζ⁻¹ * ∏ k, t k := by
    rw [ht_common]
    by_cases hj : j = i
    · subst j
      simpa [t] using hζ.pow_eq_one
    · simp [t, hj]
  have ht_pow_prod : (∏ j, t j ^ b j) = ζ ^ b i := by simp [t]
  have hweight := h ζ⁻¹ t ht_powers
  rw [ht_pow_prod, ht_common, one_zpow, inv_zpow, inv_mul_eq_one] at hweight
  apply (hζ.zpow_eq_one_iff_dvd (b₀ - b i)).mp
  rw [zpow_sub, hweight, mul_inv_cancel]

private lemma characterWeight_of_quotients {n : ℕ} {a : Fin (n + 1) → ℕ}
    {b₀ : ℤ} {b m : Fin (n + 1) → ℤ} (hm : ∀ i, b₀ = b i + m i * a i) :
    CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
  intro t₀ t ht
  let c : ℂˣ := t₀ * ∏ i, t i
  change ∀ i, t i ^ a i = c at ht
  have hfactor (i : Fin (n + 1)) : t i ^ b i = t i ^ b₀ * (c ^ m i)⁻¹ := by
    have hexponent : b i = b₀ - (a i : ℤ) * m i := by
      rw [hm i, mul_comm (a i : ℤ), add_sub_cancel_right]
    rw [hexponent, zpow_sub, zpow_mul, zpow_natCast, ht i]
  have hprod : (∏ i, c ^ m i) = c ^ (∑ i, m i) :=
    (map_sum (zmultiplesHom (Additive ℂˣ) (Additive.ofMul c)) m Finset.univ).symm
  change t₀ ^ b₀ * (∏ i, t i ^ b i) = c ^ (b₀ - ∑ i, m i)
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_zpow, Finset.prod_inv_distrib, hprod,
    ← mul_assoc, ← mul_zpow, ← zpow_sub]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  intro n a ha b₀ b
  refine ⟨?_, fun m hm => characterWeight_of_quotients hm⟩
  constructor
  · rintro ⟨u, hu⟩
    exact divisibility_of_characterWeight ha hu
  · intro hdiv
    choose m hm using hdiv
    refine ⟨b₀ - ∑ i, m i, characterWeight_of_quotients ?_⟩
    intro i
    rw [mul_comm (m i), ← hm i]
    omega
