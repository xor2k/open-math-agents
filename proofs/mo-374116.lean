import OMAStatements.S_mo_374116
import Mathlib

open scoped NNReal
open IsLocalRing

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K]

private noncomputable abbrev extensionDegree (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K]
    [NormedAlgebra ℚ_[p] K] : ℕ := Module.finrank ℚ_[p] K

private lemma norm_nonarchimedean : IsNonarchimedean (norm : K → ℝ) :=
  IsUltrametricDist.norm_add_le_max

omit [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K] in
private lemma norm_smul_pow_finrank {π : K} (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹)
    {a : ℚ_[p]} (ha : a ≠ 0) (i : ℕ) :
    ‖a • π ^ i‖ ^ extensionDegree p K =
      (p : ℝ) ^ (-a.valuation * (extensionDegree p K : ℤ) - (i : ℤ)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Algebra.smul_def, norm_mul, norm_algebraMap' K, norm_pow, mul_pow, pow_right_comm ‖π‖,
    hπ, Padic.norm_eq_zpow_neg_valuation ha]
  rw [← zpow_natCast ((p : ℝ) ^ (-a.valuation)) (extensionDegree p K), ← zpow_mul,
    inv_pow, ← zpow_natCast (p : ℝ) i, ← zpow_neg, ← zpow_add₀ hp.ne', sub_eq_add_neg]

private lemma eq_index_of_exponent_eq {n : ℕ} {a b : ℤ} {i j : Fin n}
    (h : a * (n : ℤ) - (i.val : ℤ) = b * (n : ℤ) - (j.val : ℤ)) : i = j := by
  have h' : (j.val : ℤ) + a * (n : ℤ) = (i.val : ℤ) + b * (n : ℤ) := by linarith
  have hm := congrArg (fun v : ℤ => v % (n : ℤ)) h'
  change (_ + _ * (n : ℤ)) % (n : ℤ) = (_ + _ * (n : ℤ)) % (n : ℤ) at hm
  rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at hm
  exact Fin.ext (by exact_mod_cast hm.symm)

omit [IsUltrametricDist K] in
private lemma uniformizer_ne_zero {π : K} (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹) :
    π ≠ 0 := by
  have hd : 0 < extensionDegree p K := Module.finrank_pos
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro he
  rw [he, norm_zero, zero_pow hd.ne'] at hπ
  exact (inv_ne_zero hp.ne') hπ.symm

/-- Distinct nonzero terms have distinct norms, so the largest norm gives the norm of the sum. -/
private lemma norm_power_terms_le {π : K} (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹)
    (a : Fin (extensionDegree p K) → ℚ_[p]) (i : Fin (extensionDegree p K)) :
    ‖a i • π ^ i.val‖ ≤ ‖∑ j, a j • π ^ j.val‖ := by
  classical
  by_cases hai : a i = 0
  · simp [hai]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hπ₀ := uniformizer_ne_zero hπ
  let t (j : Fin (extensionDegree p K)) : K := a j • π ^ j.val
  have htpos (j : Fin (extensionDegree p K)) (hj : a j ≠ 0) : 0 < ‖t j‖ :=
    norm_pos_iff.mpr (smul_ne_zero hj (pow_ne_zero _ hπ₀))
  have hdistinct (j k : Fin (extensionDegree p K)) (hj : a j ≠ 0) (hk : a k ≠ 0)
      (he : ‖t j‖ = ‖t k‖) : j = k := by
    have he' := congrArg (fun r : ℝ => r ^ extensionDegree p K) he
    change ‖a j • π ^ j.val‖ ^ extensionDegree p K =
      ‖a k • π ^ k.val‖ ^ extensionDegree p K at he'
    rw [norm_smul_pow_finrank hπ hj, norm_smul_pow_finrank hπ hk] at he'
    exact eq_index_of_exponent_eq ((zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne').mp he')
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖t j‖) ⟨i, Finset.mem_univ _⟩
  have hpos : 0 < ‖t k‖ := (htpos i hai).trans_le (hmax _ (Finset.mem_univ i))
  have hak : a k ≠ 0 := by
    intro h
    simp [t, h] at hpos
  have hsum : ‖∑ j, t j‖ = ‖t k‖ := by
    apply IsNonarchimedean.apply_sum_eq_of_lt norm_nonarchimedean
      (fun x => (norm_neg x).symm) hk
    intro j hj hjk
    by_cases haj : a j = 0
    · simpa [t, haj] using hpos
    exact lt_of_le_of_ne (hmax j hj) (fun he => hjk (hdistinct j k haj hak he))
  change ‖t i‖ ≤ ‖∑ j, t j‖
  exact hsum ▸ hmax i (Finset.mem_univ i)

private noncomputable def uniformizerBasis {π : K}
    (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹) : Module.Basis (Fin (extensionDegree p K)) ℚ_[p] K :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin (extensionDegree p K) => π ^ i.val)
    (Fintype.linearIndependent_iff.mpr fun a ha i => by
      have hi := norm_power_terms_le hπ a i
      rw [ha, norm_zero] at hi
      have hz := norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))
      exact (smul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (uniformizer_ne_zero hπ)))
    (Fintype.card_fin _)

@[simp] private lemma uniformizerBasis_apply {π : K}
    (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹) (i : Fin (extensionDegree p K)) : uniformizerBasis hπ i = π ^ i.val := by
  simp [uniformizerBasis]

private lemma norm_sum_lt {α : Type*} (s : Finset α) (f : α → K) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simpa [hs] using hr
  obtain ⟨i, hi, hle⟩ := norm_nonarchimedean.finset_image_add_of_nonempty f hs
  exact hle.trans_lt (h i hi)

private lemma norm_add_lt {x y : K} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x + y‖ < r :=
  (norm_nonarchimedean x y).trans_lt (max_lt hx hy)

/-- The constant term of the power basis represents the residue of an integral element. -/
private lemma exists_base_approx {π : K} (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹)
    {x : K} (hx : ‖x‖ ≤ 1) : ∃ a : ℚ_[p], ‖x - algebraMap ℚ_[p] K a‖ < 1 := by
  classical
  let b := uniformizerBasis hπ
  let a (i : Fin (extensionDegree p K)) : ℚ_[p] := b.repr x i
  let i₀ : Fin (extensionDegree p K) := ⟨0, Module.finrank_pos⟩
  have hxsum : ∑ i, a i • π ^ i.val = x := by
    simpa only [a, b, uniformizerBasis_apply] using b.sum_repr x
  have hterm (i : Fin (extensionDegree p K)) (hi : i ≠ i₀) : ‖a i • π ^ i.val‖ < 1 := by
    by_cases hai : a i = 0
    · simp [hai]
    have hle := (norm_power_terms_le hπ a i).trans (hxsum.symm ▸ hx)
    refine lt_of_le_of_ne hle fun he => hi ?_
    have he' := congrArg (fun r : ℝ => r ^ extensionDegree p K) he
    rw [norm_smul_pow_finrank hπ hai, one_pow, ← zpow_zero (p : ℝ)] at he'
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    apply eq_index_of_exponent_eq (a := -(a i).valuation) (b := 0)
    simpa [i₀] using (zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne').mp he'
  have hsplit :
      algebraMap ℚ_[p] K (a i₀) + ∑ i ∈ Finset.univ.erase i₀, a i • π ^ i.val = x := by
    simpa [i₀, Algebra.smul_def] using
      (Finset.add_sum_erase Finset.univ (fun i => a i • π ^ i.val) (Finset.mem_univ i₀)).trans hxsum
  refine ⟨a i₀, ?_⟩
  rw [← hsplit, add_sub_cancel_left]
  exact norm_sum_lt _ _ zero_lt_one fun i hi => hterm i (Finset.ne_of_mem_erase hi)

omit [IsUltrametricDist K] in
private lemma norm_algEquiv (σ : K ≃ₐ[ℚ_[p]] K) (x : K) : ‖σ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p], NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
  exact (spectralNorm_eq_of_equiv σ x).symm

private lemma norm_algEquiv_sub_lt_one {π : K}
    (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹)
    (σ : K ≃ₐ[ℚ_[p]] K) {x : K} (hx : ‖x‖ ≤ 1) : ‖σ x - x‖ < 1 := by
  obtain ⟨a, ha⟩ := exists_base_approx hπ hx
  have hs : ‖σ x - algebraMap ℚ_[p] K a‖ < 1 := by
    rw [← σ.commutes a, ← map_sub, norm_algEquiv]
    exact ha
  have he : σ x - x = (σ x - algebraMap ℚ_[p] K a) + -(x - algebraMap ℚ_[p] K a) := by ring
  rw [he]
  exact norm_add_lt hs (by simpa only [norm_neg] using ha)

private noncomputable abbrev valuationRing (K : Type) [NormedField K] [IsUltrametricDist K] :
    ValuationSubring K :=
  (NormedField.valuation (K := K)).valuationSubring

private lemma residue_eq_iff_norm_sub_lt_one (x y : valuationRing K) :
    residue (valuationRing K) x = residue (valuationRing K) y ↔ ‖(x : K) - (y : K)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff K (NormedField.valuation (K := K))]
  change ‖(x : K) - (y : K)‖₊ < 1 ↔ ‖(x : K) - (y : K)‖ < 1
  exact NNReal.coe_lt_coe.symm

private noncomputable def uniformizerRatio {π : K} (hπ₀ : π ≠ 0)
    (σ : K ≃ₐ[ℚ_[p]] K) : valuationRing K :=
  ⟨σ π / π, by
    change ‖σ π / π‖₊ ≤ 1
    rw [← NNReal.coe_le_coe]
    change ‖σ π / π‖ ≤ 1
    rw [norm_div, norm_algEquiv, div_self (norm_ne_zero_iff.mpr hπ₀)]⟩

private noncomputable def inertiaCharacter {π : K}
    (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹) :
    (K ≃ₐ[ℚ_[p]] K) →* ResidueField (valuationRing K) where
  toFun σ := residue (valuationRing K) (uniformizerRatio (uniformizer_ne_zero hπ) σ)
  map_one' := by
    rw [← map_one (residue (valuationRing K))]
    congr 1
    apply Subtype.ext
    exact div_self (uniformizer_ne_zero hπ)
  map_mul' σ τ := by
    let hπ₀ := uniformizer_ne_zero hπ
    let u := uniformizerRatio hπ₀ τ
    let a : valuationRing K := ⟨σ (u : K), by
      change ‖σ (u : K)‖₊ ≤ 1
      rw [← NNReal.coe_le_coe]
      change ‖σ (u : K)‖ ≤ 1
      rw [norm_algEquiv]
      exact u.property⟩
    have ha : residue (valuationRing K) a = residue (valuationRing K) u :=
      (residue_eq_iff_norm_sub_lt_one a u).mpr
        (norm_algEquiv_sub_lt_one hπ σ u.property)
    have hmul : uniformizerRatio hπ₀ (σ * τ) = uniformizerRatio hπ₀ σ * a := by
      apply Subtype.ext
      change σ (τ π) / π = σ π / π * σ (τ π / π)
      rw [map_div₀]
      field_simp [hπ₀, show σ π ≠ 0 from (map_ne_zero σ).mpr hπ₀]
    change residue (valuationRing K) (uniformizerRatio hπ₀ (σ * τ)) =
      residue (valuationRing K) (uniformizerRatio hπ₀ σ) * residue (valuationRing K) u
    rw [hmul, map_mul, ha]

private lemma eq_one_of_uniformizer_fixed {π : K}
    (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹)
    {σ : K ≃ₐ[ℚ_[p]] K} (hσ : σ π = π) : σ = 1 := by
  ext x
  change σ x = x
  let b := uniformizerBasis hπ
  rw [← b.sum_repr x]
  simp [b, map_sum, map_smul, hσ]

/-- When the uniformizer ratio reduces to one, summing the first `m` translates
preserves the uniformizer's norm and produces an element fixed by the automorphism. -/
private lemma eq_one_of_inertiaCharacter_eq_one {π : K}
    (hπ : ‖π‖ ^ extensionDegree p K = (p : ℝ)⁻¹)
    {σ : K ≃ₐ[ℚ_[p]] K} {m : ℕ} (hm : 0 < m) (hm_unit : ‖(m : K)‖ = 1)
    (hpow : σ ^ m = 1) (hσ : inertiaCharacter hπ σ = 1) : σ = 1 := by
  have hπ₀ := uniformizer_ne_zero hπ
  have hπpos : 0 < ‖π‖ := norm_pos_iff.mpr hπ₀
  have hratio := (residue_eq_iff_norm_sub_lt_one (uniformizerRatio hπ₀ σ) 1).mp
    (by
      rw [map_one]
      exact hσ)
  change ‖σ π / π - 1‖ < 1 at hratio
  have hsub : σ π / π - 1 = (σ π - π) / π := by
    rw [sub_div, div_self hπ₀]
  rw [hsub, norm_div, div_lt_one hπpos] at hratio
  have horbit (i : ℕ) : ‖(σ ^ i) π - π‖ < ‖π‖ := by
    induction i with
    | zero => simpa using hπpos
    | succ i hi =>
      rw [pow_succ', AlgEquiv.mul_apply]
      have hstep : ‖σ ((σ ^ i) π) - σ π‖ < ‖π‖ := by
        rwa [← map_sub, norm_algEquiv]
      rw [← sub_add_sub_cancel (σ ((σ ^ i) π)) (σ π) π]
      exact norm_add_lt hstep hratio
  let y : K := ∑ i ∈ Finset.range m, (σ ^ i) π
  have hy : σ y = y := by
    dsimp only [y]
    rw [map_sum]
    simp_rw [← AlgEquiv.mul_apply, ← pow_succ']
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Finset.sum_range_succ (fun i => (σ ^ (i + 1)) π),
      Finset.sum_range_succ' (fun i => (σ ^ i) π)]
    simp [hpow, add_comm]
  have hnear : ‖y - (m : K) * π‖ < ‖π‖ := by
    have hconst : ∑ _i ∈ Finset.range m, π = (m : K) * π := by
      simp [nsmul_eq_mul]
    rw [← hconst, ← Finset.sum_sub_distrib]
    exact norm_sum_lt _ _ hπpos fun i _ => horbit i
  have hmπ : ‖(m : K) * π‖ = ‖π‖ := by rw [norm_mul, hm_unit, one_mul]
  have hynorm : ‖y‖ = ‖π‖ := by
    calc
      ‖y‖ = ‖(y - (m : K) * π) + (m : K) * π‖ := by rw [sub_add_cancel]
      _ = max ‖y - (m : K) * π‖ ‖(m : K) * π‖ :=
        IsNonarchimedean.add_eq_max_of_ne' norm norm_nonarchimedean
          (fun x => (norm_neg x).symm) (hnear.trans_eq hmπ.symm).ne
      _ = ‖π‖ := by rw [hmπ, max_eq_right hnear.le]
  exact eq_one_of_uniformizer_fixed (hynorm.symm ▸ hπ) hy

end

theorem OMA.solution : type_of% @OMA.S_mo_374116.main := by
  classical
  intro p q hp hq hqp
  rintro ⟨K, hK, hAlg, hFin, _, ⟨π, hπ⟩, ⟨e⟩⟩
  let : NormedField K := spectralNorm.normedField ℚ_[p] K
  let : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      isNonarchimedean_spectralNorm
  change ‖π‖ ^ Module.finrank ℚ_[p] K = (p : ℝ)⁻¹ at hπ
  have hqnorm : ‖(q : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap' K, Padic.norm_natCast_eq_one_iff]
    rwa [hp.out.coprime_iff_not_dvd, Nat.prime_dvd_prime_iff_eq hp.out hq.out, eq_comm]
  have hpow (σ : K ≃ₐ[ℚ_[p]] K) : σ ^ q = 1 := by
    apply e.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    change q • (e σ).toAdd = 0
    ext <;> simp [nsmul_eq_mul]
  let : Finite (K ≃ₐ[ℚ_[p]] K) := Finite.of_injective _ e.injective
  have hcyc : IsCyclic (K ≃ₐ[ℚ_[p]] K) := by
    apply isCyclic_of_injective_ringHom (inertiaCharacter hπ)
    exact (injective_iff_map_eq_one _).mpr fun σ hσ =>
      eq_one_of_inertiaCharacter_eq_one hπ hq.out.pos hqnorm (hpow σ) hσ
  have : IsAddCyclic (ZMod q × ZMod q) :=
    isCyclic_multiplicative_iff.mp (e.isCyclic.mp hcyc)
  have hc := coprime_card_of_isAddCyclic_prod (ZMod q) (ZMod q)
  have hqone : q = 1 := by simpa [Nat.Coprime, Nat.card_zmod] using hc
  exact hq.out.ne_one hqone
