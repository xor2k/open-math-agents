import OMAStatements.S_mo_324307
import Mathlib

namespace OMA.S_mo_324307

open Matrix Module
open scoped ComplexOrder

lemma rn {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V)
    (S : Submodule ℂ V) :
    finrank ℂ (S.map f) + finrank ℂ (LinearMap.ker f ⊓ S : Submodule ℂ V) = finrank ℂ S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm]

section
variable {n : ℕ} {D Γ : Matrix (Fin n) (Fin n) ℂ}

lemma mem_chiral (s : ℂ) (v : Fin n → ℂ) : v ∈ chiral Γ s ↔ Γ *ᵥ v = s • v := by
  simp [chiral, sub_mulVec, smul_mulVec, sub_eq_zero]

lemma map_chiral (h : Γ * D = -(D * Γ)) (s : ℂ) :
    (chiral Γ s).map D.mulVecLin ≤ chiral Γ (-s) := by
  rintro _ ⟨v, hv, rfl⟩
  have hv' := (mem_chiral s v).mp hv
  rw [mem_chiral, mulVecLin_apply, mulVec_mulVec, h, neg_mulVec, ← mulVec_mulVec, hv',
    mulVec_smul, neg_smul]

lemma ker_inf (hD : D.IsHermitian) (S : Submodule ℂ (Fin n → ℂ)) :
    LinearMap.ker D.mulVecLin ⊓ S.map D.mulVecLin = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨h1, v, -, rfl⟩
  have h2 : v ∈ LinearMap.ker (Dᴴ * D).mulVecLin := by
    rw [LinearMap.mem_ker, hD.eq, mulVecLin_apply, ← mulVec_mulVec]
    exact h1
  rw [ker_mulVecLin_conjTranspose_mul_self] at h2
  exact h2

lemma rank_le (hD : D.IsHermitian) (h : Γ * D = -(D * Γ)) (s : ℂ) :
    finrank ℂ ((chiral Γ s).map D.mulVecLin) ≤ finrank ℂ ((chiral Γ (-s)).map D.mulVecLin) := by
  have h1 := rn D.mulVecLin ((chiral Γ s).map D.mulVecLin)
  rw [ker_inf hD, finrank_bot, add_zero] at h1
  rw [← h1]
  exact Submodule.finrank_mono (Submodule.map_mono (map_chiral h s))

lemma dim_chiral (h2 : Γ * Γ = 1) (s : ℂ) (hs : s * s = 1) :
    (finrank ℂ (chiral Γ s) : ℂ) = (n + s * Γ.trace) / 2 := by
  have hp : LinearMap.IsProj (chiral Γ s)
      ((1 / 2 : ℂ) • (1 + s • Γ) : Matrix (Fin n) (Fin n) ℂ).mulVecLin := by
    constructor
    · intro v
      rw [mem_chiral, mulVecLin_apply, mulVec_mulVec, mul_smul_comm, mul_add, mul_one,
        mul_smul_comm, h2, smul_mulVec, smul_mulVec, smul_comm, ← smul_mulVec s, smul_add,
        smul_smul, hs, one_smul, add_comm]
    · intro v hv
      rw [mem_chiral] at hv
      rw [mulVecLin_apply, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, hv, smul_smul, hs,
        one_smul, ← two_smul ℂ v, smul_smul]
      norm_num
  have ht := hp.trace
  rw [← ht, ← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  simp [Matrix.trace_smul, Matrix.trace_add]
  ring

lemma index_trace (hD : D.IsHermitian) (h2 : Γ * Γ = 1) (h : Γ * D = -(D * Γ)) :
    (index D Γ : ℂ) = Γ.trace := by
  have a1 := rn D.mulVecLin (chiral Γ 1)
  have a2 := rn D.mulVecLin (chiral Γ (-1))
  have b1 := rank_le hD h 1
  have b2 := rank_le hD h (-1)
  rw [neg_neg] at b2
  have d1 := dim_chiral h2 1 (by norm_num)
  have d2 := dim_chiral h2 (-1) (by norm_num)
  have e : index D Γ = (finrank ℂ (chiral Γ 1) : ℤ) - (finrank ℂ (chiral Γ (-1)) : ℤ) := by
    unfold index zeroModes
    omega
  rw [e]
  push_cast
  rw [d1, d2]
  ring

lemma dims (h2 : Γ * Γ = 1) : finrank ℂ (chiral Γ 1) + finrank ℂ (chiral Γ (-1)) = n := by
  have d1 := dim_chiral h2 1 (by norm_num)
  have d2 := dim_chiral h2 (-1) (by norm_num)
  have : ((finrank ℂ (chiral Γ 1) + finrank ℂ (chiral Γ (-1)) : ℕ) : ℂ) = (n : ℕ) := by
    push_cast
    rw [d1, d2]
    ring
  exact_mod_cast this

lemma sign_sum (hD : D.IsHermitian) (h2 : Γ * Γ = 1) (h : Γ * D = -(D * Γ)) :
    ∑ i, (SignType.sign (hD.eigenvalues i) : ℝ) = 0 := by
  -- the spectrum is symmetric because Γ conjugates D to -D
  have hc : D.charpoly = (-D).charpoly := by
    have : -D = Γ * (D * Γ) := by
      rw [← mul_assoc, h, neg_mul, mul_assoc, h2, mul_one]
    rw [this, charpoly_mul_comm, mul_assoc, h2, mul_one]
  have hU : (-D).charpoly = (diagonal fun i => -(hD.eigenvalues i : ℂ)).charpoly := by
    have hs := hD.spectral_theorem
    have : -D = (Unitary.conjStarAlgAut ℂ _ hD.eigenvectorUnitary)
        (diagonal fun i => -(hD.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hs]
      rw [← map_neg]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    conv_lhs => rw [this, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
    simp
  have hr : (Finset.univ.val.map fun i => (hD.eigenvalues i : ℂ)) =
      Finset.univ.val.map fun i => -(hD.eigenvalues i : ℂ) := by
    have h1 := congrArg Polynomial.roots (hc.trans hU)
    rw [hD.roots_charpoly_eq_eigenvalues, charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)] at h1
    simpa [Function.comp_def] using h1
  have hs := congrArg (fun m : Multiset ℂ => (m.map fun z => (SignType.sign z.re : ℝ)).sum) hr
  simp only [Multiset.map_map, Function.comp_def, Complex.neg_re, Complex.ofReal_re,
    Left.sign_neg, SignType.coe_neg] at hs
  change ∑ i, (SignType.sign (hD.eigenvalues i) : ℝ) =
    ∑ i, -(SignType.sign (hD.eigenvalues i) : ℝ) at hs
  rw [Finset.sum_neg_distrib] at hs
  linarith

lemma parity (hD : D.IsHermitian) (h2 : Γ * Γ = 1) (h : Γ * D = -(D * Γ)) :
    (-1 : ℂ) ^ numZero D = Complex.exp (Complex.I * Real.pi * (index D Γ : ℂ)) := by
  have hh : index D Γ = (finrank ℂ (chiral Γ 1) : ℤ) - (finrank ℂ (chiral Γ (-1)) : ℤ) := by
    have a1 := rn D.mulVecLin (chiral Γ 1)
    have a2 := rn D.mulVecLin (chiral Γ (-1))
    have b1 := rank_le hD h 1
    have b2 := rank_le hD h (-1)
    rw [neg_neg] at b2
    unfold index zeroModes
    omega
  -- the rank is even because nonzero eigenvalues come in pairs of opposite sign
  have he : ∃ m : ℕ, n = numZero D + 2 * m := by
    have hs := sign_sum hD h2 h
    have hrank := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    have hrk : finrank ℂ (LinearMap.range D.mulVecLin) =
        (Finset.univ.filter fun i => hD.eigenvalues i ≠ 0).card := by
      have := hD.rank_eq_card_non_zero_eigs
      rw [Fintype.card_subtype] at this
      exact this
    have hs' : ((Finset.univ.filter fun i => 0 < hD.eigenvalues i).card : ℝ) =
        (Finset.univ.filter fun i => hD.eigenvalues i < 0).card := by
      have : ∀ i, (SignType.sign (hD.eigenvalues i) : ℝ) =
          (if 0 < hD.eigenvalues i then 1 else 0) - if hD.eigenvalues i < 0 then 1 else 0 := by
        intro i
        rcases lt_trichotomy (hD.eigenvalues i) 0 with h | h | h
        · simp [h, h.not_gt]
        · simp [h]
        · simp [h, h.not_gt]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib] at hs
      simp only [Finset.sum_boole] at hs
      linarith
    have hs'' : (Finset.univ.filter fun i => 0 < hD.eigenvalues i).card =
        (Finset.univ.filter fun i => hD.eigenvalues i < 0).card := by exact_mod_cast hs'
    have hu : (Finset.univ.filter fun i => hD.eigenvalues i ≠ 0).card =
        (Finset.univ.filter fun i => 0 < hD.eigenvalues i).card +
        (Finset.univ.filter fun i => hD.eigenvalues i < 0).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [or_comm]
        exact lt_or_lt_iff_ne.symm
      · rw [Finset.disjoint_filter]
        intro i _ h1 h2
        exact lt_asymm h1 h2
    refine ⟨(Finset.univ.filter fun i => hD.eigenvalues i < 0).card, ?_⟩
    rw [finrank_fin_fun] at hrank
    unfold numZero zeroModes
    omega
  obtain ⟨m, hm⟩ := he
  have hd := dims (Γ := Γ) h2
  have hz : index D Γ = (numZero D : ℤ) + 2 * ((m : ℤ) - finrank ℂ (chiral Γ (-1))) := by
    omega
  have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [mul_comm (Complex.I * Real.pi : ℂ), Complex.exp_int_mul, hpi, hz, zpow_add₀ (by norm_num),
    _root_.zpow_mul]
  simp

lemma eta_phase (hD : D.IsHermitian) (h2 : Γ * Γ = 1) (h : Γ * D = -(D * Γ)) :
    Complex.exp (2 * Real.pi * Complex.I * (eta hD : ℂ)) = (-1) ^ numZero D := by
  rw [eta, sign_sum hD h2 h, add_zero]
  have : (2 * Real.pi * Complex.I * (((numZero D : ℝ) / 2 : ℝ) : ℂ)) =
      (numZero D : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

end

lemma chern (R : Type) [CommRing R] [Algebra ℂ R] (F : Matrix (Fin 2) (Fin 2) R)
    (hF : F.trace = 0) :
    c2 F = (1 / (8 * Real.pi ^ 2) : ℂ) • (F * F).trace ∧
      (1 + (Complex.I / (2 * Real.pi) : ℂ) • F).det = 1 + c2 F := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : F 1 1 = -F 0 0 := by
    rw [trace_fin_two] at hF
    linear_combination hF
  constructor
  · rw [c2, det_fin_two, trace_fin_two, mul_apply, mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.smul_apply, smul_mul_smul_comm]
    rw [← smul_sub, h1]
    have e : F 0 0 * F 0 0 + F 0 1 * F 1 0 + (F 1 0 * F 0 1 + -F 0 0 * -F 0 0) =
        (2 : ℂ) • (F 0 0 * F 0 0 + F 0 1 * F 1 0) := by
      rw [two_smul]; ring
    have e2 : F 0 0 * -F 0 0 - F 0 1 * F 1 0 =
        (-1 : ℂ) • (F 0 0 * F 0 0 + F 0 1 * F 1 0) := by
      rw [neg_one_smul]; ring
    rw [e, e2, smul_smul, smul_smul]
    congr 1
    rw [div_mul_div_comm, Complex.I_mul_I]
    field_simp
    norm_num
  · rw [c2, det_fin_two, det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, h1, smul_neg]
    simp only [ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, Algebra.smul_def]
    ring

end OMA.S_mo_324307

open OMA.S_mo_324307 in
theorem OMA.solution : type_of% @OMA.S_mo_324307.main := by
  refine ⟨fun n D Γ hD _ h2 h => ⟨eta_phase hD h2 h, parity hD h2 h, index_trace hD h2 h⟩,
    fun R _ _ F hF => chern R F hF, ?_⟩
  intro n D Γ hD _ h2 h R _ _ F integral hF hi
  have key : (-1 : ℂ) ^ numZero D =
      Complex.exp (Complex.I * Real.pi / (8 * Real.pi ^ 2) * integral (F * F).trace) := by
    rw [parity hD h2 h, hi, (chern R F hF).1, map_smul, smul_eq_mul]
    congr 1
    ring
  exact ⟨(eta_phase hD h2 h).trans key, key⟩
