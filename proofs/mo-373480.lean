import OMAStatements.S_mo_373480
import Mathlib

open MvPolynomial Filter Topology
open OMA.S_mo_373480

local instance : TopologicalSpace K := ⊥
local instance : DiscreteTopology K := ⟨rfl⟩
noncomputable local instance (n : ℕ) : TopologicalSpace (Aut n) := powerSeriesTopology n

private theorem continuous_coeff_X {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) :
    Continuous (fun φ : Aut n => coeff m (φ (X i))) := by
  have h : Continuous (fun (φ : Aut n) (j : Fin n) (s : Fin n →₀ ℕ) =>
      coeff s (φ (X j))) := continuous_induced_dom
  exact (continuous_apply m).comp ((continuous_apply i).comp h)

private theorem continuous_coeff_mul {n : ℕ} {f g : Aut n → B n}
    (hf : ∀ m, Continuous (fun φ => coeff m (f φ)))
    (hg : ∀ m, Continuous (fun φ => coeff m (g φ))) (m : Fin n →₀ ℕ) :
    Continuous (fun φ => coeff m (f φ * g φ)) := by
  classical
  simp only [coeff_mul]
  exact continuous_finsetSum _ (fun a _ => (hf a.1).mul (hg a.2))

private theorem continuous_coeff_eval {n : ℕ} (p : B n) (m : Fin n →₀ ℕ) :
    Continuous (fun φ : Aut n => coeff m (φ p)) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    have h (φ : Aut n) : φ (C a) = C a := φ.commutes a
    simpa only [h] using (continuous_const : Continuous (fun _ : Aut n => coeff m (C a)))
  | add p q hp hq =>
    simp only [map_add, coeff_add]
    exact continuous_add.comp ((hp m).prodMk (hq m))
  | mul_X p i hp =>
    simpa only [map_mul] using continuous_coeff_mul hp (continuous_coeff_X i) m

private theorem inA_iff_coeff {n : ℕ} (p : B n) :
    InA p ↔ ∀ m, coeff m p ∈ Set.range (algebraMap (Polynomial ℂ) K) := by
  constructor
  · rintro ⟨q, rfl⟩ m
    rw [coeff_map]
    exact ⟨coeff m q, rfl⟩
  · intro h
    classical
    apply mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp ha)
    exact h m

private theorem isClosed_inA {n : ℕ} (f : Aut n → B n)
    (hf : ∀ m, Continuous (fun φ => coeff m (f φ))) :
    IsClosed {φ | InA (f φ)} := by
  simp only [inA_iff_coeff]
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun m => (isClosed_discrete _).preimage (hf m))

-- adapted from `Roberts.velocity_eq_sum` in proofs/mo-470348.lean
private theorem derivation_eq_sum_pderiv {n : ℕ} (D : Derivation K (B n) (B n)) (p : B n) :
    D p = ∑ i : Fin n, D (X i) * pderiv i p := by
  classical
  have hsum (q : B n) :
      (∑ i : Fin n, D (X i) • pderiv i) q = ∑ i : Fin n, D (X i) * pderiv i q := by
    change Derivation.coeFnAddMonoidHom (∑ i : Fin n, D (X i) • pderiv i) q = _
    rw [map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
  have hD : D = ∑ i : Fin n, D (X i) • pderiv i := by
    apply derivation_ext
    intro j
    rw [hsum]
    simp [pderiv_X, Pi.single_apply, mul_ite]
  exact (Derivation.congr_fun hD p).trans (hsum p)

private noncomputable def conjugate {n : ℕ} (φ : Aut n) (D : Derivation K (B n) (B n)) :
    Derivation K (B n) (B n) where
  toLinearMap := φ.toAlgHom.toLinearMap.comp (D.toLinearMap.comp φ.symm.toAlgHom.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' p q := by simp [smul_eq_mul]

/-- The input coefficients needed to compute one output coefficient are uniform in the derivation. -/
private theorem coeff_derivation_congr {n : ℕ} (D : Derivation K (B n) (B n))
    (p q : B n) (m : Fin n →₀ ℕ)
    (h : ∀ (i : Fin n) a, a ∈ Finset.HasAntidiagonal.antidiagonal m →
      coeff (a.2 + Finsupp.single i 1) p = coeff (a.2 + Finsupp.single i 1) q) :
    coeff m (D p) = coeff m (D q) := by
  classical
  rw [derivation_eq_sum_pderiv D p, derivation_eq_sum_pderiv D q, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [coeff_pderiv, coeff_pderiv, h i a ha]

private theorem continuous_coeff_conjugate {n : ℕ} (D : Derivation K (B n) (B n))
    (p : B n) (m : Fin n →₀ ℕ) :
    Continuous (fun φ : Aut n => coeff m (φ (D (φ.symm p)))) := by
  classical
  rw [continuous_iff_continuousAt]
  intro φ
  let q : B n := φ.symm p
  have hq : φ q = p := φ.apply_symm_apply p
  have hEval (r : B n) (s : Fin n →₀ ℕ) :
      ∀ᶠ ψ in 𝓝 φ, coeff s (ψ r) = coeff s (φ r) := by
    have h := (continuous_coeff_eval r s).continuousAt (x := φ)
    simpa only [ContinuousAt, nhds_discrete K, tendsto_pure] using h
  have hMatch : ∀ᶠ ψ in 𝓝 φ, ∀ (i : Fin n) a, a ∈ Finset.HasAntidiagonal.antidiagonal m →
      coeff (a.2 + Finsupp.single i 1) p = coeff (a.2 + Finsupp.single i 1) (ψ q) := by
    refine eventually_all.mpr fun i => (eventually_all_finset _).mpr fun a _ => ?_
    simpa only [hq] using (hEval q _).mono (fun _ h => h.symm)
  rw [ContinuousAt, nhds_discrete K, tendsto_pure]
  filter_upwards [hMatch, hEval (D q) m] with ψ hψ hDψ
  calc
    coeff m (ψ (D (ψ.symm p))) = coeff m (conjugate ψ D p) := rfl
    _ = coeff m (conjugate ψ D (ψ q)) :=
      coeff_derivation_congr (conjugate ψ D) p (ψ q) m hψ
    _ = coeff m (ψ (D q)) := by
      change coeff m (ψ (D (ψ.symm (ψ q)))) = _
      rw [AlgEquiv.symm_apply_apply]
    _ = coeff m (φ (D (φ.symm p))) := hDψ

theorem OMA.solution : type_of% @OMA.S_mo_373480.main := by
  intro n
  constructor
  · intro p
    exact isClosed_inA _ (continuous_coeff_eval p)
  · intro D
    change IsClosed {φ : Aut n | ∀ p : B n, InA p → InA (φ (D (φ.symm p)))}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun p => isClosed_iInter (fun _ =>
      isClosed_inA _ (continuous_coeff_conjugate D p)))
