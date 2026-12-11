import OMAStatements.S_mo_293431
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Field.Rat

namespace OMA.Mo293431Aux

open MvPowerSeries

variable {K : Type} [Field K]

private noncomputable def variableIdeal (K : Type) [Field K] (σ : Type) :
    Ideal (MvPowerSeries σ K) :=
  Ideal.span (Set.range X)

private theorem X_mem (i : σ) : (X i : MvPowerSeries σ K) ∈ variableIdeal K σ :=
  Ideal.subset_span ⟨i, rfl⟩

private theorem map_variables (e : σ ↪ τ) :
    (variableIdeal K τ).map (killCompl e).toRingHom = variableIdeal K σ := by
  classical
  apply le_antisymm
  · rw [variableIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change killCompl e (X i) ∈ variableIdeal K σ
    by_cases h : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      rw [killCompl_X]
      exact X_mem j
    · rw [killCompl_X_eq_zero h]
      exact (variableIdeal K σ).zero_mem
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h := Ideal.mem_map_of_mem (killCompl (R := K) e).toRingHom (X_mem (K := K) (e i))
    change killCompl e (X (e i)) ∈ (variableIdeal K τ).map (killCompl e).toRingHom at h
    rw [killCompl_X] at h
    exact h

private theorem comap_variables (e : σ ↪ τ) :
    (variableIdeal K τ).comap (rename e).toRingHom = variableIdeal K σ := by
  apply le_antisymm
  · intro p hp
    change rename e p ∈ variableIdeal K τ at hp
    have h := Ideal.mem_map_of_mem (killCompl (R := K) e).toRingHom hp
    rw [map_variables] at h
    change killCompl e (rename e p) ∈ _ at h
    simpa only [killCompl_rename_app] using h
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change rename e (X i) ∈ variableIdeal K τ
    rw [rename_X]
    exact X_mem (e i)

private theorem variables_monomial (n : ℕ) :
    OMA.S_mo_293431.IsMonomial (variableIdeal K (Fin (n + 1))) := by
  refine ⟨Set.range (fun i : Fin (n + 1) => Finsupp.single i 1), ?_⟩
  rw [variableIdeal, ← Set.range_comp']
  rfl

private theorem variables_principal :
    variableIdeal K (Fin 1) = Ideal.span ({X (0 : Fin 1)} : Set (MvPowerSeries (Fin 1) K)) := by
  unfold variableIdeal
  congr 1
  ext p
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rw [Subsingleton.elim i (0 : Fin 1)]
  · rintro rfl
    exact ⟨0, rfl⟩

open OMA.S_mo_293431

private theorem embedding_X (n : ℕ) :
    hasCoeffEmbedding (Polynomial.X : Polynomial (CoeffRing K n)) := by
  have hn : (none : Option (Fin (n + 1))) ∉ Set.range (coeffVars n) := by
    rintro ⟨i, hi⟩
    change some i = none at hi
    cases hi
  intro a b hab
  change Ideal.Quotient.mk _ (includeCoeffs K n a) =
    Ideal.Quotient.mk _ (includeCoeffs K n b) at hab
  have h := Ideal.Quotient.eq.mp hab
  simp only [asSeries, Polynomial.eval₂_X] at h
  have hle : Ideal.span {X none} ≤ RingHom.ker (killCompl (R := K) (coeffVars n)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    exact RingHom.mem_ker.mpr (killCompl_X_eq_zero hn)
  have hz := RingHom.mem_ker.mp (hle h)
  rw [map_sub] at hz
  change killCompl (coeffVars n) (rename (coeffVars n) a) -
    killCompl (coeffVars n) (rename (coeffVars n) b) = 0 at hz
  simpa only [killCompl_rename_app, sub_eq_zero] using hz

private noncomputable def linearTerms (p : MvPowerSeries σ K) : σ → K :=
  fun i => constantCoeff (pderiv K i p)

private theorem linearTerms_X [DecidableEq σ] (i : σ) :
    linearTerms (X i : MvPowerSeries σ K) = Pi.single i 1 := by
  funext j
  by_cases h : i = j
  · subst j
    simp [linearTerms, pderiv_X_self]
  · have h' : j ≠ i := Ne.symm h
    simp [linearTerms, pderiv_X_of_ne h, h']

private theorem card_le_generators [Fintype σ] {s : Finset (MvPowerSeries σ K)}
    (hs : Ideal.span (s : Set (MvPowerSeries σ K)) = variableIdeal K σ) :
    Fintype.card σ ≤ s.card := by
  classical
  let v : (↑s : Type _) → (σ → K) := fun p => linearTerms p.1
  let V := Submodule.span K (Set.range v)
  have hconst : Ideal.span (s : Set (MvPowerSeries σ K)) ≤
      RingHom.ker (constantCoeff (σ := σ) (R := K)) := by
    rw [hs, variableIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (constantCoeff_X i)
  have hlinear {p : MvPowerSeries σ K} (hp : p ∈ Ideal.span (s : Set (MvPowerSeries σ K))) :
      linearTerms p ∈ V := by
    refine Submodule.span_induction (p := fun p _ => linearTerms p ∈ V) ?_ ?_ ?_ ?_ hp
    · intro p hp
      exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
    · have he : linearTerms (0 : MvPowerSeries σ K) = 0 := by
        funext i
        simp [linearTerms, Derivation.map_zero]
      rw [he]
      exact V.zero_mem
    · intro p q _ _ hp hq
      have he : linearTerms (p + q) = linearTerms p + linearTerms q := by
        funext i
        simp [linearTerms]
      rw [he]
      exact V.add_mem hp hq
    · intro a p hp ih
      have hz := RingHom.mem_ker.mp (hconst hp)
      have he : linearTerms (a * p) = constantCoeff a • linearTerms p := by
        funext i
        simp [linearTerms, Derivation.leibniz, smul_eq_mul, hz]
      change linearTerms (a * p) ∈ V
      rw [he]
      exact V.smul_mem _ ih
  have hsingle (i : σ) : Pi.single i (1 : K) ∈ V := by
    rw [← linearTerms_X]
    exact hlinear (hs.symm ▸ X_mem i)
  have htop : V = ⊤ := by
    apply top_unique
    intro w _
    have hw : (∑ i, w i • Pi.single i (1 : K)) = w := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    rw [← hw]
    exact Submodule.sum_mem V (fun i _ => V.smul_mem (w i) (hsingle i))
  have hdim := finrank_le_of_span_eq_top htop
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hdim

end OMA.Mo293431Aux

open OMA.S_mo_293431 OMA.Mo293431Aux MvPowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293431.main) := by
  intro h
  letI (n : ℕ) : IsDomain (CoeffRing ℚ n) := NoZeroDivisors.to_isDomain _
  let g : Polynomial (CoeffRing ℚ 0) := Polynomial.X
  let I₂ := variableIdeal ℚ (Option (Fin 1))
  have hg : asSeries g ∈ I₂ := by
    simpa only [g, asSeries, Polynomial.eval₂_X] using (X_mem (K := ℚ) (none : Option (Fin 1)))
  have hp : ∃ γ : CoeffRing ℚ 0, I₂.comap (includeCoeffs ℚ 0) = Ideal.span {γ} := by
    exact ⟨X (0 : Fin 1), (comap_variables (coeffVars 0)).trans variables_principal⟩
  obtain ⟨_, C, _, hC⟩ :=
    h ℚ g I₂ Polynomial.monic_X Polynomial.irreducible_X (embedding_X 0) hg hp
  let n := C + 1
  let f : Polynomial (CoeffRing ℚ n) := Polynomial.X
  let I₁ := variableIdeal ℚ (Option (Fin (n + 1)))
  have hf : asSeries f ∈ I₁ := by
    simpa only [f, asSeries, Polynomial.eval₂_X] using
      (X_mem (K := ℚ) (none : Option (Fin (n + 1))))
  have hm : IsMonomial (I₁.comap (includeCoeffs ℚ n)) := by
    change IsMonomial ((variableIdeal ℚ _).comap (rename (coeffVars n)).toRingHom)
    rw [comap_variables]
    exact variables_monomial n
  obtain ⟨s, hs, hc⟩ := hC n (by dsimp [n]; omega) f I₁
    Polynomial.monic_X Polynomial.irreducible_X (embedding_X n) hf
    (Polynomial.map_X _) (map_variables (keptVars n)) hm (by simp)
  have hl := card_le_generators hs
  simp only [Fintype.card_option, Fintype.card_fin, n] at hl
  omega
