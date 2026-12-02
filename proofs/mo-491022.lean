import OMAStatements.S_mo_491022
import Mathlib

open Cardinal Polynomial
open scoped Padic

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev K := PadicAlgCl 2

/-- Sending a transcendence basis to algebraically independent elements gives an
embedding into an algebraically closed field. -/
private theorem embeddingOfBasis {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [IsAlgClosed L] {ι : Type*} {x : ι → E} {y : ι → L}
    (hx : IsTranscendenceBasis F x) (hy : AlgebraicIndependent F y) :
    Nonempty (E →ₐ[F] L) := by
  let e := hx.1.aevalEquivField.symm.trans hy.aevalEquivField
  let g := (IntermediateField.adjoin F (Set.range y)).val.comp e.toAlgHom
  let := hx.isAlgebraic_field
  obtain ⟨f, _⟩ := IntermediateField.exists_algHom_of_splits'
    g (fun z : E ↦ ⟨Algebra.IsIntegral.isIntegral z, IsAlgClosed.splits _⟩)
  exact ⟨f⟩

/-- The algebraic closure of the 2-adics has transcendence degree over ℚ at least
the cardinality of ℝ. -/
private theorem realEmbedding : Nonempty (ℝ →ₐ[ℚ] K) := by
  classical
  have hc : 𝔠 ≤ #K := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
    (mk_le_of_injective (algebraMap ℚ_[2] K).injective)
  have hK : ℵ₀ < #K := aleph0_lt_continuum.trans_le hc
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  have hQ : #ℚ ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have : Nonempty s := hs.nonempty_iff_transcendental.mpr <|
    Algebra.transcendental_iff_not_isAlgebraic.mpr fun h ↦ by
      let := h
      exact hK.not_ge ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ K).trans
        (max_le hQ le_rfl))
  have hsK : #K = max #s ℵ₀ := by
    have h := hs.lift_cardinalMk_eq_max_lift
    simp only [lift_id] at h
    simpa [max_assoc, max_comm ℵ₀ #s, max_eq_right (hQ.trans (le_max_right #s ℵ₀))] using h
  have hslarge : 𝔠 ≤ #s := by
    have h := hc
    rw [hsK, le_max_iff] at h
    exact h.resolve_right aleph0_lt_continuum.not_ge
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℝ
  obtain ⟨i⟩ : Nonempty (t ↪ s) := Cardinal.le_def t s |>.mp <|
    (mk_le_of_injective (Subtype.val_injective : Function.Injective ((↑) : t → ℝ))).trans
      (mk_real ▸ hslarge)
  exact embeddingOfBasis ht (hs.1.comp i i.injective)

/-- Rational algebraic elements are dense in the algebraic closure of the 2-adics,
by approximating a minimal polynomial and then taking a nearby root. -/
private theorem denseAlgebraic :
    DenseRange ((↑) : algebraicClosure ℚ K → K) := by
  classical
  refine Metric.denseRange_iff.mpr fun x r hr ↦ ?_
  let f := minpoly ℚ_[2] x
  let n := f.natDegree
  let M := max ‖x‖ 1
  let ε := (r / M) ^ n / (n + 1 : ℝ)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hε : 0 < ε := div_pos (pow_pos (div_pos hr hM) _) (by positivity)
  have hx : IsIntegral ℚ_[2] x := Algebra.IsIntegral.isIntegral x
  have hn : n ≠ 0 := (minpoly.natDegree_pos hx).ne'
  obtain ⟨g, hg, hdeg, hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
      (Padic.denseRange_ratCast 2) (minpoly.monic hx) hε
  let g' := g.map (algebraMap ℚ ℚ_[2])
  obtain ⟨z, hz, hdist⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    (g := g') hε (minpoly.aeval ℚ_[2] x) (minpoly.monic hx) (hg.map _)
    ((g.natDegree_map _).trans hdeg.symm) hcoeff (IsAlgClosed.splits _)
  have hz0 : aeval z g = 0 := by
    rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ ℚ_[2] K).symm]
    exact (mem_aroots.mp hz).2
  refine ⟨⟨z, mem_algebraicClosure_iff.mpr ⟨g, hg.ne_zero, hz0⟩⟩, ?_⟩
  have heq : ((↑n + 1) * ε) ^ (↑n : ℝ)⁻¹ * M = r := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [show (↑n + 1) * ε = (r / M) ^ n by
      dsimp [ε]
      field_simp, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hr hM).le,
      mul_inv_cancel₀ hn', Real.rpow_one, div_mul_cancel₀ _ hM.ne']
  change ‖x - z‖ < ((↑n + 1) * ε) ^ (↑n : ℝ)⁻¹ * M at hdist
  simpa only [dist_eq_norm, heq] using hdist

private theorem countableAlgebraicClosure (F L : Type) [Field F] [Field L]
    [Algebra F L] [Countable F] : Countable (algebraicClosure F L) :=
  mk_le_aleph0_iff.mp <| (Algebra.IsAlgebraic.cardinalMk_le_max F _).trans
    (max_le (mk_le_aleph0_iff.mpr inferInstance) le_rfl)

theorem OMA.solution : type_of% @OMA.S_mo_491022.main := by
  classical
  obtain ⟨f⟩ := realEmbedding
  let A : Set ℝ := {t | ‖f t‖ ≤ 1}
  refine ⟨A, ⟨0, by simp [A]⟩, ?_, ?_⟩
  · intro h
    have hm : (2 : ℝ)⁻¹ ∈ A := h.symm ▸ Set.mem_univ _
    have htwo : ‖(2 : K)‖ = (2 : ℝ)⁻¹ := by
      rw [← map_ofNat (algebraMap ℚ_[2] K) 2, PadicAlgCl.norm_extends]
      simpa using (Padic.norm_p (p := 2))
    simp [A, map_inv₀, norm_inv, map_ofNat, htwo] at hm
  let D := algebraicClosure ℚ K
  have : Countable D := countableAlgebraicClosure ℚ K
  let balls : D × D → Set ℝ := fun (a, b) ↦ f ⁻¹' Metric.closedBall (a : K) ‖(b : K)‖
  refine (Set.countable_range balls).mono ?_
  rintro S ⟨x, y, hy, rfl⟩
  have hry : 0 < ‖f y‖ := norm_pos_iff.mpr (fun h ↦ hy (f.injective (h.trans f.map_zero.symm)))
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp denseAlgebraic (f x) ‖f y‖ hry
  obtain ⟨b, hb⟩ := Metric.denseRange_iff.mp denseAlgebraic (f y) ‖f y‖ hry
  have hnorm : ‖(b : K)‖ = ‖f y‖ := by
    have ht : dist (b : K) (f y) < dist (f y) 0 := by
      rwa [dist_comm (b : K) (f y), dist_zero_right]
    have ht' : dist (b : K) (f y) ≤ ‖f y‖ := by
      simpa only [dist_zero_right] using ht.le
    simpa only [dist_zero_right, max_eq_right ht'] using
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist (b : K) (f y) 0 ht.ne
  refine ⟨(a, b), ?_⟩
  change f ⁻¹' Metric.closedBall (a : K) ‖(b : K)‖ = (fun t : ℝ ↦ x + y * t) '' A
  rw [hnorm, ← IsUltrametricDist.closedBall_eq_of_mem
    (show (a : K) ∈ Metric.closedBall (f x) ‖f y‖ from
      Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le ha.le))]
  ext t
  change dist (f t) (f x) ≤ ‖f y‖ ↔ ∃ z, ‖f z‖ ≤ 1 ∧ x + y * z = t
  constructor
  · intro ht
    refine ⟨(t - x) / y, ?_, by field_simp; ring⟩
    rw [map_div₀, map_sub, norm_div, div_le_iff₀ hry, one_mul]
    simpa only [dist_eq_norm] using ht
  · rintro ⟨z, hz, rfl⟩
    rw [dist_eq_norm, map_add, map_mul, add_sub_cancel_left, norm_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (norm_nonneg (f y))
