import OMAStatements.S_mo_509270

namespace OMA.P509270

open OMA.S_mo_509270
open MvPolynomial
open scoped ContDiff Topology

/-- The second component is the first multiplied by `x 0 + (x 1)^2`. -/
private noncomputable def f (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 - (x 1)^2, (x 0)^2 - (x 1)^4]

private noncomputable def p : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 - (X 1)^2, (X 0)^2]

private lemma smooth_f : ContDiff ℝ ∞ f := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 0 - (x 1)^2)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => (x 0)^2 - (x 1)^4)
    fun_prop

private lemma truncation (i : Fin 2) : TaylorTruncation 3 (fun x => f x i) (p i) := by
  fin_cases i
  · change (X 0 - (X 1)^2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 3 ∧
      Asymptotics.IsBigO (𝓝 (0 : Fin 2 → ℝ))
        (fun x => x 0 - (x 1)^2 - (X 0 - (X 1)^2 : MvPolynomial (Fin 2) ℝ).eval x)
        (fun x => ‖x‖ ^ 4)
    constructor
    · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X_pow])
    · apply Asymptotics.isBigO_of_le
      intro x
      simp
  · change ((X 0)^2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 3 ∧
      Asymptotics.IsBigO (𝓝 (0 : Fin 2 → ℝ))
        (fun x => (x 0)^2 - (x 1)^4 - ((X 0)^2 : MvPolynomial (Fin 2) ℝ).eval x)
        (fun x => ‖x‖ ^ 4)
    constructor
    · simp [totalDegree_X_pow]
    · apply Asymptotics.isBigO_of_le
      intro x
      have h : (x 0)^2 - (x 1)^4 - (x 0)^2 = -((x 1)^4) := by ring
      rw [eval_pow, eval_X, h, norm_neg, norm_pow,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 4)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x 1) 4

private lemma dimension_bound :
    ringKrullDim (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span (Set.range p)) ≤ 0 := by
  rw [ringKrullDim_quotient]
  let I : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span (Set.range p)
  let Z := PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin 2) ℝ))
  change Order.krullDim Z ≤ 0
  let K : Ideal (MvPolynomial (Fin 2) ℝ) := RingHom.ker constantCoeff
  have hK : K.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun r => ⟨C r, by simp⟩)
  have heq (q : Z) : K = q.val.asIdeal := by
    have hq : I ≤ q.val.asIdeal := q.property
    have hx : X 0 ∈ q.val.asIdeal :=
      q.val.isPrime.mem_of_pow_mem 2 (hq (Ideal.subset_span ⟨1, rfl⟩))
    have hxy : X 0 - (X 1)^2 ∈ q.val.asIdeal := hq (Ideal.subset_span ⟨0, rfl⟩)
    have hy : X 1 ∈ q.val.asIdeal := q.val.isPrime.mem_of_pow_mem 2 (by
      simpa using q.val.asIdeal.sub_mem hx hxy)
    apply hK.eq_of_le q.val.isPrime.ne_top
    calc
      K ≤ Ideal.span (Set.range X) := by
        intro a ha
        change constantCoeff a = 0 at ha
        rw [← Set.image_univ, mem_ideal_span_X_image]
        intro b hb
        have hne : b ≠ 0 := by
          intro h
          subst b
          exact (mem_support_iff.mp hb) (by simpa only [constantCoeff_eq] using ha)
        obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
          by_contra! h
          exact hne (Finsupp.ext h)
        exact ⟨i, Set.mem_univ _, hi⟩
      _ ≤ q.val.asIdeal := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hx
        · exact hy
  have hs : Subsingleton Z := by
    constructor
    intro a b
    have ha := heq a
    have hb := heq b
    exact Subtype.ext (PrimeSpectrum.ext (ha.symm.trans hb))
  exact @Order.krullDim_nonpos_of_subsingleton _ _ hs

private lemma countable_piece {s : Set (Fin 2 → ℝ)} (h : SmoothPiece 0 s) :
    s.Countable := by
  obtain ⟨c, _⟩ := h
  exact (HereditarilyLindelofSpace.isLindelof s).countable
    (@ChartedSpace.discreteTopology (Fin 0 → ℝ) s _ _ c inferInstance)

private noncomputable def curve (t : ℝ) : Fin 2 → ℝ := ![t^2, t]

private lemma curve_zero (t : ℝ) : f (curve t) = 0 := by
  ext i
  fin_cases i
  · change t^2 - t^2 = 0
    ring
  · change (t^2)^2 - t^4 = 0
    ring

private lemma curve_injective : Function.Injective curve := by
  intro a b h
  exact congrFun h 1

private lemma uncountable_zeros {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ¬ ({x | f x = 0} ∩ U).Countable := by
  intro h
  have hc : Continuous curve := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun t : ℝ => t^2)
      fun_prop
    · exact continuous_id
  have hz : curve 0 = 0 := by
    ext i
    fin_cases i <;> simp [curve]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 (by simpa [hz] using h0)
  have hi : Set.Ioo (-ε) ε ⊆ curve ⁻¹' ({x | f x = 0} ∩ U) := by
    intro t ht
    refine ⟨curve_zero t, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hn := (h.preimage curve_injective).mono hi
  have := Cardinal.Real.Ioo_countable_iff.mp hn
  linarith

end OMA.P509270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509270.main) := by
  intro h
  obtain ⟨U, hU, h0, pieces, dims, heq, hp⟩ :=
    h 2 2 3 OMA.P509270.f OMA.P509270.p (by decide) (by decide)
      OMA.P509270.smooth_f OMA.P509270.truncation (by simpa using OMA.P509270.dimension_bound)
  apply OMA.P509270.uncountable_zeros hU h0
  rw [heq]
  apply Set.countable_iUnion
  intro i
  obtain ⟨hd, hs⟩ := hp i
  have hh : dims i = 0 := Nat.eq_zero_of_le_zero hd
  exact OMA.P509270.countable_piece (hh ▸ hs)
