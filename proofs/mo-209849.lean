import OMAStatements.S_mo_209849
open OMA.S_mo_209849
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_209849.main := by
  classical
  intro t ht
  let a : ℝ := 2 * (t + 1)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (a ^ 2)
  have hnr : 0 < (n : ℝ) := (sq_nonneg a).trans_lt hn
  have hnN : 0 < n := by exact_mod_cast hnr
  letI : NeZero n := ⟨Nat.ne_of_gt hnN⟩
  let Ω := Option (Fin n)
  letI : MeasurableSpace (Fin n) := ⊤
  letI : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩
  letI : MeasurableSpace Ω := ⊤
  let S : Set Ω := {none}ᶜ
  have hsome : Measurable (some : Fin n → Ω) := fun _ _ => trivial
  let μ : Measure Ω := (2 : ℝ≥0∞)⁻¹ •
    (Measure.dirac none + (n : ℝ≥0∞)⁻¹ • Measure.map some Measure.count)
  have hμapply (s : Set Ω) : μ s = (2 : ℝ≥0∞)⁻¹ *
      (s.indicator 1 none + (n : ℝ≥0∞)⁻¹ * Measure.count (some ⁻¹' s)) := by
    have hs : MeasurableSet s := trivial
    simp only [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' none hs,
      Measure.map_apply hsome hs, smul_eq_mul]
  have hc : (Measure.count : Measure (Fin n)) Set.univ = (n : ℝ≥0∞) := by
    simpa using Measure.count_apply_finset (Finset.univ : Finset (Fin n))
  have hinv : (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.ne_of_gt hnN)) (by simp)
  have huniv : μ Set.univ = 1 := by
    rw [hμapply, Set.preimage_univ, hc, hinv]
    simp only [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  letI : IsProbabilityMeasure μ := ⟨huniv⟩
  have hS : μ S = (2 : ℝ≥0∞)⁻¹ := by
    have hpre : (some : Fin n → Ω) ⁻¹' S = Set.univ := by
      ext i
      simp [S]
    rw [hμapply, hpre, hc, hinv]
    simp [S, Set.indicator]
  have hsingle (i : Fin n) : μ {some i} = (2 : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
    have hpre : (some : Fin n → Ω) ⁻¹' {some i} = {i} := by
      ext j
      simp
    have hcount : (Measure.count : Measure (Fin n)) {i} = 1 := by
      simpa using Measure.count_apply_finset ({i} : Finset (Fin n))
    rw [hμapply, hpre, hcount]
    simp [Set.indicator]
  let X : Fin n → Ω → ℝ := fun i => ({some i} : Set Ω).indicator (fun _ => a)
  refine ⟨n, inferInstance, Ω, inferInstance, μ, inferInstance, X, ?_, ?_⟩
  · intro i
    have hmeas : MeasurableSet ({some i} : Set Ω) := trivial
    have hLp : MemLp (X i) 2 μ :=
      memLp_indicator_const 2 hmeas a (Or.inr (measure_ne_top μ _))
    refine ⟨fun _ _ => trivial, hLp, ?_⟩
    have hsquare : X i ^ 2 = ({some i} : Set Ω).indicator (fun _ => a ^ 2) := by
      funext ω
      change (X i ω) ^ 2 = _
      by_cases h : ω ∈ ({some i} : Set Ω)
      · simp only [X, Set.indicator_of_mem h]
      · simp only [X, Set.indicator_of_notMem h]
        norm_num
    have hratio : a ^ 2 / (n : ℝ) ≤ 1 := (div_le_iff₀ hnr).2 (by simpa using hn.le)
    rw [variance_eq_sub hLp, hsquare, integral_indicator_const _ hmeas]
    refine le_trans (sub_le_self _ (sq_nonneg _)) ?_
    change (μ {some i}).toReal * a ^ 2 ≤ 1
    rw [hsingle, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    norm_num
    calc
      _ = (a ^ 2 / (n : ℝ)) / 2 := by ring
      _ ≤ 1 := by linarith
  · let M : Ω → ℝ := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
    change μ {ω | t < |M ω - ∫ x, M x ∂μ|} = 1
    have hM : M = S.indicator (fun _ => a) := by
      funext ω
      cases ω with
      | none =>
        have hnone (i : Fin n) : X i none = 0 := by simp [X, Set.indicator]
        have hSn : S.indicator (fun _ => a) none = 0 := by simp [S, Set.indicator]
        rw [hSn]
        apply le_antisymm
        · exact Finset.sup'_le _ _ (fun i _ => (hnone i).le)
        · let i : Fin n := ⟨0, hnN⟩
          have hle : X i none ≤ M none :=
            Finset.le_sup' (fun j => X j none) (Finset.mem_univ i)
          simpa only [hnone] using hle
      | some j =>
        have hSj : S.indicator (fun _ => a) (some j) = a := by simp [S, Set.indicator]
        rw [hSj]
        apply le_antisymm
        · apply Finset.sup'_le
          intro i _
          by_cases h : i = j
          · subst i
            simp [X, Set.indicator]
          · have hmem : (some j : Ω) ∉ ({some i} : Set Ω) := by simpa using Ne.symm h
            simpa only [X, Set.indicator_of_notMem hmem] using ha
        · have hle : X j (some j) ≤ M (some j) :=
            Finset.le_sup' (fun i => X i (some j)) (Finset.mem_univ j)
          have hdiag : X j (some j) = a := by simp [X]
          simpa only [hdiag] using hle
    have hmean : (∫ x, M x ∂μ) = a / 2 := by
      rw [hM, integral_indicator_const _ (show MeasurableSet S from trivial)]
      change (μ S).toReal * a = a / 2
      rw [hS, ENNReal.toReal_inv]
      norm_num
      ring
    rw [hmean]
    have htail : {ω | t < |M ω - a / 2|} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      cases ω with
      | none =>
        have hz : M none = 0 := by simp [hM, S, Set.indicator]
        rw [hz]
        have hh := neg_le_abs ((0 : ℝ) - a / 2)
        dsimp [a] at hh ⊢
        linarith
      | some j =>
        have hz : M (some j) = a := by simp [hM, S, Set.indicator]
        rw [hz]
        have hh := le_abs_self (a - a / 2)
        dsimp [a] at hh ⊢
        linarith
    rw [htail, huniv]
