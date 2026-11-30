import OMAStatements.S_mo_400841
import Mathlib

open MeasureTheory Set

namespace H400841
open OMA.S_mo_400841


lemma nc1 : ¬ Countable (ℕ → ℕ) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := hg (fun n => g n n + 1)
  have := congrFun hn n
  omega

lemma nc2 : ¬ Countable I := by
  intro h
  have hc : (Icc (0 : ℝ) 1).Countable := Set.countable_coe_iff.1 h
  have := hc.measure_zero (volume : Measure ℝ)
  rw [Real.volume_Icc] at this
  norm_num at this

def S (n : ℕ) (τ : ℕ → ℕ) : Set (ℕ → ℕ) := {α | ∀ i < n, α i ≤ τ i}

def K (τ : ℕ → ℕ) : Set (ℕ → ℕ) := {α | ∀ i, α i ≤ τ i}

lemma K_compact (τ : ℕ → ℕ) : IsCompact (K τ) := by
  have : K τ = Set.pi univ (fun i => Iic (τ i)) := by ext α; simp [K, Pi.le_def]
  rw [this]
  exact isCompact_univ_pi (fun i => (Set.finite_Iic (τ i)).isCompact)

lemma key_cpt {X : Type} [MetricSpace X] (f : (ℕ → ℕ) → X) (hf : Continuous f) (σ : ℕ → ℕ) (x : X)
    (hx : ∀ n, x ∈ closure (f '' S n σ)) : x ∈ f '' K σ := by
  have hp : ∀ n : ℕ, ∃ α ∈ S n σ, dist (f α) x < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, ⟨α, hα, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨α, hα, by rw [dist_comm]; exact hy⟩
  choose α hαS hαd using hp
  let M : ℕ → ℕ := fun i => max (σ i) ((Finset.range (i + 1)).sup (fun n => α n i))
  have hQ : ∀ n, α n ∈ Set.pi univ (fun i => Iic (M i)) := by
    intro n i _
    simp only [mem_Iic, M]
    by_cases h : i < n
    · exact le_max_of_le_left (hαS n i h)
    · apply le_max_of_le_right
      exact Finset.le_sup (f := fun n => α n i) (Finset.mem_range.2 (by omega))
  have hc : IsCompact (Set.pi univ (fun i => Iic (M i))) :=
    isCompact_univ_pi (fun i => (Set.finite_Iic (M i)).isCompact)
  obtain ⟨a, -, φ, hφ, hlim⟩ := hc.tendsto_subseq hQ
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hi : Filter.Tendsto (fun n => α (φ n) i) Filter.atTop (nhds (a i)) :=
      ((continuous_apply i).tendsto a).comp hlim
    rw [nhds_discrete, Filter.tendsto_pure] at hi
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hi.and (Filter.eventually_ge_atTop (i + 1)))
    have h1 := (hN N le_rfl).1
    have h2 : i < φ N := lt_of_lt_of_le (Nat.lt_succ_self i)
      ((hN N le_rfl).2.trans (hφ.id_le N))
    rw [← h1]
    exact hαS (φ N) i h2
  · have h1 : Filter.Tendsto (fun n => f (α (φ n))) Filter.atTop (nhds (f a)) :=
      (hf.tendsto a).comp hlim
    have h2 : Filter.Tendsto (fun n => f (α (φ n))) Filter.atTop (nhds x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h3 : Filter.Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact squeeze_zero (fun n => dist_nonneg) (fun n => (hαd (φ n)).le) h3
    exact tendsto_nhds_unique h1 h2


noncomputable def t (n : ℕ) : ENNReal := ENNReal.ofReal (1 / 2 + 1 / 2 ^ (n + 2))

lemma t_succ (n : ℕ) : t (n + 1) < t n := by
  unfold t
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have : (1 : ℝ) / 2 ^ (n + 1 + 2) < 1 / 2 ^ (n + 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

lemma t_ge (n : ℕ) : ENNReal.ofReal (1 / 2) ≤ t n := by
  unfold t
  apply ENNReal.ofReal_le_ofReal
  have : (0 : ℝ) ≤ 1 / 2 ^ (n + 2) := by positivity
  linarith

lemma S_union (n : ℕ) (τ : ℕ → ℕ) : S n τ = ⋃ m, S (n + 1) (Function.update τ n m) := by
  ext α
  simp only [S, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨α n, fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin; simp
    · rw [Function.update_of_ne hin]; exact h i (by omega)
  · rintro ⟨m, hm⟩ i hi
    have := hm i (by omega)
    rwa [Function.update_of_ne (by omega)] at this

lemma S_mono (n : ℕ) (τ : ℕ → ℕ) : Monotone (fun m => S (n + 1) (Function.update τ n m)) := by
  intro m m' hmm' α hα i hi
  have := hα i hi
  by_cases hin : i = n
  · subst hin; simp at this ⊢; omega
  · rw [Function.update_of_ne hin] at this ⊢; exact this

lemma step {X : Type} [MeasurableSpace X] (μ : Measure X) (f : (ℕ → ℕ) → X) (n : ℕ) (τ : ℕ → ℕ)
    (h : t n < μ (f '' S n τ)) : ∃ m, t (n + 1) < μ (f '' S (n + 1) (Function.update τ n m)) := by
  rw [S_union, image_iUnion] at h
  have hm : Monotone (fun m => f '' S (n + 1) (Function.update τ n m)) :=
    fun m m' h => image_mono (S_mono n τ h)
  rw [hm.measure_iUnion] at h
  exact lt_iSup_iff.1 ((t_succ n).trans h)

noncomputable def T {X : Type} [MeasurableSpace X] (μ : Measure X) (f : (ℕ → ℕ) → X)
    (h0 : t 0 < μ (f '' S 0 0)) : (n : ℕ) → {τ : ℕ → ℕ // t n < μ (f '' S n τ)}
  | 0 => ⟨0, h0⟩
  | n + 1 => ⟨Function.update (T μ f h0 n).1 n (step μ f n _ (T μ f h0 n).2).choose,
      (step μ f n _ (T μ f h0 n).2).choose_spec⟩

lemma T_agree {X : Type} [MeasurableSpace X] (μ : Measure X) (f : (ℕ → ℕ) → X)
    (h0 : t 0 < μ (f '' S 0 0)) (n i : ℕ) (hi : i < n) :
    (T μ f h0 n).1 i = (T μ f h0 (i + 1)).1 i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hin : i = n
    · subst hin; rfl
    · change Function.update (T μ f h0 n).1 n _ i = _
      rw [Function.update_of_ne hin]
      exact ih (by omega)

lemma exists_sigma (μ : Measure I) [IsFiniteMeasure μ] (f : (ℕ → ℕ) → I) (hf : Continuous f)
    (hA : μ (range f) = 1) : ∃ σ, 0 < μ (f '' K σ) := by
  have h0 : t 0 < μ (f '' S 0 0) := by
    have : S 0 0 = univ := by ext α; simp [S]
    rw [this, image_univ, hA]
    unfold t
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  let σ : ℕ → ℕ := fun i => (T μ f h0 (i + 1)).1 i
  have hS : ∀ n, S n σ = S n (T μ f h0 n).1 := by
    intro n; ext α; simp only [S, mem_ofPred_eq]
    constructor
    · intro h i hi; rw [T_agree μ f h0 n i hi]; exact h i hi
    · intro h i hi; have := h i hi; rw [T_agree μ f h0 n i hi] at this; exact this
  let C : ℕ → Set I := fun n => closure (f '' S n σ)
  have hC : ∀ n, ENNReal.ofReal (1 / 2) ≤ μ (C n) := by
    intro n
    refine (t_ge n).trans ((le_of_lt ?_).trans (measure_mono subset_closure))
    rw [hS]; exact (T μ f h0 n).2
  have hanti : Antitone C := by
    intro n m hnm
    apply closure_mono
    apply image_mono
    intro α hα i hi
    exact hα i (lt_of_lt_of_le hi hnm)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (isClosed_closure.measurableSet).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  have hge : ENNReal.ofReal (1 / 2) ≤ μ (⋂ n, C n) := ge_of_tendsto' hlim hC
  have hsub : (⋂ n, C n) ⊆ f '' K σ := by
    intro x hx
    exact key_cpt f hf σ x (fun n => mem_iInter.1 hx n)
  refine ⟨σ, lt_of_lt_of_le ?_ (hge.trans (measure_mono hsub))⟩
  simp


lemma C_closed (f : (ℕ → ℕ) → I) (hf : Continuous f) :
    IsClosed {p : I × (ℕ → ℕ) | p.1 ∈ f '' K p.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨x, σ⟩ hp
  apply key_cpt f hf σ x
  intro n
  rw [mem_closure_iff_nhds]
  intro U hU
  have hV : ∀ᶠ σ' in nhds σ, ∀ i ∈ {i : ℕ | i < n}, σ' i = σ i := by
    rw [(Set.finite_lt_nat n).eventually_all]
    intro i _
    exact (continuous_apply i).continuousAt.eventually_mem ((isOpen_discrete {σ i}).mem_nhds rfl)
  obtain ⟨⟨x', σ'⟩, ⟨hx', hσ'⟩, ⟨α, hα, hfα⟩⟩ :=
    mem_closure_iff_nhds.1 hp _ (prod_mem_nhds hU hV)
  refine ⟨x', hx', α, fun i hi => ?_, hfα⟩
  have := hσ' i hi
  simp only at this
  rw [← this]
  exact hα i

end H400841

theorem OMA.solution : type_of% @OMA.S_mo_400841.main := by
  intro A hA
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    intro μ _ _ h
    simp at h
  · let e : (ℕ → ℕ) ≃ᵐ OMA.S_mo_400841.I :=
      PolishSpace.measurableEquivOfNotCountable H400841.nc1 H400841.nc2
    let C := {p : OMA.S_mo_400841.I × (ℕ → ℕ) | p.1 ∈ f '' H400841.K p.2}
    let g : OMA.S_mo_400841.I × OMA.S_mo_400841.I → OMA.S_mo_400841.I × (ℕ → ℕ) :=
      fun p => (p.1, e.symm p.2)
    have hg : Measurable g := measurable_fst.prodMk (e.symm.measurable.comp measurable_snd)
    have hmem : ∀ x y, (x, y) ∈ g ⁻¹' C ↔ x ∈ f '' H400841.K (e.symm y) := fun x y => Iff.rfl
    refine ⟨g ⁻¹' C, (H400841.C_closed f hf).measurableSet.preimage hg, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨⟨x, y⟩, h, rfl⟩
        obtain ⟨α, -, rfl⟩ := (hmem x y).1 h
        exact ⟨α, rfl⟩
      · rintro ⟨α, rfl⟩
        refine ⟨(f α, e α), (hmem _ _).2 ⟨α, ?_, rfl⟩, rfl⟩
        rw [MeasurableEquiv.symm_apply_apply]
        intro i; exact le_rfl
    · intro μ _ _ hA
      obtain ⟨σ, hσ⟩ := H400841.exists_sigma μ f hf hA
      refine ⟨e σ, ?_⟩
      have hset : (fun x => (g ⁻¹' C).indicator (fun _ => (1 : ℝ)) (x, e σ)) =
          (f '' H400841.K σ).indicator 1 := by
        ext x
        by_cases hx : x ∈ f '' H400841.K σ
        · rw [indicator_of_mem ((hmem x (e σ)).2 (by rwa [MeasurableEquiv.symm_apply_apply])),
            indicator_of_mem hx]; rfl
        · rw [indicator_of_notMem (fun h => hx (by
              have := (hmem x (e σ)).1 h; rwa [MeasurableEquiv.symm_apply_apply] at this)),
            indicator_of_notMem hx]
      rw [hset, integral_indicator_one ((H400841.K_compact σ).image hf).isClosed.measurableSet]
      exact ENNReal.toReal_pos hσ.ne' (measure_ne_top μ _)
