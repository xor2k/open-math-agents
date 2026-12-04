import OMAStatements.S_mo_441934

open OMA.S_mo_441934
open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace OMA.Mo441934

lemma algebra_approx {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {C : Set (Set X)} (hC : IsSetAlgebra C)
    (hgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace X›)
    {s : Set X} (hs : MeasurableSet s) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ t ∈ C, μ (symmDiff s t) < ε := by
  let P (s : Set X) := ∀ δ : ℝ≥0∞, 0 < δ → ∃ t ∈ C, μ (symmDiff s t) < δ
  have hc (s : Set X) (hs : s ∈ C) : P s := by
    intro δ hδ
    exact ⟨s, hs, by simpa using hδ⟩
  have hu {s t : Set X} (hs : P s) (ht : P t) : P (s ∪ t) := by
    intro δ hδ
    have hh : 0 < δ / 2 := by simp [pos_iff_ne_zero, hδ.ne']
    obtain ⟨a, ha, hsa⟩ := hs (δ / 2) hh
    obtain ⟨b, hb, htb⟩ := ht (δ / 2) hh
    refine ⟨a ∪ b, hC.union_mem ha hb, ?_⟩
    calc
      _ ≤ μ (symmDiff s a ∪ symmDiff t b) := measure_mono (by
        intro x hx
        simp only [symmDiff_def, sup_eq_union, mem_union, Set.mem_sdiff] at hx ⊢
        tauto)
      _ ≤ μ (symmDiff s a) + μ (symmDiff t b) := measure_union_le _ _
      _ < δ := by
        rw [← ENNReal.add_halves δ]
        exact ENNReal.add_lt_add hsa htb
  have hP : P s := by
    refine MeasurableSpace.generateFrom_induction C (fun t _ => P t) ?_ ?_ ?_ ?_ s ?_
    · intro t ht _
      exact hc t ht
    · exact hc ∅ hC.empty_mem
    · intro t _ ht δ hδ
      obtain ⟨a, ha, hta⟩ := ht δ hδ
      refine ⟨aᶜ, hC.compl_mem ha, ?_⟩
      convert hta using 2
      ext x
      simp only [symmDiff_def, sup_eq_union, mem_union, Set.mem_sdiff, mem_compl_iff]
      tauto
    · intro t ht hpt δ hδ
      have ht' : ∀ i, MeasurableSet (t i) := fun i => hgen ▸ ht i
      let u : ℕ → Set X := fun n => ⋃ i < n, t i
      have um (n : ℕ) : MeasurableSet (u n) :=
        MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ht' i
      have ule (n : ℕ) : u n ⊆ ⋃ i, t i := by
        intro x hx
        simp only [u, mem_iUnion] at hx ⊢
        obtain ⟨i, _, hi⟩ := hx
        exact ⟨i, hi⟩
      have up (n : ℕ) : P (u n) := by
        induction n with
        | zero => simpa [u] using hc ∅ hC.empty_mem
        | succ n ih =>
          have eq : u (n + 1) = u n ∪ t n := by
            ext x
            simp only [u, mem_iUnion, mem_union]
            constructor
            · rintro ⟨i, hi, hx⟩
              by_cases h : i < n
              · exact Or.inl ⟨i, h, hx⟩
              · obtain rfl : i = n := by omega
                exact Or.inr hx
            · rintro (⟨i, hi, hx⟩ | hx)
              · exact ⟨i, by omega, hx⟩
              · exact ⟨n, by omega, hx⟩
          rw [eq]
          exact hu ih (hpt n)
      let v : ℕ → Set X := fun n => (⋃ i, t i) \ u n
      have vi : (⋂ n, v n) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h0 := mem_iInter.mp hx 0
        obtain ⟨i, hi⟩ := mem_iUnion.mp h0.1
        exact (mem_iInter.mp hx (i + 1)).2 (by
          simp only [u, mem_iUnion]
          exact ⟨i, by omega, hi⟩)
      have va : Antitone v := by
        intro a b hab x hx
        refine ⟨hx.1, fun h => hx.2 ?_⟩
        simp only [u, mem_iUnion] at h ⊢
        obtain ⟨i, hi, hx'⟩ := h
        exact ⟨i, by omega, hx'⟩
      have lim := tendsto_measure_iInter_atTop (μ := μ)
        (fun n => ((MeasurableSet.iUnion ht').diff (um n)).nullMeasurableSet)
        va ⟨0, measure_ne_top _ _⟩
      rw [vi, measure_empty] at lim
      have hh : 0 < δ / 2 := by simp [pos_iff_ne_zero, hδ.ne']
      obtain ⟨n, hn⟩ := ((tendsto_order.mp lim).2 _ hh).exists
      obtain ⟨a, ha, hta⟩ := up n (δ / 2) hh
      refine ⟨a, ha, ?_⟩
      have eq : symmDiff (⋃ i, t i) (u n) = v n := by
        ext x
        simp only [symmDiff_def, sup_eq_union, v, Set.mem_sdiff, mem_union]
        exact ⟨fun h => h.elim id fun h' => (h'.2 (ule n h'.1)).elim, Or.inl⟩
      calc
        _ ≤ μ (symmDiff (⋃ i, t i) (u n) ∪ symmDiff (u n) a) :=
          measure_mono (symmDiff_triangle _ _ _)
        _ ≤ μ (symmDiff (⋃ i, t i) (u n)) + μ (symmDiff (u n) a) := measure_union_le _ _
        _ < δ := by
          rw [eq, ← ENNReal.add_halves δ]
          exact ENNReal.add_lt_add hn hta
    · rw [hgen]
      exact hs
  exact hP ε hε

open Classical in
noncomputable def labels {X : Type*} (a b : Set X) (x : X) : Fin 3 :=
  if x ∈ a then 0 else if x ∈ b then 1 else 2

lemma measurable_labels {X : Type*} [MeasurableSpace X] {a b : Set X}
    (ha : MeasurableSet a) (hb : MeasurableSet b) : Measurable (labels a b) := by
  classical
  exact Measurable.ite ha measurable_const (Measurable.ite hb measurable_const measurable_const)

lemma labels_agree {X : Type*} {g : X → Fin 3} {a b : Set X} {x : X}
    (ha : x ∉ symmDiff (g ⁻¹' {0}) a) (hb : x ∉ symmDiff (g ⁻¹' {1}) b) :
    labels a b x = g x := by
  classical
  simp only [symmDiff_def, sup_eq_union, mem_union, Set.mem_sdiff, mem_preimage, mem_singleton_iff] at ha hb
  generalize he : g x = i at ha hb ⊢
  fin_cases i <;> simp_all [labels]

lemma exists_family (d : ℕ) :
    ∃ g : ℕ → (Fin d → ℝ) → Fin 3, (∀ j, Measurable (g j)) ∧
      ∀ (ρ : Measure ((Fin d → ℝ) × Fin 3)) [IsProbabilityMeasure ρ]
        (f : (Fin d → ℝ) → Fin 3), Measurable f → ∀ ε : ℝ, 0 < ε →
        ∃ j, risk ρ (g j) < risk ρ f + ε := by
  classical
  let X := Fin d → ℝ
  let C := MeasurableSpace.countableGeneratingSet X
  let A := generateSetAlgebra C
  have ha : IsSetAlgebra A := isSetAlgebra_generateSetAlgebra
  have hg : MeasurableSpace.generateFrom A = (inferInstance : MeasurableSpace X) :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have am {s : Set X} (hs : s ∈ A) : MeasurableSet s := by
    have hh : @MeasurableSet X (MeasurableSpace.generateFrom A) s :=
      MeasurableSpace.GenerateMeasurable.basic s hs
    rw [hg] at hh
    exact hh
  have ac : A.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  obtain ⟨e, he⟩ := (ac.prod ac).exists_eq_range ⟨(∅, ∅), ha.empty_mem, ha.empty_mem⟩
  have em (j : ℕ) : (e j).1 ∈ A ∧ (e j).2 ∈ A := by
    have h : e j ∈ A ×ˢ A := by rw [he]; exact mem_range_self j
    exact h
  refine ⟨fun j => labels (e j).1 (e j).2, fun j => measurable_labels (am (em j).1) (am (em j).2), ?_⟩
  intro ρ hρ f hf ε hε
  let μ := Measure.map (Prod.fst : X × Fin 3 → X) ρ
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let δ := ENNReal.ofReal (ε / 2)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨a, hA, hsa⟩ := algebra_approx μ ha hg (hf (MeasurableSet.singleton 0)) δ hδ
  obtain ⟨b, hB, hsb⟩ := algebra_approx μ ha hg (hf (MeasurableSet.singleton 1)) δ hδ
  have hh : (a, b) ∈ A ×ˢ A := ⟨hA, hB⟩
  rw [he] at hh
  obtain ⟨j, hj⟩ := hh
  refine ⟨j, ?_⟩
  change risk ρ (labels (e j).1 (e j).2) < _
  rw [hj]
  let S := symmDiff (f ⁻¹' {0}) a
  let T := symmDiff (f ⁻¹' {1}) b
  have mS : MeasurableSet S := (hf (MeasurableSet.singleton 0)).symmDiff (am hA)
  have mT : MeasurableSet T := (hf (MeasurableSet.singleton 1)).symmDiff (am hB)
  have hsub : {p : X × Fin 3 | labels a b p.1 ≠ p.2} ⊆
      {p : X × Fin 3 | f p.1 ≠ p.2} ∪ (Prod.fst ⁻¹' S ∪ Prod.fst ⁻¹' T) := by
    intro p hp
    by_cases hS : p.1 ∈ S
    · exact Or.inr (Or.inl hS)
    by_cases hT : p.1 ∈ T
    · exact Or.inr (Or.inr hT)
    exact Or.inl (fun h => hp ((labels_agree hS hT).trans h))
  have hs' : ρ.real (Prod.fst ⁻¹' S) < ε / 2 := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst mS]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ S)).mp hsa
  have ht' : ρ.real (Prod.fst ⁻¹' T) < ε / 2 := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst mT]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ T)).mp hsb
  have h1 := measureReal_mono (μ := ρ) hsub
  have h2 := measureReal_union_le (μ := ρ) {p : X × Fin 3 | f p.1 ≠ p.2}
    (Prod.fst ⁻¹' S ∪ Prod.fst ⁻¹' T)
  have h3 := measureReal_union_le (μ := ρ) (Prod.fst ⁻¹' S) (Prod.fst ⁻¹' T)
  change ρ.real {p : X × Fin 3 | labels a b p.1 ≠ p.2} <
    ρ.real {p : X × Fin 3 | f p.1 ≠ p.2} + ε
  linarith

noncomputable def loss {α : Type*} (g : α → Fin 3) : α × Fin 3 → ℝ :=
  {p | g p.1 ≠ p.2}.indicator 1

lemma measurable_loss {α : Type*} [MeasurableSpace α] {g : α → Fin 3} (hg : Measurable g) :
    Measurable (loss g) :=
  measurable_const.indicator (measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd).compl

lemma loss_bound {α : Type*} (g : α → Fin 3) (z : α × Fin 3) : ‖loss g z‖ ≤ 1 := by
  classical
  by_cases h : g z.1 = z.2 <;> simp [loss, h]

noncomputable def score {Z : Type*} {n : ℕ} (L : Z → ℝ) (D : Fin n → Z) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, L (D i)

lemma measurable_score {Z : Type*} [MeasurableSpace Z] {n : ℕ} {L : Z → ℝ}
    (hL : Measurable L) : Measurable (score (n := n) L) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => hL.comp (measurable_pi_apply i))

lemma score_mean {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {L : Z → ℝ} (hL : Measurable L) (hb : ∀ z, ‖L z‖ ≤ 1) {n : ℕ} (hn : 0 < n) :
    ∫ D, score (n := n) L D ∂(Measure.pi fun _ : Fin n => ρ) = ∫ z, L z ∂ρ := by
  let μ := Measure.pi fun _ : Fin n => ρ
  have hi : ∀ i : Fin n, Integrable (fun D : Fin n → Z => L (D i)) μ := fun i =>
    Integrable.of_bound (hL.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun D => hb (D i))
  have hm (i : Fin n) : Measure.map (Function.eval i) μ = ρ := by
    classical
    simp [μ, Measure.pi_map_eval]
  have he (i : Fin n) : ∫ D : Fin n → Z, L (D i) ∂μ = ∫ z, L z ∂ρ := by
    rw [← hm i]
    exact (integral_map (measurable_pi_apply i).aemeasurable hL.aestronglyMeasurable).symm
  change (∫ D, (n : ℝ)⁻¹ * ∑ i : Fin n, L (D i) ∂μ) = _
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [he]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hn']

open ProbabilityTheory

lemma score_error {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {L : Z → ℝ} (hL : Measurable L) (hb : ∀ z, ‖L z‖ ≤ 1) {n : ℕ} (hn : 0 < n) :
    ∫ D, (score (n := n) L D - ∫ z, L z ∂ρ) ^ 2 ∂(Measure.pi fun _ : Fin n => ρ) ≤
      (n : ℝ)⁻¹ := by
  let μ := Measure.pi fun _ : Fin n => ρ
  have hvar : variance L ρ ≤ 1 := by
    refine (variance_le_expectation_sq hL.aestronglyMeasurable).trans ?_
    have hb' (z : Z) : L z ^ 2 ≤ 1 := by
      have hh := abs_le.mp (by simpa [Real.norm_eq_abs] using hb z)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith : 0 ≤ 1 + L z)]
    have hi : Integrable (L ^ 2) ρ := by
      change Integrable (fun z => L z ^ 2) ρ
      apply Integrable.of_bound (hL.pow_const 2).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun z => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (L z))] using hb' z
    calc
      _ ≤ ∫ _ : Z, (1 : ℝ) ∂ρ := integral_mono hi (integrable_const _) hb'
      _ = 1 := by simp
  have hLp : MemLp L 2 ρ :=
    MemLp.of_bound hL.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  have he := variance_eq_integral (μ := μ) (measurable_score (n := n) hL).aemeasurable
  rw [score_mean hL hb hn] at he
  change (∫ D, (score L D - ∫ z, L z ∂ρ) ^ 2 ∂μ) ≤ _
  rw [← he]
  change variance (fun D : Fin n → Z => (n : ℝ)⁻¹ * ∑ i, L (D i)) μ ≤ _
  have hs : (fun D : Fin n → Z => ∑ i, L (D i)) = ∑ i : Fin n, (fun D : Fin n → Z => L (D i)) := by
    ext D
    simp [Finset.sum_apply]
  rw [variance_const_mul, hs, variance_sum_pi (fun _ => hLp)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _ : Fin n, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hvar) (sq_nonneg _)
    _ = _ := by simp; field_simp

noncomputable def best (s : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if s (k + 1) ≤ s (best s k) then k + 1 else best s k

lemma best_le (s : ℕ → ℝ) (k : ℕ) : best s k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [best]; split <;> omega

lemma best_min (s : ℕ → ℝ) (k j : ℕ) (hj : j ≤ k) : s (best s k) ≤ s j := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact le_rfl
  | succ k ih =>
    rw [best]
    split <;> rename_i h
    · by_cases hj' : j ≤ k
      · exact h.trans (ih hj')
      · obtain rfl : j = k + 1 := by omega
        exact le_rfl
    · by_cases hj' : j ≤ k
      · exact ih hj'
      · obtain rfl : j = k + 1 := by omega
        exact (lt_of_not_ge h).le

lemma measurable_lookup {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {i : α → ℕ} (hi : Measurable i) {g : ℕ → α → β} (hg : ∀ j, Measurable (g j)) :
    Measurable (fun x => g (i x) x) := by
  intro t ht
  have eq : (fun x => g (i x) x) ⁻¹' t = ⋃ j, (i ⁻¹' {j}) ∩ (g j ⁻¹' t) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hx => ⟨i x, rfl, hx⟩, fun ⟨j, hj, hx⟩ => hj ▸ hx⟩
  rw [eq]
  exact MeasurableSet.iUnion fun j => (hi (MeasurableSet.singleton j)).inter (hg j ht)

lemma measurable_best {α : Type*} [MeasurableSpace α] {s : ℕ → α → ℝ}
    (hs : ∀ j, Measurable (s j)) (k : ℕ) :
    Measurable (fun x => best (fun j => s j x) k) := by
  classical
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [best]
    exact Measurable.ite (measurableSet_le (hs (k + 1)) (measurable_lookup ih hs))
      measurable_const ih

lemma score_norm_le {Z : Type*} {L : Z → ℝ} (hb : ∀ z, ‖L z‖ ≤ 1) {n : ℕ}
    (hn : 0 < n) (D : Fin n → Z) : ‖score L D‖ ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [score, norm_mul, Real.norm_eq_abs ((n : ℝ)⁻¹), abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i, ‖L (D i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb (D i)) (by positivity)
    _ = 1 := by simp [hn'.ne']

lemma add_error_bound (x δ : ℝ) (hδ : 0 < δ) :
    x ≤ δ + δ⁻¹ * x ^ 2 := by
  apply (mul_le_mul_iff_left₀ hδ).mp
  have he : (δ + δ⁻¹ * x ^ 2) * δ = δ ^ 2 + x ^ 2 := by
    field_simp
    <;> ring
  rw [he]
  nlinarith [sq_nonneg (δ - x), sq_nonneg δ, sq_nonneg x]

lemma risk_bounds {d : ℕ} (ρ : Measure ((Fin d → ℝ) × Fin 3)) [IsProbabilityMeasure ρ]
    (g : (Fin d → ℝ) → Fin 3) : 0 ≤ risk ρ g ∧ risk ρ g ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

noncomputable def train {d : ℕ} (g : ℕ → (Fin d → ℝ) → Fin 3) (n : ℕ)
    (D : Fin n → (Fin d → ℝ) × Fin 3) : ℕ :=
  best (fun j => score (loss (g j)) D) n.sqrt

lemma measurable_train {d n : ℕ} {g : ℕ → (Fin d → ℝ) → Fin 3}
    (hg : ∀ j, Measurable (g j)) : Measurable (train g n) :=
  measurable_best (fun j => measurable_score (measurable_loss (hg j))) _

lemma integrable_train {d n : ℕ} {g : ℕ → (Fin d → ℝ) → Fin 3}
    (hg : ∀ j, Measurable (g j)) (ρ : Measure ((Fin d → ℝ) × Fin 3)) [IsProbabilityMeasure ρ] :
    Integrable (fun D => risk ρ (g (train g n D))) (Measure.pi fun _ : Fin n => ρ) := by
  apply Integrable.of_bound
    ((measurable_of_countable (fun j => risk ρ (g j))).comp (measurable_train hg)).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun D => by
    change ‖risk ρ (g (train g n D))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (risk_bounds ρ _).1]
    exact (risk_bounds ρ _).2

lemma train_bound {d n j : ℕ} {g : ℕ → (Fin d → ℝ) → Fin 3}
    (hg : ∀ j, Measurable (g j)) (ρ : Measure ((Fin d → ℝ) × Fin 3)) [IsProbabilityMeasure ρ]
    (hn : 0 < n) (hj : j ≤ n.sqrt) (δ : ℝ) (hδ : 0 < δ) :
    (∫ D, risk ρ (g (train g n D)) ∂(Measure.pi fun _ : Fin n => ρ)) ≤
      risk ρ (g j) + 2 * δ + (2 * δ⁻¹) * ((n.sqrt : ℝ) + 1) * (n : ℝ)⁻¹ := by
  let μ := Measure.pi fun _ : Fin n => ρ
  let r := fun j => risk ρ (g j)
  let S := fun j => score (n := n) (loss (g j))
  let E := fun j D => (S j D - r j) ^ 2
  let F : Finset ℕ := Finset.range (n.sqrt + 1)
  have Ei (i : ℕ) : Integrable (E i) μ := by
    apply Integrable.of_bound (((measurable_score (measurable_loss (hg i))).sub
      (measurable_const (a := r i))).pow_const 2).aestronglyMeasurable 4
    apply Filter.Eventually.of_forall
    intro D
    have h1 := score_norm_le (loss_bound (g i)) hn D
    have hr : ‖r i‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (risk_bounds ρ _).1]
      exact (risk_bounds ρ _).2
    have h2 := norm_sub_le (S i D) (r i)
    have h3 : ‖S i D - r i‖ ≤ 2 := by linarith
    have h4 : 0 ≤ ‖S i D - r i‖ := norm_nonneg _
    change ‖(S i D - r i) ^ 2‖ ≤ 4
    rw [norm_pow]
    nlinarith
  have Eb (i : ℕ) : (∫ D, E i D ∂μ) ≤ (n : ℝ)⁻¹ := by
    have hr : ∫ z, loss (g i) z ∂ρ = r i := by
      exact integral_indicator_one
        (measurableSet_eq_fun ((hg i).comp measurable_fst) measurable_snd).compl
    have h := score_error (ρ := ρ) (measurable_loss (hg i)) (loss_bound (g i)) hn
    rw [hr] at h
    exact h
  have point (D : Fin n → (Fin d → ℝ) × Fin 3) :
      r (train g n D) ≤ r j + 2 * δ + (2 * δ⁻¹) * ∑ i ∈ F, E i D := by
    let a := train g n D
    have ha : a ∈ F := Finset.mem_range.mpr (Nat.lt_succ_of_le (best_le _ _))
    have hj' : j ∈ F := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hmin : S a D ≤ S j D := best_min (fun i => S i D) n.sqrt j hj
    have hE (i : ℕ) (hi : i ∈ F) : E i D ≤ ∑ l ∈ F, E l D :=
      Finset.single_le_sum (f := fun l => E l D) (fun l _ => sq_nonneg (S l D - r l)) hi
    have h1 := add_error_bound (r a - S a D) δ hδ
    have h2 := add_error_bound (S j D - r j) δ hδ
    have heq : (r a - S a D) ^ 2 = E a D := by dsimp [E]; ring
    rw [heq] at h1
    change S j D - r j ≤ δ + δ⁻¹ * E j D at h2
    have hc : 0 ≤ δ⁻¹ := by positivity
    have h3 := mul_le_mul_of_nonneg_left (hE a ha) hc
    have h4 := mul_le_mul_of_nonneg_left (hE j hj') hc
    change r a ≤ _
    linarith
  have iF : Integrable (fun D => ∑ i ∈ F, E i D) μ :=
    integrable_finsetSum _ (fun i _ => Ei i)
  have hsum : (∑ i ∈ F, ∫ D, E i D ∂μ) ≤ ((n.sqrt : ℝ) + 1) * (n : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _ ∈ F, (n : ℝ)⁻¹ := Finset.sum_le_sum fun i _ => Eb i
      _ = _ := by simp [F, nsmul_eq_mul, Nat.cast_add]
  calc
    _ ≤ ∫ D, (r j + 2 * δ + (2 * δ⁻¹) * ∑ i ∈ F, E i D) ∂μ :=
      integral_mono (integrable_train hg ρ)
        ((integrable_const _).add (iF.const_mul _)) point
    _ = r j + 2 * δ + (2 * δ⁻¹) * ∑ i ∈ F, ∫ D, E i D ∂μ := by
      rw [integral_add (integrable_const _) (iF.const_mul _), integral_const_mul,
        integral_finsetSum _ (fun i _ => Ei i)]
      simp
    _ ≤ r j + 2 * δ + (2 * δ⁻¹) * (((n.sqrt : ℝ) + 1) * (n : ℝ)⁻¹) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by ring

lemma small_term {n m : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hm : 16 / (δ * ε) < (m : ℝ)) (hkm : m ≤ n.sqrt) (hk : 1 ≤ n.sqrt) :
    (2 * δ⁻¹) * ((n.sqrt : ℝ) + 1) * (n : ℝ)⁻¹ ≤ ε / 4 := by
  let k : ℝ := (n.sqrt : ℝ)
  have hk1 : 1 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hsq : k * k ≤ (n : ℝ) := by dsimp [k]; exact_mod_cast Nat.sqrt_le n
  have hn : 0 < (n : ℝ) := by nlinarith
  have hm' : (m : ℝ) ≤ k := by dsimp [k]; exact_mod_cast hkm
  have hsmall : (k + 1) * (n : ℝ)⁻¹ ≤ 2 * k⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hn hk0]
    nlinarith
  have hmul := (div_lt_iff₀ (mul_pos hδ hε)).mp (hm.trans_le hm')
  calc
    _ = (2 * δ⁻¹) * ((k + 1) * (n : ℝ)⁻¹) := by dsimp [k]; ring
    _ ≤ (2 * δ⁻¹) * (2 * k⁻¹) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = 4 / (δ * k) := by field_simp <;> norm_num
    _ ≤ ε / 4 := (div_le_iff₀ (mul_pos hδ hk0)).mpr (by nlinarith)

end OMA.Mo441934

open OMA.Mo441934

theorem OMA.solution : type_of% @OMA.S_mo_441934.main := by
  intro d
  obtain ⟨g, hg, hdense⟩ := exists_family d
  refine ⟨fun n D => g (train g n D), ?_, ?_⟩
  · intro n
    exact measurable_lookup ((measurable_train hg).comp measurable_fst)
      (fun j => (hg j).comp measurable_snd)
  intro ρ hρ
  let G := {f : (Fin d → ℝ) → Fin 3 // Measurable f}
  have : Nonempty G := ⟨⟨g 0, hg 0⟩⟩
  have hb : BddBelow (range fun f : G => risk ρ f.1) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; exact (risk_bounds ρ _).1⟩
  have hlo (n : ℕ) :
      bayesRisk ρ ≤ ∫ D, risk ρ (g (train g n D)) ∂(Measure.pi fun _ : Fin n => ρ) := by
    calc
      _ = ∫ _ : (Fin n → (Fin d → ℝ) × Fin 3), bayesRisk ρ ∂(Measure.pi fun _ : Fin n => ρ) := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_train hg ρ)
        (fun D => ciInf_le hb (⟨g (train g n D), hg _⟩ : G))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun n => by linarith [hlo n]
  · intro ε hε
    have hex : ∃ f : G, risk ρ f.1 < bayesRisk ρ + ε / 4 := by
      by_contra! h
      have hh : bayesRisk ρ + ε / 4 ≤ bayesRisk ρ := le_ciInf h
      linarith
    obtain ⟨f, hf⟩ := hex
    obtain ⟨j, hj⟩ := hdense ρ f.1 f.2 (ε / 4) (by linarith)
    let δ := ε / 8
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (16 / (δ * ε))
    let N := max (max j m) 1
    refine eventually_atTop.2 ⟨N * N, fun n hn => ?_⟩
    have hk : N ≤ n.sqrt := Nat.le_sqrt.mpr hn
    have hjk : j ≤ n.sqrt := (le_max_left j m).trans ((le_max_left (max j m) 1).trans hk)
    have hmk : m ≤ n.sqrt := (le_max_right j m).trans ((le_max_left (max j m) 1).trans hk)
    have hk1 : 1 ≤ n.sqrt := (le_max_right (max j m) 1).trans hk
    have hn0 : 0 < n := by have := Nat.le_sqrt.mp hk1; omega
    have hu := train_bound hg ρ hn0 hjk δ hδ
    have ht := small_term hδ hε hm hmk hk1
    dsimp [δ] at hu ht
    linarith
