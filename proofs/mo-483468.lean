import OMAStatements.S_mo_483468
open OMA.S_mo_483468
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators

namespace RecordBounds

def peak {ι : Type*} (s : Set ι) (a : ι) : Set (ι → ℝ) :=
  {x | ∀ b ∈ s, b ≠ a → x b < x a}

lemma peak_measurable {ι : Type*} [Finite ι] (s : Set ι) (a : ι) :
    MeasurableSet (peak s a) := by
  classical
  have he : peak s a = ⋂ b : ι, ⋂ (_ : b ∈ s), ⋂ (_ : b ≠ a), {x | x b < x a} := by
    ext x
    simp [peak]
  rw [he]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply b) (measurable_pi_apply a)

lemma swap_mem {ι : Type*} [DecidableEq ι] {s : Set ι} {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (c : ι) :
    Equiv.swap a b c ∈ s ↔ c ∈ s := by
  by_cases h : c = a
  · subst c
    simp [ha, hb]
  by_cases h' : c = b
  · subst c
    simp [ha, hb]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

lemma peak_perm {ι : Type*} (s : Set ι) (e : Equiv.Perm ι)
    (hs : ∀ b, e b ∈ s ↔ b ∈ s) (a : ι) (x : ι → ℝ) :
    (fun b => x (e b)) ∈ peak s a ↔ x ∈ peak s (e a) := by
  constructor
  · intro h b hb hba
    obtain ⟨c, rfl⟩ := e.surjective b
    exact h c ((hs c).mp hb) (fun hc => hba (congrArg e hc))
  · intro h b hb hba
    exact h (e b) ((hs b).mpr hb) (fun hc => hba (e.injective hc))

lemma perm_measure {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (e : Equiv.Perm ι) (s : Set (ι → ℝ)) (hs : MeasurableSet s) :
    (Measure.pi fun _ : ι => ν) ((fun x b => x (e b)) ⁻¹' s) =
      (Measure.pi fun _ : ι => ν) s := by
  have h := (measurePreserving_piCongrLeft (fun _ : ι => ν) e.symm).measure_preimage hs.nullMeasurableSet
  convert h using 2
  ext x
  change (fun b => x (e b)) ∈ s ↔ (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm) x ∈ s
  have hx : (fun b => x (e b)) = (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm) x := by
    funext b
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hx]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ}

def winner (X : ℕ → Ω → ℝ) (i a : ℕ) : Set Ω :=
  {ω | ∀ b ≤ i, b ≠ a → X b ω < X a ω}

lemma winner_measurable (hm : ∀ i, Measurable (X i)) (i a : ℕ) :
    MeasurableSet (winner X i a) := by
  have he : winner X i a = ⋂ b : ℕ, ⋂ (_ : b ≤ i), ⋂ (_ : b ≠ a),
      {ω | X b ω < X a ω} := by
    ext ω
    simp [winner]
  rw [he]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_lt (hm b) (hm a)

lemma vec_law (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (n : ℕ) :
    Measure.map (fun ω (a : Fin n) => X a ω) μ =
      Measure.pi (fun _ : Fin n => Measure.map (X 0) μ) := by
  rw [(hi.precomp Fin.val_injective).map_fun_eq_pi_map (fun a : Fin n => (hm a).aemeasurable)]
  congr 1
  funext a
  exact (hd a).map_eq

variable [IsProbabilityMeasure μ]

lemma winner_swap (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) {i j a b : ℕ}
    (ha : a ≤ i) (hb : b ≤ i) (hij : i ≤ j) :
    μ (winner X i a) = μ (winner X i b) ∧
      (i < j → μ (winner X i a ∩ winner X j j) = μ (winner X i b ∩ winner X j j)) := by
  classical
  let A : Fin (j+1) := ⟨a, by omega⟩
  let B : Fin (j+1) := ⟨b, by omega⟩
  let J : Fin (j+1) := ⟨j, by omega⟩
  let S : Set (Fin (j+1)) := {c | c.val ≤ i}
  let T : Set (Fin (j+1)) := Set.univ
  let e := Equiv.swap A B
  let v (ω : Ω) (c : Fin (j+1)) := X c ω
  let ν := Measure.map (X 0) μ
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hm 0).aemeasurable
  have hv : Measurable v := measurable_pi_lambda _ fun c => hm c
  have heq (s : Set (Fin (j+1) → ℝ)) (hs : MeasurableSet s) :
      μ (v ⁻¹' ((fun x c => x (e c)) ⁻¹' s)) = μ (v ⁻¹' s) := by
    have hs' : MeasurableSet ((fun (x : Fin (j+1) → ℝ) c => x (e c)) ⁻¹' s) :=
      (measurable_pi_lambda _ fun c => measurable_pi_apply (e c)) hs
    rw [← Measure.map_apply hv hs', ← Measure.map_apply hv hs, vec_law hm hi hd]
    exact perm_measure ν e s hs
  have hp (k c : ℕ) (hk : k ≤ j) (hc : c ≤ j) :
      v ⁻¹' peak {d | d.val ≤ k} (⟨c, by omega⟩ : Fin (j+1)) = winner X k c := by
    ext ω
    constructor
    · intro h d hd' hdc
      exact h (⟨d, by omega⟩ : Fin (j+1)) hd' (fun h' => hdc (congrArg Fin.val h'))
    · intro h d hd' hdc
      exact h d hd' (fun h' => hdc (Fin.ext h'))
  have hA : v ⁻¹' peak S A = winner X i a := hp i a hij (ha.trans hij)
  have hB : v ⁻¹' peak S B = winner X i b := hp i b hij (hb.trans hij)
  have hJ : v ⁻¹' peak T J = winner X j j := by
    have hT : T = {d : Fin (j+1) | d.val ≤ j} := by
      ext d
      simp only [T, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
      omega
    rw [hT]
    exact hp j j le_rfl le_rfl
  have hswap : (fun (x : Fin (j+1) → ℝ) c => x (e c)) ⁻¹' peak S A = peak S B := by
    ext x
    change (fun c => x (e c)) ∈ peak S A ↔ x ∈ peak S B
    rw [peak_perm S e (swap_mem (s := S) (show A ∈ S from ha) (show B ∈ S from hb))]
    simp [e]
  constructor
  · have h := heq (peak S A) (peak_measurable S A)
    rw [hswap, hB, hA] at h
    exact h.symm
  · intro hlt
    have hfix : e J = J := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have := congrArg Fin.val h
        change j = a at this
        omega
      · intro h
        have := congrArg Fin.val h
        change j = b at this
        omega
    have hswapJ : (fun (x : Fin (j+1) → ℝ) c => x (e c)) ⁻¹' peak T J = peak T J := by
      ext x
      change (fun c => x (e c)) ∈ peak T J ↔ x ∈ peak T J
      rw [peak_perm T e (by simp [T]), hfix]
    have h := heq (peak S A ∩ peak T J) ((peak_measurable S A).inter (peak_measurable T J))
    rw [Set.preimage_inter, hswap, hswapJ, Set.preimage_inter, Set.preimage_inter, hA, hB, hJ] at h
    exact h.symm

lemma no_ties (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hn : ∀ x : ℝ, μ {ω | X 0 ω = x} = 0) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) := by
  have ha : ∀ i j : ℕ, ∀ᵐ ω ∂μ, X i ω = X j ω → i = j := by
    intro i j
    by_cases h : i = j
    · exact ae_of_all _ fun _ _ => h
    rw [ae_iff]
    simp only [h, imp_false, not_not]
    let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    change μ ((fun ω => (X i ω, X j ω)) ⁻¹' D) = 0
    rw [← Measure.map_apply ((hm i).prodMk (hm j)) hD,
      (hi.indepFun h).map_prod_eq_prod_map_map (hm i).aemeasurable (hm j).aemeasurable,
      (hd j).map_eq]
    let : IsProbabilityMeasure (Measure.map (X 0) μ) :=
      Measure.isProbabilityMeasure_map (hm 0).aemeasurable
    rw [Measure.prod_apply hD]
    have hz (x : ℝ) : Measure.map (X 0) μ (Prod.mk x ⁻¹' D) = 0 := by
      have he : Prod.mk x ⁻¹' D = {x} := by
        ext y
        change (x = y) ↔ y = x
        exact eq_comm
      rw [he, Measure.map_apply (hm 0) (measurableSet_singleton x)]
      exact hn x
    simp [hz]
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr (ha i)

lemma winner_partition (hm : ∀ i, Measurable (X i))
    (ht : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω))
    (i : ℕ) (B : Set Ω) (hB : MeasurableSet B)
    (he : ∀ a ≤ i, μ.real (winner X i a ∩ B) = μ.real (winner X i i ∩ B)) :
    μ.real (winner X i i ∩ B) = μ.real B / ((i : ℝ) + 1) := by
  let W (a : Fin (i+1)) := winner X i a ∩ B
  have hdis : Pairwise (Function.onFun Disjoint W) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    have han : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hba := ha.1 b.val (by omega) han.symm
    have hab' := hb.1 a.val (by omega) han
    exact (lt_asymm hba hab')
  have hun : (⋃ a, W a) =ᵐ[μ] B := by
    filter_upwards [ht] with ω hw
    apply propext
    change (ω ∈ ⋃ a, W a) ↔ ω ∈ B
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨a, ha⟩ => ha.2, fun hb => ?_⟩
    obtain ⟨a, ha, ham⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (i+1)))
      (fun a => X a ω) Finset.univ_nonempty
    refine ⟨a, ?_, hb⟩
    intro b hbi hba
    exact lt_of_le_of_ne (ham ⟨b, by omega⟩ (Finset.mem_univ _))
      (fun h => hba (hw h))
  have hs := measureReal_iUnion_fintype (μ := μ) hdis
    (fun a => (winner_measurable hm i a).inter hB)
  have hc : μ.real (⋃ a, W a) = μ.real B :=
    congrArg ENNReal.toReal (measure_congr hun)
  rw [hc] at hs
  have he' (a : Fin (i+1)) : μ.real (W a) = μ.real (winner X i i ∩ B) :=
    he a (by omega)
  simp only [he', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hs
  apply (eq_div_iff (by positivity : (i : ℝ) + 1 ≠ 0)).mpr
  linarith

lemma winner_mean (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ht : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω)) (i : ℕ) :
    μ.real (winner X i i) = ((i : ℝ) + 1)⁻¹ := by
  have hs := winner_partition hm ht i Set.univ MeasurableSet.univ (fun a ha => by
    rw [Set.inter_univ, Set.inter_univ, measureReal_def, measureReal_def,
      (winner_swap hm hi hd ha le_rfl le_rfl).1])
  simpa [one_div] using hs

lemma winner_joint (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ht : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω)) {i j : ℕ} (h : i ≠ j) :
    μ.real (winner X i i ∩ winner X j j) = μ.real (winner X i i) * μ.real (winner X j j) := by
  have hp (a b : ℕ) (hab : a < b) :
      μ.real (winner X a a ∩ winner X b b) =
        μ.real (winner X a a) * μ.real (winner X b b) := by
    rw [winner_mean hm hi hd ht a, mul_comm, ← div_eq_mul_inv]
    exact winner_partition hm ht a _ (winner_measurable hm b b) (fun c hc => by
      rw [measureReal_def, measureReal_def, (winner_swap hm hi hd hc le_rfl hab.le).2 hab])
  rcases lt_or_gt_of_ne h with h | h
  · exact hp i j h
  · rw [Set.inter_comm, mul_comm]
    exact hp j i h

noncomputable def flag (X : ℕ → Ω → ℝ) (i : ℕ) : Ω → ℝ :=
  (winner X i i).indicator 1

noncomputable def total (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ i : Fin n, flag X i.val

lemma flag_memLp (hm : ∀ i, Measurable (X i)) (i : ℕ) :
    MemLp (flag X i) 2 μ := by
  apply MemLp.of_bound
    ((measurable_const.indicator (winner_measurable hm i i)).aestronglyMeasurable) 1
  exact ae_of_all _ fun ω => by
    change ‖flag X i ω‖ ≤ 1
    by_cases h : ω ∈ winner X i i
    · have he : flag X i ω = 1 := Set.indicator_of_mem h _
      rw [he, norm_one]
    · have he : flag X i ω = 0 := Set.indicator_of_notMem h _
      rw [he, norm_zero]
      norm_num

lemma total_memLp (hm : ∀ i, Measurable (X i)) (n : ℕ) :
    MemLp (total X n) 2 μ := by
  unfold total
  exact memLp_finsetSum' _ (fun i _ => flag_memLp hm i.val)

lemma total_expectation (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ht : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω)) (n : ℕ) :
    (∫ ω, total X n ω ∂μ) = (harmonic n : ℝ) := by
  simp only [total, Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (flag_memLp (μ := μ) hm i.val).integrable (by norm_num))]
  simp only [flag, integral_indicator_one (winner_measurable hm _ _), winner_mean hm hi hd ht]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1)⁻¹)]
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    rfl

lemma total_variance (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ht : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω)) (n : ℕ) :
    variance (total X n) μ ≤ (harmonic n : ℝ) := by
  have hc (i j : Fin n) (h : i ≠ j) : covariance (flag X i.val) (flag X j.val) μ = 0 := by
    rw [covariance_eq_sub (flag_memLp hm i.val) (flag_memLp hm j.val)]
    have he (ω : Ω) : (flag X i.val * flag X j.val) ω =
        (winner X i.val i.val ∩ winner X j.val j.val).indicator (1 : Ω → ℝ) ω := by
      by_cases h1 : ω ∈ winner X i.val i.val <;>
        by_cases h2 : ω ∈ winner X j.val j.val <;> simp [flag, h1, h2]
    simp only [he]
    simp only [flag, integral_indicator_one (winner_measurable hm _ _),
      integral_indicator_one ((winner_measurable hm _ _).inter (winner_measurable hm _ _))]
    rw [winner_joint hm hi hd ht (fun h' => h (Fin.ext h')), sub_self]
  have hv (i : Fin n) : covariance (flag X i.val) (flag X i.val) μ ≤
      ∫ ω, flag X i.val ω ∂μ := by
    have hL := flag_memLp (μ := μ) hm i.val
    rw [covariance_self hL.aemeasurable]
    apply (variance_le_expectation_sq hL.aestronglyMeasurable).trans
    apply le_of_eq
    congr 1
    funext ω
    by_cases h : ω ∈ winner X i.val i.val <;> simp [flag, h]
  rw [← total_expectation hm hi hd ht n]
  unfold total
  rw [variance_sum (fun i : Fin n => flag_memLp hm i.val)]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (flag_memLp (μ := μ) hm i.val).integrable (by norm_num))]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_eq_single i (fun j _ h => hc i j h.symm) (by simp)]
  exact hv i

lemma total_count {α : Type} {X : ℕ → α → ℝ} (ω : α)
    (ht : Function.Injective (fun i => X i ω)) (n : ℕ) :
    total X n ω = (runningMaxCount (fun i => X i ω) n : ℝ) := by
  classical
  have he (i : ℕ) : ω ∈ winner X i i ↔ isRunningMax (fun i => X i ω) i := by
    constructor
    · intro hw j hj
      exact (hw j hj.le hj.ne).le
    · intro hw j hj hji
      exact lt_of_le_of_ne (hw j (lt_of_le_of_ne hj hji)) (fun h => hji (ht h))
  simp only [total, Finset.sum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => flag X i ω)]
  unfold runningMaxCount
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ω ∈ winner X i i
  · simp [flag, h, (he i).mp h]
  · have hn := mt (he i).mpr h
    simp [flag, h, hn]

def grid (k : ℕ) : ℕ := 2 ^ ((k + 1) ^ 2)

lemma grid_pos (k : ℕ) : 0 < grid k := Nat.pow_pos (by decide)

lemma grid_ge (k : ℕ) : k ≤ grid k := by
  have hh : k ≤ (k + 1) ^ 2 := by nlinarith
  exact hh.trans (Nat.lt_pow_self (a := 2) (by decide)).le

lemma grid_log (k : ℕ) : Real.log (grid k : ℝ) = ((k : ℝ) + 1) ^ 2 * Real.log 2 := by
  simp [grid, Real.log_pow]

lemma log_two_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma grid_harmonic (k : ℕ) :
    Real.log (grid k : ℝ) ≤ (harmonic (grid k) : ℝ) ∧
      (harmonic (grid k) : ℝ) ≤ 3 * Real.log (grid k : ℝ) := by
  have hp := grid_pos k
  have hl : Real.log (grid k : ℝ) ≤ (harmonic (grid k) : ℝ) := by
    refine le_trans ?_ (log_add_one_le_harmonic (grid k))
    exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast Nat.le_succ (grid k))
  have hk : 1 ≤ ((k : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog : (1 / 2 : ℝ) ≤ Real.log (grid k : ℝ) := by
    rw [grid_log]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ Real.log 2 by linarith [log_two_half]),
      log_two_half]
  exact ⟨hl, by linarith [harmonic_le_one_add_log (grid k)]⟩

lemma grid_ae (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ht : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω)) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (grid k : ℝ) ≤ total X (grid k) ω ∧
        total X (grid k) ω ≤ (9 / 2 : ℝ) * Real.log (grid k : ℝ) := by
  let H (k : ℕ) : ℝ := harmonic (grid k)
  let bad (k : ℕ) : Set Ω := {ω | H k / 2 ≤ |total X (grid k) ω - H k|}
  have hH (k : ℕ) : ((k : ℝ) + 1) ^ 2 / 2 ≤ H k := by
    have hh := (grid_harmonic k).1
    rw [grid_log] at hh
    exact (by
      nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) + 1))
        (sub_nonneg.mpr log_two_half)] : ((k : ℝ) + 1) ^ 2 / 2 ≤
          ((k : ℝ) + 1) ^ 2 * Real.log 2).trans hh
  have hb (k : ℕ) : μ (bad k) ≤ ENNReal.ofReal (8 / ((k : ℝ) + 1) ^ 2) := by
    have hk : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    have hp : 0 < H k := by linarith [hH k]
    have hc := meas_ge_le_variance_div_sq (total_memLp (μ := μ) hm (grid k))
      (show 0 < H k / 2 by positivity)
    rw [total_expectation hm hi hd ht (grid k)] at hc
    refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ H k / (H k / 2) ^ 2 :=
        div_le_div_of_nonneg_right (total_variance hm hi hd ht (grid k)) (sq_nonneg _)
      _ = 4 / H k := by field_simp; norm_num
      _ ≤ 8 / ((k : ℝ) + 1) ^ 2 := by
        apply (div_le_div_iff₀ hp hk).mpr
        linarith [hH k]
  have hs : Summable (fun k : ℕ => 8 / ((k : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide))
    simpa [Nat.cast_add, div_eq_mul_inv] using h.mul_left 8
  have hfin : (∑' k, μ (bad k)) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with k hk
  have hlt : |total X (grid k) ω - H k| < H k / 2 := lt_of_not_ge hk
  have hh := abs_lt.mp hlt
  obtain ⟨h1, h2⟩ := grid_harmonic k
  change Real.log (grid k : ℝ) ≤ H k at h1
  change H k ≤ 3 * Real.log (grid k : ℝ) at h2
  constructor <;> linarith

lemma count_mono (x : ℕ → ℝ) : Monotone (runningMaxCount x) := by
  classical
  intro a b hab
  unfold runningMaxCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

lemma grid_interpolate (x : ℕ → ℝ) (K : ℕ)
    (hK : ∀ k ≥ K, (1 / 2 : ℝ) * Real.log (grid k : ℝ) ≤ (runningMaxCount x (grid k) : ℝ) ∧
        (runningMaxCount x (grid k) : ℝ) ≤ (9 / 2 : ℝ) * Real.log (grid k : ℝ)) :
    ∀ n ≥ grid K, (1 / 8 : ℝ) * Real.log (n : ℝ) ≤ (runningMaxCount x n : ℝ) ∧
      (runningMaxCount x n : ℝ) ≤ 18 * Real.log (n : ℝ) := by
  intro n hn
  let k := Nat.findGreatest (fun j => grid j ≤ n) n
  have hk : K ≤ k := Nat.le_findGreatest ((grid_ge K).trans hn) hn
  have hkn : grid k ≤ n := Nat.findGreatest_spec (P := fun j => grid j ≤ n) ((grid_ge K).trans hn) hn
  have hnk : n ≤ grid (k + 1) := by
    by_cases hh : k + 1 ≤ n
    · exact (Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => grid j ≤ n) (Nat.lt_succ_self k) hh)).le
    · exact (by omega : n ≤ k + 1).trans (grid_ge (k + 1))
  have hl₁ : Real.log (grid k : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast grid_pos k) (by exact_mod_cast hkn)
  have hl₂ : Real.log (n : ℝ) ≤ Real.log (grid (k + 1) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (grid_pos K).trans_le hn) (by exact_mod_cast hnk)
  have hl₃ : Real.log (grid (k + 1) : ℝ) ≤ 4 * Real.log (grid k : ℝ) := by
    rw [grid_log, grid_log, Nat.cast_add, Nat.cast_one]
    have hp : ((k : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
    calc
      _ ≤ (4 * ((k : ℝ) + 1) ^ 2) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hp (by linarith [log_two_half])
      _ = _ := by ring
  have hm₁ : (runningMaxCount x (grid k) : ℝ) ≤ runningMaxCount x n := by
    exact_mod_cast count_mono x hkn
  have hm₂ : (runningMaxCount x n : ℝ) ≤ runningMaxCount x (grid (k + 1)) := by
    exact_mod_cast count_mono x hnk
  obtain ⟨h₁, _⟩ := hK k hk
  obtain ⟨_, h₂⟩ := hK (k + 1) (by omega)
  constructor <;> linarith

end RecordBounds

theorem OMA.solution : type_of% @OMA.S_mo_483468.main := by
  intro Ω _ μ _ X hm hi hd hn
  refine ⟨1 / 8, 18, by norm_num, by norm_num, ?_⟩
  have ht := RecordBounds.no_ties hm hi hd hn
  filter_upwards [ht, RecordBounds.grid_ae hm hi hd ht] with ω hω hg
  obtain ⟨K, hK⟩ := eventually_atTop.mp hg
  refine ⟨RecordBounds.grid K, RecordBounds.grid_interpolate (fun i => X i ω) K ?_⟩
  intro k hk
  have hh := hK k hk
  rw [RecordBounds.total_count ω hω] at hh
  exact hh
