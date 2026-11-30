import OMAStatements.S_mo_117837
import Mathlib

namespace P117837

open Filter Topology

abbrev L1 := lp (fun _ : ℕ => ℝ) 1

lemma summ (x : L1) : Summable fun k => |x k| := by
  have h := (lp.memℓp x)
  rw [memℓp_gen_iff (by norm_num)] at h
  simpa using h

lemma norm_eq (x : L1) : ‖x‖ = ∑' k, |x k| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp

def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma abs_sg (b : Bool) : |sg b| = 1 := by
  cases b <;> simp [sg]

lemma abs_sg_mul (b : Bool) (r : ℝ) : |sg b * r| = |r| := by
  cases b <;> simp [sg]

noncomputable def F (x : L1) (ε : ℕ → Bool) : ℝ := ∑' k, sg (ε k) * x k

lemma summF (x : L1) (ε : ℕ → Bool) : Summable fun k => sg (ε k) * x k := by
  apply Summable.of_norm
  simpa [Real.norm_eq_abs, abs_sg_mul] using summ x

lemma F_sub (x y : L1) (ε : ℕ → Bool) : F (x - y) ε = F x ε - F y ε := by
  unfold F
  rw [← (summF x ε).tsum_sub (summF y ε)]
  congr 1; ext k; simp [mul_sub]

lemma contF (x : L1) : Continuous (F x) := by
  unfold F
  apply continuous_tsum (u := fun k => |x k|)
  · intro k
    have : Continuous fun ε : ℕ → Bool => sg (ε k) :=
      (continuous_of_discreteTopology (f := sg)).comp (continuous_apply k)
    exact this.mul continuous_const
  · exact summ x
  · intro k ε; simp [Real.norm_eq_abs, abs_sg_mul]

/-- coordinates from sign functionals -/
lemma coord (x : L1) (k : ℕ) :
    F x (fun j => decide (j = k)) - F x (fun _ => false) = 2 * x k := by
  unfold F
  rw [← (summF x _).tsum_sub (summF x _)]
  rw [tsum_eq_single k]
  · simp [sg]; ring
  · intro j hj; simp [sg, hj]

lemma cauchy_of_signs (a : ℕ → L1)
    (h : ∀ ε : ℕ → Bool, ∃ c, Tendsto (fun n => F (a n) ε) atTop (𝓝 c)) : CauchySeq a := by
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  set E : ℕ → Set (ℕ → Bool) := fun m =>
    {ε | ∀ p q, m ≤ p → m ≤ q → |F (a p) ε - F (a q) ε| ≤ δ / 4} with hE
  have hcl : ∀ m, IsClosed (E m) := by
    intro m
    simp only [hE, Set.ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ?_
    exact isClosed_le (((contF _).sub (contF _)).abs) continuous_const
  have hU : ⋃ m, E m = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ε
    obtain ⟨c, hc⟩ := h ε
    have hcs := hc.cauchySeq
    rw [Metric.cauchySeq_iff] at hcs
    obtain ⟨m, hm⟩ := hcs (δ / 4) (by positivity)
    exact Set.mem_iUnion.2 ⟨m, fun p q hp hq => (le_of_lt (hm p hp q hq))⟩
  obtain ⟨m, ε0, hε0⟩ := nonempty_interior_of_iUnion_of_closed hcl hU
  obtain ⟨s, ⟨x, N, rfl⟩, hxs, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hε0
      isOpen_interior
  have hcyl : ∀ ε : ℕ → Bool, (∀ i < N, ε i = ε0 i) → ε ∈ E m := by
    intro ε hε
    apply interior_subset
    apply hsub
    rw [PiNat.mem_cylinder_iff] at hxs ⊢
    intro i hi; rw [hε i hi, hxs i hi]
  -- tail bound
  have htail : ∀ p q, m ≤ p → m ≤ q →
      ∑' k, (if k < N then 0 else |a p k - a q k|) ≤ δ / 4 := by
    intro p q hp hq
    set b := a p - a q
    let ε1 : ℕ → Bool := fun k => if k < N then ε0 k else decide (0 ≤ b k)
    let ε2 : ℕ → Bool := fun k => if k < N then ε0 k else !decide (0 ≤ b k)
    have h1 := hcyl ε1 (fun i hi => by simp [ε1, hi]) p q hp hq
    have h2 := hcyl ε2 (fun i hi => by simp [ε2, hi]) p q hp hq
    rw [← F_sub] at h1 h2
    have key : F b ε1 - F b ε2 = 2 * ∑' k, (if k < N then 0 else |a p k - a q k|) := by
      unfold F
      rw [← (summF b _).tsum_sub (summF b _), ← tsum_mul_left]
      congr 1; ext k
      by_cases hk : k < N
      · simp [ε1, ε2, hk]
      · simp only [ε1, ε2, hk, if_false]
        have hb : b k = a p k - a q k := by simp [b]
        rw [← hb]
        by_cases h0 : 0 ≤ b k
        · simp [sg, h0, abs_of_nonneg h0]; ring
        · simp [sg, h0, abs_of_neg (lt_of_not_ge h0)]; ring
    have := abs_sub (F b ε1) (F b ε2)
    rw [key] at this
    have hnn : 0 ≤ ∑' k, (if k < N then 0 else |a p k - a q k|) :=
      tsum_nonneg fun k => by split_ifs <;> simp
    rw [abs_of_nonneg (by positivity)] at this
    linarith
  -- coordinates converge
  have hco : ∀ k, ∃ c, Tendsto (fun n => a n k) atTop (𝓝 c) := by
    intro k
    obtain ⟨c1, h1⟩ := h (fun j => decide (j = k))
    obtain ⟨c2, h2⟩ := h (fun _ => false)
    refine ⟨(c1 - c2) / 2, ?_⟩
    have := (h1.sub h2).div_const 2
    refine this.congr fun n => ?_
    rw [coord]; ring
  choose c hc using hco
  have hfin : Tendsto (fun n => ∑ k ∈ Finset.range N, |a n k - c k|) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∑ k ∈ Finset.range N, |a n k - c k|) atTop
        (𝓝 (∑ k ∈ Finset.range N, |c k - c k|)) :=
      tendsto_finsetSum _ fun k _ => ((hc k).sub tendsto_const_nhds).abs
    simpa using this
  obtain ⟨m', hm'⟩ := (Metric.tendsto_atTop.1 hfin) (δ / 4) (by positivity)
  refine ⟨max m m', fun p hp q hq => ?_⟩
  have hp1 : m ≤ p := le_trans (le_max_left _ _) hp
  have hq1 : m ≤ q := le_trans (le_max_left _ _) hq
  have hp2 : m' ≤ p := le_trans (le_max_right _ _) hp
  have hq2 : m' ≤ q := le_trans (le_max_right _ _) hq
  rw [dist_eq_norm, norm_eq]
  have hsplit : ∑' k, |(a p - a q) k| = ∑ k ∈ Finset.range N, |a p k - a q k|
      + ∑' k, (if k < N then 0 else |a p k - a q k|) := by
    have hs : Summable fun k => |(a p - a q) k| := summ _
    have e1 : (fun k => |(a p - a q) k|) = fun k => (if k < N then |a p k - a q k| else 0)
        + (if k < N then 0 else |a p k - a q k|) := by
      ext k; simp only [lp.coeFn_sub, Pi.sub_apply]; split_ifs <;> simp
    have s2 : Summable fun k => (if k < N then (0:ℝ) else |a p k - a q k|) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> simp)
        (fun k => by split_ifs <;> simp) hs
    have s1 : Summable fun k => (if k < N then |a p k - a q k| else (0:ℝ)) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> simp)
        (fun k => by split_ifs <;> simp) hs
    rw [e1, s1.tsum_add s2, tsum_eq_sum (s := Finset.range N)]
    · congr 1
      exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.1 hk]
    · intro k hk
      have : ¬ k < N := fun h => hk (Finset.mem_range.2 h)
      simp [this]
  rw [hsplit]
  have t1 := htail p q hp1 hq1
  have f1 := hm' p hp2
  have f2 := hm' q hq2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at f1 f2
  have : ∑ k ∈ Finset.range N, |a p k - a q k| ≤
      ∑ k ∈ Finset.range N, |a p k - c k| + ∑ k ∈ Finset.range N, |a q k - c k| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by
      have := abs_sub_le (a p k) (c k) (a q k)
      rw [abs_sub_comm (c k)] at this; exact this
  linarith


variable (Φ : L1 →L[ℝ] C(unitInterval, ℝ))

noncomputable def e (k : ℕ) : C(unitInterval, ℝ) := Φ ((lp.single (E := fun _ : ℕ => ℝ) 1 k (1 : ℝ) : L1))

lemma single_eq (k : ℕ) (r : ℝ) : (lp.single (E := fun _ : ℕ => ℝ) 1 k r : L1) = r • (lp.single (E := fun _ : ℕ => ℝ) 1 k (1 : ℝ) : L1) := by
  ext j
  simp only [lp.single_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [Pi.single_apply, h]

lemma eval_eq (x : L1) (t : unitInterval) : Φ x t = ∑' k, x k * e Φ k t := by
  have h := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 1) ENNReal.one_ne_top x
  have h2 := h.mapL ((ContinuousMap.evalCLM ℝ t).comp Φ)
  refine (h2.tsum_eq.symm.trans ?_)
  congr 1; ext k
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousMap.evalCLM_apply]
  rw [single_eq, map_smul]
  simp [e]

lemma abs_e_le (hΦ : ∀ x, ‖Φ x‖ = ‖x‖) (k : ℕ) (t : unitInterval) : |e Φ k t| ≤ 1 := by
  have := (e Φ k).norm_coe_le_norm t
  rw [e, hΦ, lp.norm_single (by norm_num)] at this
  simpa [e] using this

lemma sum_eq_card {N : ℕ} (u : ℕ → ℝ) (hu : ∀ k, u k ≤ 1)
    (hs : ∑ k ∈ Finset.range N, u k = N) : ∀ k < N, u k = 1 := by
  have h0 : ∑ k ∈ Finset.range N, (1 - u k) = 0 := by
    rw [Finset.sum_sub_distrib]; simp [hs]
  intro k hk
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hu j))).1 h0 k
    (Finset.mem_range.2 hk)
  linarith

lemma signs_realized (hΦ : ∀ x, ‖Φ x‖ = ‖x‖) (ε : ℕ → Bool) :
    ∃ t, (∀ k, e Φ k t = sg (ε k)) ∨ (∀ k, e Φ k t = - sg (ε k)) := by
  set K : ℕ → Set unitInterval := fun N =>
    {t | ∀ k < N, e Φ k t = sg (ε k)} ∪ {t | ∀ k < N, e Φ k t = - sg (ε k)} with hK
  have hcl : ∀ N, IsClosed (K N) := by
    intro N
    apply IsClosed.union
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_eq (e Φ k).continuous continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_eq (e Φ k).continuous continuous_const
  have hdec : ∀ N, K (N + 1) ⊆ K N := by
    intro N t ht
    rcases ht with ht | ht
    · exact Or.inl fun k hk => ht k (by omega)
    · exact Or.inr fun k hk => ht k (by omega)
  have hne : ∀ N, (K N).Nonempty := by
    intro N
    set v : L1 := ∑ k ∈ Finset.range N, sg (ε k) • (lp.single (E := fun _ : ℕ => ℝ) 1 k (1 : ℝ) : L1)
    have hv : ∀ j, v j = if j < N then sg (ε j) else 0 := by
      intro j
      simp only [v, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
        lp.single_apply]
      by_cases hj : j < N
      · rw [if_pos hj, Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hj'; exact absurd (Finset.mem_range.2 hj) hj'
      · rw [if_neg hj]
        apply Finset.sum_eq_zero
        intro b hb
        have : b ≠ j := fun h => hj (h ▸ Finset.mem_range.1 hb)
        simp [Ne.symm this]
    have hnv : ‖v‖ = N := by
      rw [norm_eq]
      rw [tsum_eq_sum (s := Finset.range N)]
      · rw [Finset.sum_congr rfl fun k hk => by rw [hv k, if_pos (Finset.mem_range.1 hk)]]
        simp
      · intro k hk
        rw [hv, if_neg (fun h => hk (Finset.mem_range.2 h))]; simp
    obtain ⟨t0, -, ht0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_abs.comp (Φ v).continuous).continuousOn
    have hle : ‖Φ v‖ ≤ |Φ v t0| := by
      rw [ContinuousMap.norm_le _ (abs_nonneg _)]
      intro t; exact ht0 (Set.mem_univ t)
    have hge : |Φ v t0| ≤ ‖Φ v‖ := (Φ v).norm_coe_le_norm t0
    rw [hΦ, hnv] at hle hge
    have hval : Φ v t0 = ∑ k ∈ Finset.range N, sg (ε k) * e Φ k t0 := by
      simp [v, map_sum, map_smul, e]
    have hb : ∀ k, sg (ε k) * e Φ k t0 ≤ 1 ∧ -(sg (ε k) * e Φ k t0) ≤ 1 := by
      intro k
      have := abs_e_le Φ hΦ k t0
      have h2 : |sg (ε k) * e Φ k t0| ≤ 1 := by rw [abs_mul, abs_sg, one_mul]; exact this
      exact ⟨(abs_le.1 h2).2, by linarith [(abs_le.1 h2).1]⟩
    have hsq : ∀ k, sg (ε k) * sg (ε k) = 1 := fun k => by cases ε k <;> simp [sg]
    rcases le_total 0 (Φ v t0) with hpos | hneg
    · refine ⟨t0, Or.inl fun k hk => ?_⟩
      have h1 := sum_eq_card (N := N) (fun k => sg (ε k) * e Φ k t0) (fun k => (hb k).1)
        (by rw [← hval]; rw [abs_of_nonneg hpos] at hle hge; linarith) k hk
      have : e Φ k t0 = sg (ε k) * (sg (ε k) * e Φ k t0) := by rw [← mul_assoc, hsq, one_mul]
      rw [this, h1, mul_one]
    · refine ⟨t0, Or.inr fun k hk => ?_⟩
      have h1 := sum_eq_card (N := N) (fun k => -(sg (ε k) * e Φ k t0)) (fun k => (hb k).2)
        (by rw [Finset.sum_neg_distrib, ← hval]; rw [abs_of_nonpos hneg] at hle hge; linarith) k hk
      have : e Φ k t0 = sg (ε k) * (sg (ε k) * e Φ k t0) := by rw [← mul_assoc, hsq, one_mul]
      have h2 : sg (ε k) * e Φ k t0 = -1 := by linarith
      rw [this, h2]; ring
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hdec hne
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at ht
  refine ⟨t, ?_⟩
  have hsg0 : sg (ε 0) ≠ 0 := by cases ε 0 <;> simp [sg]
  rcases ht 1 with h1 | h1
  · left
    intro k
    rcases ht (k + 1) with h | h
    · exact h k (by omega)
    · exfalso
      have a1 := h1 0 (by omega); have a2 := h 0 (by omega)
      rw [a1] at a2; exact hsg0 (by linarith)
  · right
    intro k
    rcases ht (k + 1) with h | h
    · exfalso
      have a1 := h1 0 (by omega); have a2 := h 0 (by omega)
      rw [a1] at a2; exact hsg0 (by linarith)
    · exact h k (by omega)

lemma F_eval (x : L1) (ε : ℕ → Bool) (t : unitInterval) (ht : ∀ k, e Φ k t = sg (ε k)) :
    F x ε = Φ x t := by
  rw [eval_eq, F]; congr 1; ext k; rw [ht, mul_comm]

lemma F_eval' (x : L1) (ε : ℕ → Bool) (t : unitInterval) (ht : ∀ k, e Φ k t = - sg (ε k)) :
    F x ε = - Φ x t := by
  rw [eval_eq, F, ← tsum_neg]; congr 1; ext k; rw [ht]; ring

end P117837

open P117837 in
theorem OMA.solution : type_of% @OMA.S_mo_117837.main := by
  intro A ⟨T⟩ g f hg hu
  set Φ : L1 →L[ℝ] C(unitInterval, ℝ) := A.subtypeL.comp T.toLinearIsometry.toContinuousLinearMap with hΦdef
  have hΦ : ∀ x, ‖Φ x‖ = ‖x‖ := fun x => by
    simp only [Φ, ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply]
    rw [← T.norm_map x]; rfl
  have hrange : ∀ y : C(unitInterval, ℝ), y ∈ A → ∃ x, Φ x = y :=
    fun y hy => ⟨T.symm ⟨y, hy⟩, by simp [Φ]⟩
  have hev : ∀ t, Continuous fun x : L1 => Φ x t :=
    fun t => ((ContinuousMap.evalCLM ℝ t).comp Φ).continuous
  have hb : ∀ k, ∃ b : L1, ∀ t, g k t = Φ b t := by
    intro k
    obtain ⟨-, h, hA, hlim⟩ := hg k
    choose a ha using fun n => hrange (h n) (hA n)
    have hc : CauchySeq a := cauchy_of_signs a (fun ε => by
      obtain ⟨t, ht | ht⟩ := signs_realized Φ hΦ ε
      · exact ⟨g k t, (hlim t).congr (fun n => by rw [F_eval Φ _ ε t ht, ha])⟩
      · exact ⟨-g k t, (hlim t).neg.congr (fun n => by rw [F_eval' Φ _ ε t ht, ha])⟩)
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨b, fun t => tendsto_nhds_unique (hlim t) ?_⟩
    exact ((hev t).tendsto b |>.comp hb).congr (fun n => by simp [ha])
  choose b hb using hb
  have hc : CauchySeq b := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hu (δ / 3) (by positivity))
    refine ⟨m, fun p hp q hq => ?_⟩
    rw [dist_eq_norm, ← hΦ]
    have : ‖Φ (b p - b q)‖ ≤ 2 * δ / 3 := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      have h1 := hm p hp t
      have h2 := hm q hq t
      rw [Real.dist_eq, hb] at h1 h2
      rw [map_sub, ContinuousMap.sub_apply, Real.norm_eq_abs]
      rw [abs_sub_comm] at h1
      calc |Φ (b p) t - Φ (b q) t| ≤ |Φ (b p) t - f t| + |f t - Φ (b q) t| := abs_sub_le _ _ _
        _ ≤ 2 * δ / 3 := by linarith
    linarith
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hc
  have hf : ∀ t, f t = Φ B t := fun t =>
    tendsto_nhds_unique (hu.tendsto_at t) (((hev t).tendsto B |>.comp hB).congr
      (fun n => by simp [hb]))
  refine ⟨⟨‖Φ B‖, fun t => by rw [hf]; exact (Φ B).norm_coe_le_norm t⟩, fun _ => Φ B,
    fun _ => ?_, fun t => by rw [hf]; exact tendsto_const_nhds⟩
  simp [Φ]
