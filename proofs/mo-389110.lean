import OMAStatements.S_mo_389110
open OMA.S_mo_389110
open scoped Topology NNReal
open Filter

namespace Mo389110

abbrev Seq := ℕ → ℝ

noncomputable def coord (i : ℕ) : Seminorm ℝ Seq :=
  (normSeminorm ℝ ℝ).comp (LinearMap.proj i)

noncomputable def gauge (k : ℕ) : Seminorm ℝ Seq :=
  (Finset.range k).sup coord

lemma coord_apply (i : ℕ) (x : Seq) : coord i x = |x i| := by
  rfl

lemma abs_le_gauge {i k : ℕ} (h : i < k) (x : Seq) :
    |x i| ≤ gauge k x := by
  rw [← coord_apply]
  exact (Finset.le_sup (f := coord) (Finset.mem_range.mpr h) : coord i ≤ gauge k) x

lemma gauge_le {k : ℕ} {x : Seq} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i < k, |x i| ≤ r) : gauge k x ≤ r := by
  rw [gauge, Seminorm.finset_sup_apply]
  change (↑((Finset.range k).sup (fun i => (⟨coord i x, apply_nonneg _ _⟩ : ℝ≥0))) : ℝ)
    ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ)
  apply NNReal.coe_le_coe.mpr
  exact @Finset.sup_le ℝ≥0 ℕ _ _ _ _ _ fun i hi => by
    change coord i x ≤ r
    rw [coord_apply]
    exact h i (Finset.mem_range.mp hi)

lemma gauge_mono : Monotone gauge := by
  intro i j hij x
  exact gauge_le (apply_nonneg _ _) fun k hk => abs_le_gauge (lt_of_lt_of_le hk hij) x

noncomputable def coordinateFamily : SeminormFamily ℝ Seq (Σ _ : ℕ, Fin 1) :=
  SeminormFamily.sigma fun i =>
    SeminormFamily.comp (fun _ : Fin 1 => normSeminorm ℝ ℝ) (LinearMap.proj i)

lemma coordinateFamily_apply (i : Σ _ : ℕ, Fin 1) (x : Seq) : coordinateFamily i x = |x i.1| := by
  rfl

lemma coordinateFamily_with : WithSeminorms coordinateFamily := by
  apply withSeminorms_pi
  intro i
  exact norm_withSeminorms ℝ ℝ

lemma gauge_with : WithSeminorms gauge := by
  apply WithSeminorms.congr coordinateFamily_with
  · intro j
    let s := (Finset.range j).image fun i => (⟨i, 0⟩ : Σ _ : ℕ, Fin 1)
    refine ⟨s, 1, ?_⟩
    rw [one_smul]
    intro x
    change gauge j x ≤ (s.sup coordinateFamily) x
    refine gauge_le (apply_nonneg _ _) fun i hi => ?_
    have hm : (⟨i, 0⟩ : Σ _ : ℕ, Fin 1) ∈ s :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    rw [← coordinateFamily_apply ⟨i, 0⟩ x]
    exact (Finset.le_sup (f := coordinateFamily) hm : coordinateFamily ⟨i, 0⟩ ≤ s.sup coordinateFamily) x
  · intro j
    refine ⟨{j.1 + 1}, 1, ?_⟩
    rw [one_smul, Finset.sup_singleton]
    intro x
    change coordinateFamily j x ≤ gauge (j.1 + 1) x
    rw [coordinateFamily_apply]
    exact abs_le_gauge (Nat.lt_succ_self _) x

def cut (x : Seq) (n : ℕ) : Seq :=
  fun i => if i < n then x i else 0

lemma cut_tendsto (x : Seq) : Tendsto (cut x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he : (fun _ : ℕ => x i) =ᶠ[atTop] (fun n => cut x n i) := by
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [cut, hn]
  exact tendsto_const_nhds.congr' he

lemma gauge_cut_le (x : Seq) (n k : ℕ) : gauge k (cut x n) ≤ gauge k x := by
  refine gauge_le (apply_nonneg _ _) fun i hi => ?_
  by_cases hn : i < n
  · simpa [cut, hn] using abs_le_gauge hi x
  · simp [cut, hn]

lemma gauge_cut_le_support (x : Seq) (n k : ℕ) :
    gauge k (cut x n) ≤ gauge n x := by
  refine gauge_le (apply_nonneg _ _) fun i _ => ?_
  by_cases hn : i < n
  · simpa [cut, hn] using abs_le_gauge hn x
  · simp [cut, hn]

lemma ambient_standard : standardOn gauge Set.univ := by
  intro x _
  refine ⟨cut x, 1, fun n => 1 + gauge n x, fun _ => Set.mem_univ _, cut_tendsto x,
    zero_lt_one, fun n => ?_, fun k n => ⟨?_, ?_⟩⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (apply_nonneg _ _)
  · simpa only [one_mul] using gauge_cut_le x n k
  · cases k with
    | zero =>
      simp [gauge]
    | succ k =>
      have hbase : 1 ≤ 1 + gauge n x := le_add_of_nonneg_right (apply_nonneg _ _)
      calc
        gauge (k + 1) (cut x n) ≤ gauge n x := gauge_cut_le_support x n _
        _ ≤ 1 + gauge n x := le_add_of_nonneg_left zero_le_one
        _ ≤ (1 + gauge n x) ^ (k + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_left (zero_le_one.trans hbase) (one_le_pow₀ hbase)

def growthSeq (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) ^ (i + 1)

def line : Submodule ℝ Seq where
  carrier := {y | ∀ i, y i = y 0 * growthSeq i}
  zero_mem' := by
    intro i
    change (0 : ℝ) = 0 * growthSeq i
    simp
  add_mem' := by
    intro x y hx hy i
    change ∀ j, x j = x 0 * growthSeq j at hx
    change ∀ j, y j = y 0 * growthSeq j at hy
    change x i + y i = (x 0 + y 0) * growthSeq i
    rw [hx i, hy i, add_mul]
  smul_mem' := by
    intro a y hy i
    change ∀ j, y j = y 0 * growthSeq j at hy
    change a * y i = (a * y 0) * growthSeq i
    rw [hy i, mul_assoc]

lemma growthSeq_mem : growthSeq ∈ line := by
  intro i
  have h : growthSeq 0 = 1 := by norm_num [growthSeq]
  rw [h, one_mul]

lemma line_closed : IsClosed (line : Set Seq) := by
  have h : (line : Set Seq) = ⋂ i : ℕ, {y : Seq | y i = y 0 * growthSeq i} := by
    ext y
    simp [line]
  rw [h]
  exact isClosed_iInter fun i =>
    isClosed_eq (continuous_apply i) ((continuous_apply 0).mul continuous_const)

lemma no_growth {a c : ℝ} (hc : 0 < c)
    (h : ∀ i, |a| * growthSeq i ≤ c ^ (i + 1)) : a = 0 := by
  by_contra ha
  have hA : 0 < |a| := abs_pos.mpr ha
  obtain ⟨i, hi⟩ := exists_nat_gt (max c (c / |a|))
  let t : ℝ := ((i + 1 : ℕ) : ℝ)
  have ht : (i : ℝ) ≤ t := by
    dsimp [t]
    push_cast
    linarith
  have hct : c ≤ t := (lt_of_le_of_lt (le_max_left _ _) hi).le.trans ht
  have hdt : c / |a| < t := (lt_of_le_of_lt (le_max_right _ _) hi).trans_le ht
  have hmul : c < |a| * t := by
    simpa only [mul_comm t |a|] using (div_lt_iff₀ hA).mp hdt
  have hpow : c ^ i ≤ t ^ i := pow_le_pow_left₀ hc.le hct i
  have hstrict : c ^ i * c < t ^ i * (|a| * t) := calc
    _ < c ^ i * (|a| * t) := mul_lt_mul_of_pos_left hmul (pow_pos hc _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (hc.le.trans hmul.le)
  have hi' : |a| * t ^ (i + 1) ≤ c ^ (i + 1) := h i
  rw [pow_succ t, pow_succ c] at hi'
  nlinarith only [hstrict, hi']

lemma line_not_standard : ¬ standardOn gauge (line : Set Seq) := by
  intro h
  obtain ⟨u, _, c, hu, ht, _, hc, hb⟩ := h growthSeq growthSeq_mem
  have hz (n : ℕ) : u n 0 = 0 := by
    refine no_growth (hc n) fun i => ?_
    have he : u n i = u n 0 * growthSeq i := hu n i
    have hs : 0 ≤ growthSeq i := by
      unfold growthSeq
      positivity
    calc
      |u n 0| * growthSeq i = |u n i| := by rw [he, abs_mul, abs_of_nonneg hs]
      _ ≤ gauge (i + 1) (u n) := abs_le_gauge (Nat.lt_succ_self _) _
      _ ≤ (c n) ^ (i + 1) := (hb _ _).2
  have h0 : Tendsto (fun n => u n 0) atTop (𝓝 (0 : ℝ)) := by
    simp only [hz]
    exact tendsto_const_nhds
  have hs : Tendsto (fun n => u n 0) atTop (𝓝 (growthSeq 0)) :=
    (tendsto_pi_nhds.mp ht) 0
  have hzero := tendsto_nhds_unique hs h0
  norm_num [growthSeq] at hzero

end Mo389110

theorem OMA.solution : type_of% @OMA.S_mo_389110.main := by
  intro h
  exact Mo389110.line_not_standard
    (h ℝ Mo389110.Seq Mo389110.gauge Mo389110.gauge_mono Mo389110.gauge_with
      Mo389110.ambient_standard Mo389110.line Mo389110.line_closed)
