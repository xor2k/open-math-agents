import OMAStatements.S_mo_392447
open Filter Topology OMA.S_mo_392447
namespace OMA_Helpers
noncomputable section

def L (n : ℕ) := Real.log ((n : ℝ) + 1)
def B (d n : ℕ) := L (n - n / d) - L (n / d)

lemma limB (d : ℕ) (hd : d = 2 ∨ d = 3) :
    Tendsto (B d) atTop (𝓝 (Real.log ((d : ℝ) - 1))) := by
  have hp : 0 < (d : ℝ) - 1 := by rcases hd with rfl | rfl <;> norm_num
  have ht : Tendsto (fun n : ℕ => n / d) atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop (3*b)).mono fun n hn => ?_
    rcases hd with rfl | rfl <;> omega
  have hz : Tendsto (fun n : ℕ => 1 / ((↑(n / d) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  have hr : Tendsto (fun n : ℕ => ((↑(n - n / d) : ℝ) + 1) / (↑(n / d) + 1))
      atTop (𝓝 ((d : ℝ) - 1)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n : ℕ => (d : ℝ) - 1 - 1 / (↑(n / d) + 1)) atTop _ from
        by simpa using hz.const_sub ((d : ℝ) - 1))
      (show Tendsto (fun n : ℕ => (d : ℝ) - 1 + 1 / (↑(n / d) + 1)) atTop _ from
        by simpa using hz.const_add ((d : ℝ) - 1))
    all_goals
      intro n
      have h₁ : (d - 1) * (n / d) ≤ n - n / d := by rcases hd with rfl | rfl <;> omega
      have h₂ : n - n / d ≤ (d - 1) * (n / d) + (d - 1) := by
        rcases hd with rfl | rfl <;> omega
      have hd' : 1 ≤ d := by omega
      have hd'' : (d : ℝ) ≤ 3 := by exact_mod_cast (show d ≤ 3 by omega)
      have h₁ : ((↑(d-1) : ℝ) * ↑(n/d)) ≤ ↑(n-n/d) := by exact_mod_cast h₁
      have h₂ : (↑(n-n/d) : ℝ) ≤ ↑(d-1) * ↑(n/d) + ↑(d-1) := by exact_mod_cast h₂
      rw [Nat.cast_sub hd'] at h₁ h₂
      field_simp
      linarith
  refine ((Real.continuousAt_log hp.ne').tendsto.comp hr).congr' (Eventually.of_forall fun n => ?_)
  exact Real.log_div (by positivity) (by positivity)

def r (k : ℕ) := if k % 3 = 2 then 2 * (k / 3) + 1 else 2 * (k - k / 3)

lemma bij : Function.Bijective r := by
  constructor
  · intro i j
    unfold r
    split_ifs <;> omega
  · intro n
    by_cases h : n % 2 = 1
    · exact ⟨3 * (n / 2) + 2, by unfold r; split <;> omega⟩
    · exact ⟨3 * (n / 4) + (n / 2) % 2, by unfold r; split <;> omega⟩

def a (k : ℕ) := B 3 (k+1) - B 3 k

lemma step (k : ℕ) : a k = B 2 (r k + 1) - B 2 (r k) ∧ a k ≠ 0 := by
  have hi : StrictMono L := fun i j h => Real.log_lt_log (by positivity) (by gcongr)
  unfold a B r
  split
  · rw [show (k+1)/3 = k/3+1 by omega, show k+1-(k/3+1) = k-k/3 by omega,
        show (2*(k/3)+1+1)/2 = k/3+1 by omega, show (2*(k/3)+1)/2 = k/3 by omega,
        show 2*(k/3)+1+1-(k/3+1) = 2*(k/3)+1-k/3 by omega]
    constructor
    · ring
    · linarith [hi (Nat.lt_succ_self (k/3))]
  · rw [show (k+1)/3 = k/3 by omega, show (2*(k-k/3)+1)/2 = k-k/3 by omega,
        show 2*(k-k/3)/2 = k-k/3 by omega,
        show 2*(k-k/3)+1-(k-k/3) = k+1-k/3 by omega,
        show 2*(k-k/3)-(k-k/3) = k-k/3 by omega]
    constructor
    · ring
    · linarith [hi (show k-k/3 < k+1-k/3 by omega)]

def y (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma pos (n : ℕ) : 0 < y n := by unfold y; positivity

lemma anti : StrictAnti y := by
  intro i j h
  unfold y
  gcongr

lemma cut_exists (t : ℝ) (ht : 0 < t) : ∃ m : ℕ, ∀ n, y n ≤ t ↔ m ≤ n := by
  have he : ∃ n, y n ≤ t := ((show Tendsto y atTop (𝓝 0) from
    tendsto_one_div_add_atTop_nhds_zero_nat).eventually (ge_mem_nhds ht)).exists
  classical
  exact ⟨Nat.find he, fun n => ⟨fun h => Nat.find_min' he h,
    fun h => (anti.antitone h).trans (Nat.find_spec he)⟩⟩

def f (t : ℝ) := if h : 0 < t then -B 2 (cut_exists t h).choose else 0

lemma val {t : ℝ} {m : ℕ} (h : ∀ n, y n ≤ t ↔ m ≤ n) : f t = -B 2 m := by
  have ht := (pos m).trans_le ((h m).mpr le_rfl)
  rw [f, dif_pos ht, show (cut_exists t ht).choose = m from le_antisymm
    (((cut_exists t ht).choose_spec m).mp ((h m).mpr le_rfl))
    ((h _).mp (((cut_exists t ht).choose_spec _).mpr le_rfl))]

lemma near {t : ℝ} {m : ℕ} (h : ∀ n, y n ≤ t ↔ m ≤ n) :
    ∀ᶠ s in 𝓝 t, y m ≤ s → f s = -B 2 m := by
  have hu : ∀ᶠ s in 𝓝 t, ∀ i < m, s < y i := by
    cases m with
    | zero => simp
    | succ m =>
      filter_upwards [gt_mem_nhds (show t < y m by rw [← not_le, h]; omega)] with s hs i hi
      exact hs.trans_le (anti.antitone (by omega))
  filter_upwards [hu] with s hs hm
  exact val fun i => ⟨fun e => le_of_not_gt fun hi => (hs i hi).not_ge e,
    fun hi => (anti.antitone hi).trans hm⟩

lemma jump (k : ℕ) : HasJump f (y (r k)) (a k) := by
  have h : ∀ i, y i ≤ y (r k) ↔ r k ≤ i := fun i => anti.le_iff_ge
  rw [HasJump, val h, (step k).1, show -B 2 (r k) -
    (B 2 (r k + 1) - B 2 (r k)) = -B 2 (r k + 1) by ring]
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (anti (Nat.lt_succ_self (r k)))),
      self_mem_nhdsWithin] with s hs hu
    change y (r k + 1) < s at hs
    change s < y (r k) at hu
    exact (val fun i => ⟨fun e => anti.lt_iff_gt.mp (e.trans_lt hu),
      fun hi => (anti.antitone hi).trans hs.le⟩).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [(near h).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hu
    exact (hs (le_of_lt hu)).symm

lemma cont {t : ℝ} (ht : t ∉ Set.range (y ∘ r)) : ContinuousAt f t := by
  by_cases hp : 0 < t
  · obtain ⟨m, hm⟩ := cut_exists t hp
    obtain ⟨k, hk⟩ := bij.2 m
    have hl := ((hm m).mpr le_rfl).lt_of_ne (fun e => ht ⟨k, by simp [hk,e]⟩)
    rw [ContinuousAt, val hm]
    apply tendsto_const_nhds.congr'
    filter_upwards [near hm, lt_mem_nhds hl] with s hs he
    exact (hs (le_of_lt he)).symm
  rw [ContinuousAt, f, dif_neg hp]
  have hz : Tendsto (fun n => -B 2 n) atTop (𝓝 0) := by
    have hz := (limB 2 (Or.inl rfl)).neg
    norm_num at hz
    exact hz
  intro U hU
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hz.eventually (eventually_mem_set.mpr hU))
  change ∀ᶠ s in 𝓝 t, f s ∈ U
  filter_upwards [gt_mem_nhds ((le_of_not_gt hp).trans_lt (pos N))] with s hs
  unfold f
  split_ifs with h
  · apply hN
    exact le_of_not_gt fun e => (not_le_of_gt hs)
      (((cut_exists s h).choose_spec N).mpr e.le)
  · exact mem_of_mem_nhds hU

lemma correction (m : ℕ) : ∀ᶠ N in atTop,
    (∑ k ∈ Finset.range N, if r k < m then a k else 0) = B 2 m := by
  induction m with
  | zero => simp [B]
  | succ m ih =>
    obtain ⟨j,hj⟩ := bij.2 m
    filter_upwards [ih, eventually_gt_atTop j] with N hN h
    have e (k : ℕ) : (if r k < m+1 then a k else 0) =
        (if r k < m then a k else 0) + (if j = k then a j else 0) := by
      by_cases hk : j = k
      · subst k
        simp [hj]
      have hn : r k ≠ m := fun he => hk (bij.1 (hj.trans he.symm))
      simp only [if_neg hk, add_zero, show r k < m+1 ↔ r k < m by omega]
    simp_rw [e]
    rw [Finset.sum_add_distrib, hN, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr h),
      (step j).1, hj]
    ring

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_392447.main := by
  refine ⟨y ∘ r, a, f, anti.injective.comp bij.1,
    fun k => ⟨pos _, (step k).2, jump k⟩, fun _ ht => cont ht, fun t => ?_⟩
  by_cases ht : 0 < t
  · obtain ⟨m,hm⟩ := cut_exists t ht
    rw [if_pos ht, val hm, neg_add_eq_sub]
    have hl : Tendsto (B 3) atTop (𝓝 (Real.log 2)) := by
      convert limB 3 (Or.inr rfl) using 2
      norm_num
    apply (hl.sub_const (B 2 m)).congr'
    filter_upwards [correction m] with N hN
    have he (k : ℕ) : a k * heaviside (t - (y ∘ r) k) =
        a k - (if r k < m then a k else 0) := by
      simp only [Function.comp_apply, heaviside, sub_nonneg, hm]
      split_ifs <;> simp <;> omega
    unfold partialSum
    simp_rw [he]
    rw [Finset.sum_sub_distrib, hN, show (∑ k ∈ Finset.range N, a k) = B 3 N by
      unfold a
      rw [Finset.sum_range_sub]
      simp [B]]
  · rw [if_neg ht, f, dif_neg ht, add_zero]
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun N => ?_
    have hn (k : ℕ) : ¬ (y ∘ r) k ≤ t := ((le_of_not_gt ht).trans_lt (pos (r k))).not_ge
    simp only [partialSum, heaviside, sub_nonneg, if_neg (hn _), mul_zero, Finset.sum_const_zero]
