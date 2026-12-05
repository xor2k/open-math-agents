import OMAStatements.S_mo_289447
open OMA.S_mo_289447
open Filter Topology

namespace Mo289447

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

lemma bounded (a : A L) (n : ℤ) : ‖(a : ℤ → L) n‖ ≤ 1 :=
  a.property.1 n

lemma tail (a : A L) : Tendsto (a : ℤ → L) atBot (𝓝 0) :=
  a.property.2

lemma tail_bound (a : A L) {e : ℝ} (he : 0 < e) :
    ∃ N : ℤ, ∀ n ≤ N, ‖(a : ℤ → L) n‖ ≤ e := by
  obtain ⟨N, hN⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp (tail a) e he)
  exact ⟨N, fun n hn => (by simpa only [dist_zero_right] using hN n hn : ‖(a : ℤ → L) n‖ < e).le⟩

lemma memU (π : L) (m : ℕ) (a : A L) :
    (a : ℤ → L) ∈ U π m ↔ ∀ n : ℤ, n < m → ‖(a : ℤ → L) n‖ ≤ ‖π‖ ^ m := by
  constructor
  · rintro ⟨g, h, hg, hz, hh, he⟩ n hn
    have H := congrFun he n
    change (a : ℤ → L) n = g n + π ^ m * h n at H
    rw [H, hz n hn, zero_add, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hh.1 n)
  · intro ha
    let g : ℤ → L := fun n => if n < m then 0 else (a : ℤ → L) n
    let h : ℤ → L := fun n => if n < m then (a : ℤ → L) n / π ^ m else 0
    refine ⟨g, h, fun n => ?_, fun n hn => if_pos hn, ⟨fun n => ?_, ?_⟩, ?_⟩
    · dsimp [g]
      split
      · simp
      · exact bounded a n
    · dsimp [h]
      split
      · rename_i hn
        by_cases hc : π ^ m = 0
        · simp [hc]
        · rw [norm_div, div_le_one (norm_pos_iff.mpr hc), norm_pow]
          exact ha n hn
      · simp
    · have ht : Tendsto (fun n => (a : ℤ → L) n / π ^ m) atBot (𝓝 0) := by
        simpa only [div_eq_mul_inv, zero_mul] using
          (tail a).mul (tendsto_const_nhds (x := (π ^ m)⁻¹))
      apply ht.congr'
      filter_upwards [eventually_atBot.2 ⟨(m : ℤ) - 1, fun n hn => hn⟩] with n hn
      exact (if_pos (show n < (m : ℤ) by omega)).symm
    · funext n
      change (a : ℤ → L) n = g n + π ^ m * h n
      by_cases hn : n < (m : ℤ)
      · simp only [g, h, if_pos hn, zero_add]
        by_cases hc : π ^ m = 0
        · have hz := ha n hn
          rw [← norm_pow, hc, norm_zero] at hz
          simp [hc, norm_le_zero_iff.mp hz]
        · rw [div_eq_mul_inv, mul_comm ((a : ℤ → L) n), ← mul_assoc,
            mul_inv_cancel₀ hc, one_mul]
      · simp [g, h, hn]

def ball (π : L) (m : ℕ) : AddSubgroup (A L) where
  carrier := {a | ∀ n : ℤ, n < m → ‖(a : ℤ → L) n‖ ≤ ‖π‖ ^ m}
  zero_mem' := fun n hn => by
    change ‖(0 : L)‖ ≤ _
    rw [norm_zero]
    positivity
  add_mem' := fun {a b} ha hb n hn =>
    (IsUltrametricDist.norm_add_le_max ((a : ℤ → L) n) ((b : ℤ → L) n)).trans
      (max_le (ha n hn) (hb n hn))
  neg_mem' := fun {a} ha n hn => by
    change ‖-((a : ℤ → L) n)‖ ≤ _
    rw [norm_neg]
    exact ha n hn

lemma ball_anti {π : L} (hp : ‖π‖ < 1) {i j : ℕ} (hij : i ≤ j) :
    ball π j ≤ ball π i := by
  intro a ha n hn
  exact (ha n (hn.trans_le (by exact_mod_cast hij))).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hp.le hij)

def coset (π : L) (a : A L) (m : ℕ) : Set (A L) := {b | b - a ∈ ball π m}

lemma self_mem (π : L) (a : A L) (m : ℕ) : a ∈ coset π a m := by
  change a - a ∈ ball π m
  rw [sub_self]
  exact (ball π m).zero_mem

lemma coset_eq {π : L} {a b : A L} {m : ℕ} (h : b ∈ coset π a m) :
    coset π a m = coset π b m := by
  change b - a ∈ ball π m at h
  ext c
  change c - a ∈ ball π m ↔ c - b ∈ ball π m
  constructor
  · intro hc
    convert (ball π m).sub_mem hc h using 1 <;> abel
  · intro hc
    convert (ball π m).add_mem hc h using 1 <;> abel

lemma gen (π : L) : weakTopology π =
    TopologicalSpace.generateFrom {W | ∃ a : A L, ∃ m : ℕ, 1 ≤ m ∧ W = coset π a m} := by
  unfold weakTopology
  congr 1
  apply Set.ext
  intro W
  apply exists_congr
  intro a
  apply exists_congr
  intro m
  have e : {b : A L | ((b - a : A L) : ℤ → L) ∈ U π m} = coset π a m :=
    Set.ext fun b => memU π m (b - a)
  rw [e]

lemma basis (π : L) (hp : ‖π‖ < 1) (a : A L) :
    (@nhds (A L) (weakTopology π) a).HasBasis (fun m : ℕ => 1 ≤ m) (coset π a) := by
  have h : @nhds (A L) (weakTopology π) a =
      ⨅ m : ℕ, ⨅ (_ : 1 ≤ m), 𝓟 (coset π a m) := by
    rw [gen, TopologicalSpace.nhds_generateFrom]
    apply le_antisymm
    · refine le_iInf fun m => le_iInf fun hm => ?_
      exact iInf_le_of_le (coset π a m)
        (iInf_le _ ⟨self_mem π a m, a, m, hm, rfl⟩)
    · refine le_iInf fun W => le_iInf fun hW => ?_
      rcases hW with ⟨ha, b, m, hm, rfl⟩
      rw [coset_eq ha]
      exact iInf_le_of_le m (iInf_le _ hm)
  rw [h]
  apply hasBasis_biInf_principal'
  · intro i hi j hj
    exact ⟨max i j, hi.trans (le_max_left _ _),
      fun x hx => ball_anti hp (le_max_left _ _) hx,
      fun x hx => ball_anti hp (le_max_right _ _) hx⟩
  · exact ⟨1, le_rfl⟩

lemma group (π : L) (hp : ‖π‖ < 1) :
    @IsTopologicalAddGroup (A L) (weakTopology π) _ := by
  letI : TopologicalSpace (A L) := weakTopology π
  have hb := basis π hp (0 : A L)
  apply IsTopologicalAddGroup.of_comm_of_nhds_zero
  · apply ((hb.prod hb).tendsto_iff hb).2
    intro m hm
    refine ⟨(m,m), ⟨hm,hm⟩, ?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x - 0 ∈ ball π m at hx
    change y - 0 ∈ ball π m at hy
    change x + y - 0 ∈ ball π m
    simp only [sub_zero] at *
    exact (ball π m).add_mem hx hy
  · apply (hb.tendsto_iff hb).2
    intro m hm
    refine ⟨m, hm, fun x hx => ?_⟩
    change x - 0 ∈ ball π m at hx
    change -x - 0 ∈ ball π m
    simp only [sub_zero] at *
    exact (ball π m).neg_mem hx
  · intro a
    have he (m : ℕ) : (fun x : A L => a + x) '' coset π 0 m = coset π a m := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change y - 0 ∈ ball π m at hy
        change a + y - a ∈ ball π m
        simpa [add_comm a y] using hy
      · intro hx
        refine ⟨x - a, ?_, by abel⟩
        change x - a - 0 ∈ ball π m
        rw [sub_zero]
        exact hx
    apply (basis π hp a).ext (hb.map fun x => a + x)
    · exact fun m hm => ⟨m, hm, (he m).le⟩
    · exact fun m hm => ⟨m, hm, (he m).ge⟩

lemma small_pow {π : L} (hp : ‖π‖ < 1) (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, k ≤ m ∧ ‖π‖ ^ m < e := by
  have h := Metric.tendsto_nhds.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg π) hp) e he
  obtain ⟨j, hj⟩ := eventually_atTop.mp h
  refine ⟨max k j, le_max_left _ _, ?_⟩
  have H := hj (max k j) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg π) _)] at H
  exact H

lemma hausdorff (π : L) (hp : ‖π‖ < 1) :
    @T2Space (A L) (weakTopology π) := by
  letI : TopologicalSpace (A L) := weakTopology π
  apply t2Space_iff_nhds.mpr
  intro a b hab
  have hne : ∃ n : ℤ, ((b - a : A L) : ℤ → L) n ≠ 0 := by
    by_contra! h
    apply hab
    have hz : b - a = 0 := Subtype.ext (funext h)
    exact (sub_eq_zero.mp hz).symm
  obtain ⟨n, hn⟩ := hne
  obtain ⟨m, hm, hs⟩ := small_pow hp (max 1 (n + 1).toNat) (norm_pos_iff.mpr hn)
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hnm : n < (m : ℤ) := by
    have := (le_max_right 1 (n + 1).toNat).trans hm
    omega
  refine ⟨_, (basis π hp a).mem_iff.mpr ⟨m, hm1, Set.Subset.rfl⟩,
    _, (basis π hp b).mem_iff.mpr ⟨m, hm1, Set.Subset.rfl⟩, Set.disjoint_left.mpr ?_⟩
  intro c hc hd
  have e : b - a = (c - a) - (c - b) := by abel
  have H : b - a ∈ ball π m := by
    rw [e]
    exact (ball π m).sub_mem hc hd
  exact (not_le_of_gt hs) (H n hnm)

lemma complete (π : L) (hp : ‖π‖ < 1) [CompleteSpace L] :
    @CompleteSpace (A L)
      (@IsTopologicalAddGroup.rightUniformSpace (A L) _ (weakTopology π) (group π hp)) := by
  classical
  letI : TopologicalSpace (A L) := weakTopology π
  letI : IsTopologicalAddGroup (A L) := group π hp
  letI : UniformSpace (A L) := IsTopologicalAddGroup.rightUniformSpace (A L)
  constructor
  intro F hF
  have hb : (uniformity (A L)).HasBasis (fun m : ℕ => 1 ≤ m)
      (fun m => {q : A L × A L | q.2 - q.1 ∈ ball π m}) := by
    rw [uniformity_eq_comap_nhds_zero']
    simpa only [coset, sub_zero, sub_eq_add_neg, neg_zero, add_zero, Set.preimage_ofPred_eq] using
      (basis π hp (0 : A L)).comap (fun q : A L × A L => q.2 + -q.1)
  have hc := hb.cauchy_iff.mp hF
  letI : F.NeBot := hc.1
  let eval (n : ℤ) (x : A L) : L := (x : ℤ → L) n
  have hl (n : ℤ) : ∃ a : L, Tendsto (eval n) F (𝓝 a) := by
    apply CompleteSpace.complete
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance, ?_⟩
    intro e he
    obtain ⟨m, hm, hs⟩ := small_pow hp (max 1 (n + 1).toNat) he
    have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
    have hnm : n < (m : ℤ) := by
      have := (le_max_right 1 (n + 1).toNat).trans hm
      omega
    obtain ⟨S, hS, hSS⟩ := hc.2 m hm1
    refine ⟨eval n '' S, ?_, ?_⟩
    · change (eval n) ⁻¹' (eval n '' S) ∈ F
      exact mem_of_superset hS (fun x hx => ⟨x, hx, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have H : x - y ∈ ball π m := hSS y hy x hx
      rw [dist_eq_norm]
      exact (H n hnm).trans_lt hs
  choose a ha using hl
  have ha1 (n : ℤ) : ‖a n‖ ≤ 1 :=
    le_of_tendsto (ha n).norm (Eventually.of_forall fun x => bounded x n)
  have haS (m : ℕ) (hm : 1 ≤ m) :
      ∃ S ∈ F, ∀ x ∈ S, ∀ n : ℤ, n < m → ‖a n - eval n x‖ ≤ ‖π‖ ^ m := by
    obtain ⟨S, hS, hSS⟩ := hc.2 m hm
    refine ⟨S, hS, fun x hx n hn => ?_⟩
    apply le_of_tendsto ((ha n).sub tendsto_const_nhds).norm
    filter_upwards [hS] with y hy
    have H : y - x ∈ ball π m := hSS x hx y hy
    exact H n hn
  have ha0 : Tendsto a atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨m, hm, hs⟩ := small_pow hp 1 he
    obtain ⟨S, hS, hSa⟩ := haS m hm
    obtain ⟨x, hx⟩ := nonempty_of_mem hS
    obtain ⟨N, hN⟩ := tail_bound x (half_pos he)
    refine eventually_atBot.mpr ⟨min N ((m : ℤ) - 1), fun n hn => ?_⟩
    rw [dist_zero_right]
    have hnm : n < (m : ℤ) := by omega
    have hnn : n ≤ N := hn.trans (min_le_left _ _)
    calc
      ‖a n‖ = ‖(a n - eval n x) + eval n x‖ := by rw [sub_add_cancel]
      _ ≤ max ‖a n - eval n x‖ ‖eval n x‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < e := max_lt ((hSa x hx n hnm).trans_lt hs) ((hN n hnn).trans_lt (half_lt_self he))
  let z : A L := ⟨a, ha1, ha0⟩
  refine ⟨z, (basis π hp z).ge_iff.mpr fun m hm => ?_⟩
  obtain ⟨S, hS, hSa⟩ := haS m hm
  apply mem_of_superset hS
  intro x hx
  change x - z ∈ ball π m
  intro n hn
  change ‖eval n x - a n‖ ≤ _
  rw [norm_sub_rev]
  exact hSa x hx n hn

lemma summable_product [CompleteSpace L] (a b : A L) (n : ℤ) :
    Summable (fun i : ℤ => (a : ℤ → L) i * (b : ℤ → L) (n - i)) := by
  apply summable_iff_vanishing_norm.mpr
  intro e he
  obtain ⟨N, hN⟩ := tail_bound a (half_pos he)
  obtain ⟨M, hM⟩ := tail_bound b (half_pos he)
  refine ⟨Finset.Icc N (n - M), fun t ht => ?_⟩
  by_cases hn : t.Nonempty
  · apply lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty hn ?_)
      (half_lt_self he)
    intro i hi
    have H := Finset.disjoint_left.mp ht hi
    rw [Finset.mem_Icc] at H
    rw [norm_mul]
    by_cases h : i ≤ N
    · exact (mul_le_of_le_one_right (norm_nonneg _) (bounded b _)).trans (hN i h)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (bounded a _)).trans (hM (n - i) (by omega))
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using he

lemma continuous_product (π : L) (hp : ‖π‖ < 1) (hπ : π ≠ 0) [CompleteSpace L] :
    @ContinuousMul (A L) (weakTopology π) _ := by
  letI : TopologicalSpace (A L) := weakTopology π
  constructor
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  change Tendsto (fun q : A L × A L => q.1 * q.2) (𝓝 (a,b)) (𝓝 (a*b))
  rw [nhds_prod_eq]
  apply (((basis π hp a).prod (basis π hp b)).tendsto_iff (basis π hp (a*b))).2
  intro m hm
  have hp0 : 0 < ‖π‖ ^ m := pow_pos (norm_pos_iff.mpr hπ) _
  obtain ⟨N, hN⟩ := tail_bound a hp0
  obtain ⟨M, hM⟩ := tail_bound b hp0
  let k := max m (max ((m : ℤ) - N).toNat ((m : ℤ) - M).toNat)
  have hmk : m ≤ k := le_max_left _ _
  have hNk : (m : ℤ) - N ≤ (k : ℤ) := by
    have H : ((m : ℤ) - N).toNat ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hMk : (m : ℤ) - M ≤ (k : ℤ) := by
    have H : ((m : ℤ) - M).toNat ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hkm : ‖π‖ ^ k ≤ ‖π‖ ^ m := pow_le_pow_of_le_one (norm_nonneg _) hp.le hmk
  refine ⟨(k,k), ⟨hm.trans hmk, hm.trans hmk⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  change u - a ∈ ball π k at hu
  change v - b ∈ ball π k at hv
  change u * v - a * b ∈ ball π m
  intro n hn
  change ‖(∑' i : ℤ, (u : ℤ → L) i * (v : ℤ → L) (n-i)) -
      (∑' i : ℤ, (a : ℤ → L) i * (b : ℤ → L) (n-i))‖ ≤ _
  rw [← (summable_product u v n).tsum_sub (summable_product a b n)]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro i
  have he : (u : ℤ → L) i * (v : ℤ → L) (n-i) - (a : ℤ → L) i * (b : ℤ → L) (n-i) =
      ((u - a : A L) : ℤ → L) i * (v : ℤ → L) (n-i) +
        (a : ℤ → L) i * ((v - b : A L) : ℤ → L) (n-i) := by
    change _ = ((u : ℤ → L) i - (a : ℤ → L) i) * (v : ℤ → L) (n-i) +
      (a : ℤ → L) i * ((v : ℤ → L) (n-i) - (b : ℤ → L) (n-i))
    ring
  rw [he]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    by_cases hi : i < (k : ℤ)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (bounded v _)).trans ((hu i hi).trans hkm)
    · have hsmall : ‖(v : ℤ → L) (n-i)‖ ≤ ‖π‖ ^ m := by
        have h₁ : n - i < (k : ℤ) := by omega
        have h₂ : n - i ≤ M := by omega
        calc
          ‖(v : ℤ → L) (n-i)‖ =
              ‖((v - b : A L) : ℤ → L) (n-i) + (b : ℤ → L) (n-i)‖ := by
            change _ = ‖((v : ℤ → L) (n-i) - (b : ℤ → L) (n-i)) + (b : ℤ → L) (n-i)‖
            rw [sub_add_cancel]
          _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le ((hv _ h₁).trans hkm) (hM _ h₂))
      exact (mul_le_of_le_one_left (norm_nonneg _) (bounded (u-a) _)).trans hsmall
  · rw [norm_mul]
    by_cases hi : n - i < (k : ℤ)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (bounded a _)).trans ((hv _ hi).trans hkm)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (bounded (v-b) _)).trans
        (hN i (by omega))

end Mo289447

theorem OMA.solution : type_of% @OMA.S_mo_289447.main := by
  intro p hp L _ _ _ _ π hπ hu
  letI : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  have hne : π ≠ 0 := by
    intro hz
    have hn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap, norm_one, mul_one, Padic.norm_p]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨y, _, hy⟩ := hu (p : L) (by rw [hn]; exact inv_lt_one_of_one_lt₀ hp1)
    rw [hz, zero_mul] at hy
    rw [hy, norm_zero] at hn
    exact (ne_of_lt (inv_pos.mpr (zero_lt_one.trans hp1))) hn
  refine ⟨Mo289447.group π hπ, ?_, Mo289447.continuous_product π hπ hne,
    Mo289447.hausdorff π hπ, Mo289447.complete π hπ⟩
  have he (m : ℕ) : Mo289447.coset π 0 m = {f : A L | (f : ℤ → L) ∈ U π m} := by
    ext f
    change f - 0 ∈ Mo289447.ball π m ↔ (f : ℤ → L) ∈ U π m
    rw [sub_zero]
    exact (Mo289447.memU π m f).symm
  have E : Mo289447.coset π 0 = (fun m : ℕ => {f : A L | (f : ℤ → L) ∈ U π m}) :=
    funext he
  rw [← E]
  exact Mo289447.basis π hπ (0 : A L)
