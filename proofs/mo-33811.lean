import OMAStatements.S_mo_33811
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-!
For independent uniform digits, the strong law gives the desired block frequency
along each residue class modulo the block length. Edits of density zero preserve
all these frequencies after the residue classes are combined.

For avoidance, partition the positions into tiles and put a short marker at the
start of the next tile. Each start in the preceding tile forbids one marker word.
For infinitely many hits, write the required words at powers of the base.
-/

namespace OMA.S_mo_33811

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal

variable {b : ℕ}

private def count (k : ℕ) (s : ℕ → Fin b) (w : Fin k → Fin b) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => ∀ j : Fin k, s (i + j.val) = w j)).card

private theorem sum_block (f : ℕ → ℝ) (k M : ℕ) :
    (∑ i ∈ Finset.range (M * k), f i) =
      ∑ r : Fin k, ∑ i ∈ Finset.range M, f (i * k + r.val) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun n => f (M * k + n)) k).symm

private theorem bounded_div_zero (f : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, |f n| ≤ C) :
    Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => C * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero_norm (fun n => ?_) ht
  change ‖f n / (n : ℝ)‖ ≤ C * (n : ℝ)⁻¹
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)

private theorem normal_exists (b : ℕ) (hb : 2 ≤ b) : ∃ s : ℕ → Fin b, IsNormal b s := by
  classical
  let : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  let ν : Measure (Fin b) := uniformOn Set.univ
  let μ : Measure (ℕ → Fin b) := Measure.infinitePi (fun _ => ν)
  have hind : iIndepFun (fun (i : ℕ) (s : ℕ → Fin b) => s i) μ :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hmap (i : ℕ) : μ.map (fun s => s i) = ν :=
    Measure.infinitePi_map_eval _ _
  have hblock {k : ℕ} (a : ℕ) :
      μ.map (fun (s : ℕ → Fin b) (j : Fin k) => s (a + j.val)) =
        Measure.pi (fun _ : Fin k => ν) := by
    have hi : Function.Injective (fun j : Fin k => a + j.val) :=
      fun i j h => Fin.ext (Nat.add_left_cancel h)
    simpa only [hmap] using
      (hind.precomp hi).map_fun_eq_pi_map (fun j => (measurable_pi_apply (a + j.val)).aemeasurable)
  have hword (k : ℕ) (hk : 1 ≤ k) (w : Fin k → Fin b) :
      ∀ᵐ s ∂μ, Tendsto (fun N => (count k s w N : ℝ) / (N : ℝ)) atTop
        (𝓝 (((b : ℝ) ^ k)⁻¹)) := by
    let B (r i : ℕ) (s : ℕ → Fin b) (j : Fin k) := s (i * k + r + j.val)
    let g : (Fin k → Fin b) → ℝ := Set.indicator {w} (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator (measurableSet_singleton w)
    have hB (r i : ℕ) : Measurable (B r i) := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
    have hBg (r i : ℕ) : Measurable (g ∘ B r i) := hg.comp (hB r i)
    have hBgmap (r i : ℕ) : μ.map (g ∘ B r i) = (Measure.pi (fun _ : Fin k => ν)).map g := by
      rw [← Measure.map_map hg (hB r i), show B r i = _ from rfl, hblock]
    have hmean (r : ℕ) : ∫ s, (g ∘ B r 0) s ∂μ = (((b : ℝ) ^ k)⁻¹) := by
      change (∫ s, g (B r 0 s) ∂μ) = _
      rw [← integral_map (hB r 0).aemeasurable hg.aestronglyMeasurable]
      change ∫ x, g x ∂(μ.map (B r 0)) = _
      rw [show B r 0 = (fun s (j : Fin k) => s (0 * k + r + j.val)) from rfl, hblock]
      rw [show g = Set.indicator {w} (fun _ => (1 : ℝ)) from rfl,
        integral_indicator (measurableSet_singleton w), setIntegral_const, smul_eq_mul, mul_one]
      simp [Measure.real, Measure.pi_singleton, ν, uniformOn_univ, ENNReal.toReal_pow,
        ENNReal.toReal_inv]
    have hpair (r : ℕ) : Pairwise (fun i i' => IndepFun (g ∘ B r i) (g ∘ B r i') μ) := by
      intro i i' hii'
      let S (l : ℕ) := Finset.univ.image (fun j : Fin k => l * k + r + j.val)
      have hd : Disjoint (S i) (S i') := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rcases Finset.mem_image.mp hx with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp hx' with ⟨j', _, hj'⟩
        have h1 := j.isLt
        have h2 := j'.isLt
        rcases lt_or_gt_of_ne hii' with h | h
        · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
          rw [Nat.succ_mul] at this
          omega
        · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
          rw [Nat.succ_mul] at this
          omega
      let F (l : ℕ) (x : S l → Fin b) := g (fun j : Fin k =>
        x ⟨l * k + r + j.val, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
      have hF (l : ℕ) : Measurable (F l) :=
        hg.comp (measurable_pi_lambda _ (fun _ => measurable_pi_apply _))
      exact (hind.indepFun_finset _ _ hd (fun _ => measurable_pi_apply _)).comp (hF i) (hF i')
    have hlaw (r : Fin k) : ∀ᵐ s ∂μ,
        Tendsto (fun M : ℕ => (∑ i ∈ Finset.range M, g (B r i s)) / (M : ℝ))
          atTop (𝓝 (((b : ℝ) ^ k)⁻¹)) := by
      have hint : Integrable (g ∘ B r 0) μ := by
        change Integrable (Set.indicator ((B r 0) ⁻¹' {w}) (fun _ => (1 : ℝ))) μ
        exact (integrable_const 1).indicator ((hB r 0) (measurableSet_singleton w))
      have hid (i : ℕ) : IdentDistrib (g ∘ B r i) (g ∘ B r 0) μ μ :=
        ⟨(hBg r i).aemeasurable, (hBg r 0).aemeasurable, (hBgmap r i).trans (hBgmap r 0).symm⟩
      rw [← hmean r]
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, Function.comp_apply] using
        strong_law_ae (fun i => g ∘ B r i) hint (hpair r) hid
    filter_upwards [ae_all_iff.mpr hlaw] with s hs
    let f (i : ℕ) : ℝ := if ∀ j : Fin k, s (i + j.val) = w j then 1 else 0
    have hf (i : ℕ) : f i = g (fun j : Fin k => s (i + j.val)) := by
      simp only [f, g, Set.indicator_apply, Set.mem_singleton_iff, funext_iff]
    have hcount (N : ℕ) : (count k s w N : ℝ) = ∑ i ∈ Finset.range N, f i := by
      simp [count, f]
    have hbound (N : ℕ) : |(count k s w N : ℝ) - count k s w (N / k * k)| ≤ k := by
      have hkpos : 0 < k := hk
      have hlo : N / k * k ≤ N := Nat.div_mul_le_self _ _
      have hhi : N - N / k * k < k := by
        rw [← Nat.mod_eq_sub_div_mul]
        exact Nat.mod_lt _ hkpos
      have heq : N / k * k + (N - N / k * k) = N := by omega
      rw [hcount, hcount, ← heq, Finset.sum_range_add]
      have hbase : (N / k * k + (N - N / k * k)) / k * k = N / k * k := by rw [heq]
      rw [hbase, add_sub_cancel_left]
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by unfold f; split <;> norm_num)]
      calc
        _ ≤ ∑ _ ∈ Finset.range (N - N / k * k), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by unfold f; split <;> norm_num
        _ ≤ k := by simpa using (show (↑(N - N / k * k) : ℝ) ≤ k by exact_mod_cast hhi.le)
    have hmult : Tendsto (fun M : ℕ => (count k s w (M * k) : ℝ) / (M * k : ℝ))
        atTop (𝓝 (((b : ℝ) ^ k)⁻¹)) := by
      have ht := tendsto_finsetSum Finset.univ (fun r _ => hs r)
      have hkr : (k : ℝ) ≠ 0 := by positivity
      have ht' := ht.div_const (k : ℝ)
      simp [hkr] at ht'
      convert ht' using 1
      ext M
      rw [hcount, sum_block]
      simp only [hf, B, ← Finset.sum_div]
      ring
    have hdiv : Tendsto (fun N : ℕ => N / k) atTop atTop :=
      tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m * k, fun n hn =>
        (Nat.le_div_iff_mul_le (by omega)).2 hn⟩
    have hratio : Tendsto (fun N : ℕ => ((N / k * k : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h := bounded_div_zero (fun N => ((N % k : ℕ) : ℝ)) k (fun N => by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (Nat.mod_lt N (by omega : 0 < k)).le)
      refine (tendsto_const_nhds.sub h).congr' ?_ |> fun t => by simpa using t
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have he := Nat.mod_add_div N k
      have he' : ((N % k : ℕ) : ℝ) + (↑(N / k * k : ℕ) : ℝ) = N := by
        exact_mod_cast (by simpa [Nat.mul_comm] using he : N % k + N / k * k = N)
      push_cast at he'
      field_simp
      linarith
    have ht := ((hmult.comp hdiv).mul hratio).add
      (bounded_div_zero (fun N => (count k s w N : ℝ) - count k s w (N / k * k)) k hbound)
    simp only [mul_one, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    have hquot : 0 < N / k := Nat.div_pos hN (by omega)
    simp only [Function.comp_apply, Nat.cast_mul]
    field_simp
    ring
  have ha : ∀ᵐ s ∂μ, IsNormal b s := by
    unfold IsNormal
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro hk
    exact ae_all_iff.mpr (hword k hk)
  exact ha.exists

/-- A block count changes only at starts whose block meets an edited position. -/
private theorem normal_of_sparse {s t : ℕ → Fin b} (hs : IsNormal b s)
    (E : ℕ → Prop) [DecidablePred E] (he : ∀ n, ¬ E n → t n = s n)
    (hd : ∀ D : ℕ, ∃ C : ℕ, ∀ N : ℕ,
      D * ((Finset.range N).filter E).card ≤ N + D * C) :
    IsNormal b t := by
  classical
  intro k hk w
  let T (N : ℕ) := (Finset.range N).filter fun i => ∀ j : Fin k, t (i + j.val) = w j
  let S (N : ℕ) := (Finset.range N).filter fun i => ∀ j : Fin k, s (i + j.val) = w j
  let A (N : ℕ) := (Finset.range N).filter E
  let U (N : ℕ) (j : Fin k) := (Finset.range N).filter fun i => E (i + j.val)
  let B (N : ℕ) := Finset.univ.biUnion (U N)
  have hc (N : ℕ) : |(count k t w N : ℝ) - count k s w N| ≤ (B N).card := by
    have hsame (i : ℕ) (hi : i ∉ B N) (hiN : i < N) (j : Fin k) :
        t (i + j.val) = s (i + j.val) := by
      apply he
      intro hj
      exact hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [U, hiN, hj]⟩)
    have hsub : T N ⊆ S N ∪ B N := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiN, hit⟩
      by_cases h : i ∈ B N
      · exact Finset.mem_union_right _ h
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hiN, fun j =>
          (hsame i h (Finset.mem_range.mp hiN) j).symm.trans (hit j)⟩
    have hsub' : S N ⊆ T N ∪ B N := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiN, his⟩
      by_cases h : i ∈ B N
      · exact Finset.mem_union_right _ h
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hiN, fun j =>
          (hsame i h (Finset.mem_range.mp hiN) j).trans (his j)⟩
    have h₁ := (Finset.card_le_card hsub).trans (Finset.card_union_le (S N) (B N))
    have h₂ := (Finset.card_le_card hsub').trans (Finset.card_union_le (T N) (B N))
    change |((T N).card : ℝ) - (S N).card| ≤ (B N).card
    have h₁r : ((T N).card : ℝ) ≤ (S N).card + (B N).card := by exact_mod_cast h₁
    have h₂r : ((S N).card : ℝ) ≤ (T N).card + (B N).card := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have hb (N : ℕ) : (B N).card ≤ k * (A (N + k)).card := by
    have hU (j : Fin k) : (U N j).card ≤ (A (N + k)).card := by
      apply Finset.card_le_card_of_injOn (fun i => i + j.val)
      · intro i hi
        have h := Finset.mem_filter.mp (show i ∈ U N j from hi)
        have hiN := Finset.mem_range.mp h.1
        have hj := j.isLt
        have hlt : i + j.val < N + k := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h.2⟩
      · intro i _ l _ hil
        exact Nat.add_right_cancel hil
    calc
      _ ≤ ∑ j : Fin k, (U N j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin k, (A (N + k)).card := Finset.sum_le_sum fun j _ => hU j
      _ = _ := by simp
  have hzero : Tendsto (fun N : ℕ => ((count k t w N : ℝ) - count k s w N) / (N : ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨D, hD⟩ := exists_nat_gt (3 * (k : ℝ) / ε)
    obtain ⟨C, hC⟩ := hd D
    have hDr : 0 < (D : ℝ) := lt_of_le_of_lt (by positivity) hD
    have hεD : 3 * (k : ℝ) / D < ε := by
      apply (div_lt_iff₀ hDr).2
      have := (div_lt_iff₀ hε).1 hD
      nlinarith
    filter_upwards [eventually_ge_atTop (k + D * C + 1)] with N hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hCN : (D : ℝ) * (A (N + k)).card ≤ 3 * (N : ℝ) := by
      exact_mod_cast (show D * (A (N + k)).card ≤ 3 * N from
        (hC (N + k)).trans (by omega))
    have hcard : ((A (N + k)).card : ℝ) ≤ 3 * (N : ℝ) / D :=
      (le_div_iff₀ hDr).2 (by simpa [mul_comm] using hCN)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hNpos.le]
    refine lt_of_le_of_lt ?_ hεD
    apply (div_le_iff₀ hNpos).2
    calc
      _ ≤ ((B N).card : ℝ) := hc N
      _ ≤ (k : ℝ) * (A (N + k)).card := by exact_mod_cast hb N
      _ ≤ (k : ℝ) * (3 * (N : ℝ) / D) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = _ := by ring
  simpa only [zero_add, ← add_div, sub_add_cancel, count] using hzero.add (hs k hk w)

private def inPatch (p w : ℕ → ℕ) (i n : ℕ) : Prop :=
  p (i + 1) ≤ n ∧ n < p (i + 1) + w i

private theorem patch_unique {p w : ℕ → ℕ} (hp : StrictMono p)
    (hw : ∀ i, p (i + 1) + w i ≤ p (i + 2))
    {i j n : ℕ} (hi : inPatch p w i n) (hj : inPatch p w j n) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have := hp.monotone (show i + 2 ≤ j + 1 by omega)
    exact (hi.2.trans_le ((hw i).trans (this.trans hj.1))).false
  · have := hp.monotone (show j + 2 ≤ i + 1 by omega)
    exact (hj.2.trans_le ((hw j).trans (this.trans hi.1))).false

private noncomputable def patch (p w : ℕ → ℕ) (u : ∀ i, Fin (w i) → Fin b)
    (initial s : ℕ → Fin b) (n : ℕ) : Fin b := by
  classical
  exact if n < p 0 then initial n else
    if h : ∃ i, inPatch p w i n then
      u h.choose ⟨n - p (h.choose + 1), by have hlt := h.choose_spec.2; have hle := h.choose_spec.1; omega⟩
    else s n

private theorem patch_apply {p w : ℕ → ℕ} (hp : StrictMono p)
    (hw : ∀ i, p (i + 1) + w i ≤ p (i + 2)) (u : ∀ i, Fin (w i) → Fin b)
    (initial s : ℕ → Fin b) (i : ℕ) (j : Fin (w i)) :
    patch p w u initial s (p (i + 1) + j.val) = u i j := by
  have h : ∃ i', inPatch p w i' (p (i + 1) + j.val) := ⟨i, by
    have := j.isLt
    unfold inPatch
    omega⟩
  have hnot : ¬ p (i + 1) + j.val < p 0 := by
    have := hp (show 0 < i + 1 by omega)
    omega
  unfold patch
  rw [if_neg hnot, dif_pos h]
  have hi : h.choose = i := patch_unique hp hw h.choose_spec ⟨by omega, by
    have := j.isLt
    omega⟩
  have hval (l : ℕ) (hl : inPatch p w l (p (i + 1) + j.val)) (heq : l = i) :
      u l ⟨p (i + 1) + j.val - p (l + 1), by have hlt := hl.2; have hle := hl.1; omega⟩ = u i j := by
    subst l
    congr 1
    apply Fin.ext
    simp
  exact hval _ h.choose_spec hi

/-- Each edited interval is charged to the preceding gap, which is much longer. -/
private theorem patch_normal {p w : ℕ → ℕ} (hp : StrictMono p)
    (hw : ∀ i, p (i + 1) + w i ≤ p (i + 2))
    (hd : ∀ D : ℕ, ∃ J : ℕ, ∀ i ≥ J, p i + D * w i ≤ p (i + 1))
    (u : ∀ i, Fin (w i) → Fin b) (initial s : ℕ → Fin b) (hs : IsNormal b s) :
    IsNormal b (patch p w u initial s) := by
  classical
  let E (n : ℕ) := n < p 0 ∨ ∃ i, inPatch p w i n
  apply normal_of_sparse hs E
  · intro n hn
    simp only [E, not_or] at hn
    simp [patch, hn.1, hn.2]
  · intro D
    obtain ⟨J, hJ⟩ := hd D
    refine ⟨p (J + 1), fun N => ?_⟩
    let I := (Finset.range N).filter fun i => J ≤ i ∧ p (i + 1) < N
    let P (i : ℕ) := Finset.Ico (p (i + 1)) (p (i + 1) + w i)
    let G (i : ℕ) := Finset.Ico (p i) (p (i + 1))
    have hsub : (Finset.range N).filter E ⊆ Finset.range (p (J + 1)) ∪ I.biUnion P := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnN, hn⟩
      rcases hn with hn | ⟨i, hi⟩
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (hn.trans_le (hp.monotone (by omega))))
      by_cases hij : i < J
      · have := hp.monotone (show i + 2 ≤ J + 1 by omega)
        exact Finset.mem_union_left _ (Finset.mem_range.mpr (hi.2.trans_le ((hw i).trans this)))
      · apply Finset.mem_union_right
        have hin : p (i + 1) < N := hi.1.trans_lt (Finset.mem_range.mp hnN)
        have hil : i + 1 ≤ p (i + 1) := hp.id_le (i + 1)
        have hiN : i < N := by omega
        exact Finset.mem_biUnion.mpr ⟨i, by simp [I, hiN, Nat.le_of_not_gt hij, hin],
          Finset.mem_Ico.mpr hi⟩
    have hP : (I.biUnion P).card ≤ ∑ i ∈ I, w i := by
      simpa [P, Nat.card_Ico] using (Finset.card_biUnion_le (s := I) (t := P))
    have hGsub : I.biUnion G ⊆ Finset.range N := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hx⟩
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hx).2.trans
        (Finset.mem_filter.mp hi).2.2)
    have hGdis : (I : Set ℕ).PairwiseDisjoint G := by
      have hdis (i j : ℕ) (h : i < j) : Disjoint (G i) (G j) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        have h₁ := (Finset.mem_Ico.mp hx).2
        have h₂ := (Finset.mem_Ico.mp hy).1
        have h₃ : p (i + 1) ≤ p j := hp.monotone (by omega)
        omega
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdis i j h
      · exact (hdis j i h).symm
    have hsum : D * (∑ i ∈ I, w i) ≤ N := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i ∈ I, (G i).card := Finset.sum_le_sum fun i hi => by
          have := hJ i (Finset.mem_filter.mp hi).2.1
          rw [Nat.card_Ico]
          omega
        _ = (I.biUnion G).card := (Finset.card_biUnion hGdis).symm
        _ ≤ N := by simpa using Finset.card_le_card hGsub
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    calc
      _ ≤ D * ((Finset.range (p (J + 1))).card + (I.biUnion P).card) :=
        Nat.mul_le_mul_left D hcard
      _ ≤ D * p (J + 1) + N := by
        rw [Finset.card_range, Nat.mul_add]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left D hP).trans hsum) _
      _ = _ := Nat.add_comm _ _

private abbrev digitLength (b n : ℕ) : ℕ := (baseDigits b n).length

private theorem digitLength_pos (b n : ℕ) : 0 < digitLength b n := by
  by_cases hn : n = 0
  · simp [digitLength, baseDigits, hn]
  · simpa [digitLength, baseDigits, hn, List.length_pos_iff] using
      (Nat.digits_ne_nil_iff_ne_zero.mpr hn : Nat.digits b n ≠ [])

private theorem digitLength_mono (b : ℕ) : Monotone (digitLength b) := by
  intro n m h
  by_cases hn : n = 0
  · simpa [digitLength, baseDigits, hn] using (Nat.succ_le_of_lt (digitLength_pos b m))
  · have hm : m ≠ 0 := by omega
    simpa [digitLength, baseDigits, hn, hm] using Nat.le_length_digits_le b n m h

private theorem digitLength_gt {b m n : ℕ} (hb : 2 ≤ b) (h : b ^ m ≤ n) :
    m < digitLength b n := by
  have hn : n ≠ 0 := by
    have hpos : 0 < b ^ m := by positivity
    omega
  simpa [digitLength, baseDigits, hn] using (Nat.lt_digits_length_iff hb n).2 h

private theorem lt_of_mem_baseDigits {b n a : ℕ} (hb : 2 ≤ b)
    (ha : a ∈ baseDigits b n) : a < b := by
  by_cases hn : n = 0
  · simp [baseDigits, hn] at ha
    omega
  · exact Nat.digits_lt_base hb (by simpa only [baseDigits, if_neg hn, List.mem_reverse] using ha)

private def digitWord (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (j : Fin (digitLength b n)) : Fin b :=
  ⟨(baseDigits b n)[j.val]'j.isLt, lt_of_mem_baseDigits hb (List.getElem_mem j.isLt)⟩

private theorem succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private theorem linear_le_two_pow {D q : ℕ} (h : 4 * D ≤ q) : D * (q + 1) ≤ 2 ^ q := by
  let m := q / 2
  let n := q - m
  have hm : 2 * D ≤ m + 1 := by dsimp [m]; omega
  have hn : q + 1 ≤ 2 * (n + 1) := by dsimp [n, m]; omega
  have hmn : m + n = q := by dsimp [n, m]; omega
  calc
    D * (q + 1) ≤ D * (2 * (n + 1)) := Nat.mul_le_mul_left _ hn
    _ = (2 * D) * (n + 1) := by ring
    _ ≤ (m + 1) * (n + 1) := Nat.mul_le_mul_right _ hm
    _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul (succ_le_two_pow m) (succ_le_two_pow n)
    _ = 2 ^ q := by rw [← pow_add, hmn]

private def scale (b n : ℕ) : ℕ := Nat.log 2 (digitLength b n / 2)

private def tile (b : ℕ) : ℕ → ℕ
  | 0 => b ^ 2
  | i + 1 => tile b i + 2 ^ scale b (tile b i)

/-- A marker in the next tile can rule out every start in the preceding tile,
since there are more possible marker words than starts to rule out. -/
private theorem avoid {b : ℕ} (hb : 2 ≤ b) {s : ℕ → Fin b} (hs : IsNormal b s) :
    ∃ t : ℕ → Fin b, IsNormal b t ∧ ∀ n : ℕ, ¬ HasSelfPrefix b t n := by
  classical
  let p := tile b
  let q (i : ℕ) := scale b (p i)
  let d (i : ℕ) := 2 ^ q i
  let w (i : ℕ) := q i + 1
  have hpstep (i : ℕ) : p (i + 1) = p i + d i := rfl
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun i => by
    rw [hpstep]
    have : 0 < d i := by dsimp [d]; positivity
    omega
  have hq : Monotone q := fun _ _ h =>
    Nat.log_mono_right (Nat.div_le_div_right (digitLength_mono b (hp.monotone h)))
  have hwd (i : ℕ) : w i ≤ d i := succ_le_two_pow (q i)
  have hw (i : ℕ) : p (i + 1) + w i ≤ p (i + 2) := by
    rw [show i + 2 = (i + 1) + 1 by omega, hpstep (i + 1)]
    exact Nat.add_le_add_left ((hwd i).trans (Nat.pow_le_pow_right (by decide)
      (hq (Nat.le_succ i)))) _
  have hlen (i : ℕ) : d i + w i ≤ digitLength b (p i) := by
    have hl : 2 < digitLength b (p i) :=
      digitLength_gt hb (hp.monotone (Nat.zero_le i))
    have hd : d i ≤ digitLength b (p i) / 2 :=
      Nat.pow_log_le_self 2 (by omega)
    have hw := hwd i
    omega
  have hlarge (D : ℕ) : ∃ J : ℕ, ∀ i ≥ J, p i + D * w i ≤ p (i + 1) := by
    refine ⟨b ^ (2 * 2 ^ (4 * D)), ?_⟩
    intro i hi
    have hpi : i ≤ p i := hp.id_le i
    have hl := digitLength_gt hb (hi.trans hpi)
    have hq' : 4 * D ≤ q i := Nat.le_log_of_pow_le (by decide) (by omega)
    rw [hpstep]
    exact Nat.add_le_add_left (linear_le_two_pow hq') _
  have hpos (i n : ℕ) (hn : p i ≤ n) (j : Fin (w i)) :
      p (i + 1) - n + j.val < digitLength b n := by
    have h₁ := hlen i
    have h₂ := digitLength_mono b hn
    have h₃ := hpstep i
    have h₄ := j.isLt
    omega
  let V (i : ℕ) (r : Fin (d i)) (j : Fin (w i)) : Fin b :=
    digitWord b hb (p i + r.val)
      ⟨p (i + 1) - (p i + r.val) + j.val, hpos i _ (Nat.le_add_right _ _) j⟩
  have hmarker (i : ℕ) : ∃ u : Fin (w i) → Fin b, ∀ r : Fin (d i), V i r ≠ u := by
    by_contra! h
    have hcard := Fintype.card_le_of_surjective (V i) (fun u => h u)
    simp only [Fintype.card_fun, Fintype.card_fin] at hcard
    have hlt : d i < b ^ w i := by
      calc
        d i ≤ b ^ q i := Nat.pow_le_pow_left hb _
        _ < b ^ w i := Nat.pow_lt_pow_right hb (Nat.lt_succ_self _)
    exact (hlt.not_ge hcard)
  choose u hu using hmarker
  let initial (n : ℕ) : Fin b :=
    if (digitWord b hb n ⟨0, digitLength_pos b n⟩).val = 0 then ⟨1, by omega⟩
    else ⟨0, by omega⟩
  refine ⟨patch p w u initial s, patch_normal hp hw hlarge u initial s hs, ?_⟩
  intro n hn
  by_cases hn₀ : n < p 0
  · have hfirst := hn 0 (digitLength_pos b n)
    have hinit : patch p w u initial s n = initial n := by simp [patch, hn₀]
    rw [Nat.add_zero, hinit] at hfirst
    have hneq : (initial n).val ≠ (digitWord b hb n ⟨0, digitLength_pos b n⟩).val := by
      unfold initial
      split
      · simpa only [Fin.val_mk, *] using (one_ne_zero : (1 : ℕ) ≠ 0)
      · exact Ne.symm ‹_›
    exact hneq hfirst
  have htile (m : ℕ) : n < p (m + 1) → ∃ i, p i ≤ n ∧ n < p (i + 1) := by
    induction m with
    | zero => exact fun hm => ⟨0, by omega, hm⟩
    | succ m ih =>
      intro hm
      by_cases h : n < p (m + 1)
      · exact ih h
      · exact ⟨m + 1, by omega, hm⟩
  have hnlt : n < p (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hp.id_le (n + 1))
  obtain ⟨i, hi, hi'⟩ := htile n hnlt
  let r : Fin (d i) := ⟨n - p i, by have := hpstep i; omega⟩
  have hr : p i + r.val = n := by dsimp [r]; omega
  apply hu i r
  funext j
  apply Fin.ext
  have hh := hn (p (i + 1) - n + j.val) (hpos i n hi j)
  have heq : n + (p (i + 1) - n + j.val) = p (i + 1) + j.val := by omega
  rw [heq, patch_apply hp hw] at hh
  simpa only [V, hr, digitWord] using hh.symm

private theorem hit {b : ℕ} (hb : 2 ≤ b) {s : ℕ → Fin b} (hs : IsNormal b s) :
    ∃ t : ℕ → Fin b, IsNormal b t ∧ Set.Infinite {n : ℕ | HasSelfPrefix b t n} := by
  let p (i : ℕ) := b ^ (i + 2)
  let w (i : ℕ) := digitLength b (p (i + 1))
  have hg (i : ℕ) : p i + 2 ^ (i + 2) ≤ p (i + 1) := by
    have hbpow : 2 ^ (i + 2) ≤ p i := Nat.pow_le_pow_left hb _
    calc
      _ ≤ p i + p i := Nat.add_le_add_left hbpow _
      _ = p i * 2 := by omega
      _ ≤ p i * b := Nat.mul_le_mul_left _ hb
      _ = p (i + 1) := by simp [p, pow_succ]
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun i => by
    have h := hg i
    have hpos : 0 < 2 ^ (i + 2) := by positivity
    omega
  have hwlen (i : ℕ) : w i = i + 4 := by
    have hn : p (i + 1) ≠ 0 := by dsimp [p]; positivity
    change digitLength b (p (i + 1)) = i + 4
    simp only [digitLength, baseDigits, if_neg hn, List.length_reverse, Nat.length_digits b _ hb hn]
    rw [show p (i + 1) = b ^ (i + 3) from rfl, Nat.log_pow hb]
  have hw (i : ℕ) : p (i + 1) + w i ≤ p (i + 2) := by
    rw [hwlen]
    exact (Nat.add_le_add_left (succ_le_two_pow (i + 1 + 2)) _).trans (hg (i + 1))
  have hd (D : ℕ) : ∃ J : ℕ, ∀ i ≥ J, p i + D * w i ≤ p (i + 1) := by
    refine ⟨4 * (2 * D), fun i hi => ?_⟩
    have h := linear_le_two_pow (D := 2 * D) (q := i + 2) (by omega)
    have hbnd : D * w i ≤ 2 ^ (i + 2) := by
      rw [hwlen]
      calc
        D * (i + 4) ≤ D * (2 * (i + 3)) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * D) * (i + 2 + 1) := by ring
        _ ≤ _ := h
    exact (Nat.add_le_add_left hbnd _).trans (hg i)
  let u (i : ℕ) : Fin (w i) → Fin b := digitWord b hb (p (i + 1))
  refine ⟨patch p w u s s, patch_normal hp hw hd u s s hs, ?_⟩
  have hp' : Function.Injective (fun i : ℕ => p (i + 1)) :=
    (hp.comp (fun _ _ h => Nat.succ_lt_succ h)).injective
  apply (Set.infinite_range_of_injective hp').mono
  rintro _ ⟨i, rfl⟩ j hj
  rw [patch_apply hp hw u s s i ⟨j, hj⟩]
  rfl

end OMA.S_mo_33811

theorem OMA.solution : type_of% @OMA.S_mo_33811.main := by
  intro b hb
  obtain ⟨s, hs⟩ := OMA.S_mo_33811.normal_exists b hb
  exact ⟨OMA.S_mo_33811.avoid hb hs, OMA.S_mo_33811.hit hb hs⟩
