import OMAStatements.S_mo_167493

open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.S_mo_167493

private noncomputable def cut (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private def cell (n : ℕ) : Set ℝ := Ioo (cut (n + 1)) (cut n)

private noncomputable def height (n : ℕ) : ℝ := (-1 : ℝ) ^ n * cut n

private noncomputable def pulse (n : ℕ) (x : ℝ) : ℝ :=
  (cell n).indicator (fun _ => height n) x

private noncomputable def exampleFun (x : ℝ) : ℝ := ∑' n, pulse n x

private lemma cut_pos (n : ℕ) : 0 < cut n := by
  unfold cut
  positivity

private lemma cut_le_one (n : ℕ) : cut n ≤ 1 := by
  unfold cut
  apply inv_le_one_of_one_le₀
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma cut_anti : StrictAnti cut := by
  intro i j hij
  unfold cut
  apply (inv_lt_inv₀ (by positivity) (by positivity)).2
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  linarith

private lemma cell_subset (n : ℕ) : cell n ⊆ D :=
  fun _ hx => ⟨(cut_pos _).trans hx.1, hx.2.trans_le (cut_le_one _)⟩

private lemma cell_before {i j : ℕ} (hij : i < j) {x y : ℝ}
    (hx : x ∈ cell i) (hy : y ∈ cell j) : y < x :=
  hy.2.trans_le (cut_anti.antitone (Nat.succ_le_of_lt hij)) |>.trans hx.1

private lemma cell_unique {i j : ℕ} {x : ℝ} (hi : x ∈ cell i) (hj : x ∈ cell j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (lt_irrefl x (cell_before h hi hj)).elim
  · exact h
  · exact (lt_irrefl x (cell_before h hj hi)).elim

private lemma pulse_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ cell n) :
    pulse n x = height n := indicator_of_mem hx _

private lemma pulse_of_notMem {n : ℕ} {x : ℝ} (hx : x ∉ cell n) :
    pulse n x = 0 := indicator_of_notMem hx _

private lemma exampleFun_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ cell n) :
    exampleFun x = height n := by
  rw [exampleFun, tsum_eq_single n, pulse_of_mem hx]
  exact fun j hj => pulse_of_notMem fun h => hj (cell_unique h hx)

private lemma abs_height (n : ℕ) : |height n| = cut n := by
  rw [height, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (cut_pos n)]

private lemma exampleFun_memLp : MemLp exampleFun ⊤ (volume.restrict D) := by
  have hm : Measurable exampleFun :=
    Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ioo
  apply memLp_top_of_bound hm.aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  by_cases hx : ∃ n, x ∈ cell n
  · obtain ⟨n, hn⟩ := hx
    rw [exampleFun_of_mem hn, abs_height]
    exact cut_le_one n
  · have hzero : exampleFun x = 0 := by
      simp [exampleFun, pulse_of_notMem (fun hn => hx ⟨_, hn⟩)]
    simp [hzero]

/-- On each cell the truncation either agrees with the function or omits just one term. -/
private lemma exampleFun_nice : Nice exampleFun := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  have hcut : cut N < ε := by
    rw [cut, inv_lt_comm₀ (by positivity) hε]
    linarith
  refine ⟨N, fun i => height i, fun i => cell i, fun i => ?_, Eventually.of_forall ?_⟩
  · exact ⟨isOpen_Ioo, isConnected_Ioo (cut_anti (Nat.lt_succ_self _)), cell_subset _⟩
  · intro x
    change |exampleFun x - ∑ i : Fin N, pulse i x| ≤ ε
    by_cases hx : ∃ n, x ∈ cell n
    · obtain ⟨n, hn⟩ := hx
      rw [exampleFun_of_mem hn]
      by_cases h : n < N
      · let k : Fin N := ⟨n, h⟩
        have hsum : ∑ i : Fin N, pulse i x = height n := by
          rw [Finset.sum_eq_single k]
          · exact pulse_of_mem hn
          · intro i _ hi
            apply pulse_of_notMem
            intro hx
            exact hi (Fin.ext (cell_unique hx hn))
          · simp
        simpa [hsum] using hε.le
      · have hsum : ∑ i : Fin N, pulse i x = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          apply pulse_of_notMem
          intro hi
          exact h (cell_unique hi hn ▸ i.isLt)
        rw [hsum, sub_zero, abs_height]
        exact ((cut_anti.antitone (le_of_not_gt h)).trans hcut.le)
    · have hzero (n : ℕ) : pulse n x = 0 := pulse_of_notMem fun hn => hx ⟨n, hn⟩
      simpa [exampleFun, hzero] using hε.le

/-- Every cell has positive measure, so it contains a point where the representative agrees. -/
private lemma exists_cell_eq {g : ℝ → ℝ}
    (h : exampleFun =ᵐ[volume.restrict D] g) (n : ℕ) :
    ∃ x ∈ cell n, g x = height n := by
  have hvol : 0 < volume (cell n) :=
    isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (cut_anti (Nat.lt_succ_self n)))
  have : NeZero (volume.restrict (cell n)) :=
    ⟨fun hzero => hvol.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ univ) hzero)⟩
  have heq : ∀ᵐ x ∂volume.restrict (cell n), exampleFun x = g x :=
    ae_restrict_of_ae_restrict_of_subset (cell_subset n) h
  exact ((ae_restrict_mem (μ := volume) (s := cell n) measurableSet_Ioo).and heq
    |>.mono fun x hx => ⟨hx.1, hx.2.symm.trans (exampleFun_of_mem hx.1)⟩).exists

private lemma cut_le_dist_height (n : ℕ) : cut n ≤ dist (height (n + 1)) (height n) := by
  have hh : height (n + 1) - height n = (-1 : ℝ) ^ n * (-(cut (n + 1) + cut n)) := by
    simp only [height, pow_succ]
    ring
  rw [Real.dist_eq, hh, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg,
    abs_of_pos (add_pos (cut_pos _) (cut_pos _))]
  linarith [cut_pos (n + 1)]

/-- Variation along the selected points dominates the harmonic partial sums. -/
private lemma no_boundedVariation_rep {g : ℝ → ℝ}
    (h : exampleFun =ᵐ[volume.restrict D] g) : ¬ BoundedVariationOn g D := by
  intro hg
  choose x hx hgx using exists_cell_eq h
  have hxanti : Antitone x := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (cell_before hij (hx i) (hx j)).le
  have hcomp : eVariationOn (g ∘ x) univ ≤ eVariationOn g D :=
    eVariationOn.comp_le_of_antitoneOn g x (hxanti.antitoneOn _)
      (fun i _ => cell_subset i (hx i))
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, cut n ≤ (eVariationOn g D).toReal := by
    have hle : (∑ n ∈ Finset.range N, ENNReal.ofReal (cut n)) ≤ eVariationOn g D := by
      calc
        _ ≤ ∑ n ∈ Finset.range N, edist ((g ∘ x) (n + 1)) ((g ∘ x) n) := by
          apply Finset.sum_le_sum
          intro n _
          rw [Function.comp_apply, Function.comp_apply, hgx, hgx, edist_dist]
          exact ENNReal.ofReal_le_ofReal (cut_le_dist_height n)
        _ ≤ eVariationOn (g ∘ x) univ := eVariationOn.sum_le monotone_id (fun _ => mem_univ _)
        _ ≤ eVariationOn g D := hcomp
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => (cut_pos n).le)] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hg).1 hle
  have hdiv : Tendsto (fun N => ∑ n ∈ Finset.range N, cut n) atTop atTop := by
    simpa only [cut, one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (hdiv.eventually (eventually_gt_atTop (eVariationOn g D).toReal)).exists
  exact (not_lt_of_ge (hsum N)) hN

end OMA.S_mo_167493

open OMA.S_mo_167493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167493.main) := by
  intro h
  obtain ⟨g, heq, hBV⟩ := (h exampleFun exampleFun_memLp).mp exampleFun_nice
  exact no_boundedVariation_rep heq hBV
