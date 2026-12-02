import OMAStatements.S_mo_263670
import Mathlib

open Filter Topology Finset

-- adapted from `sum_exp_pos` in proofs/mo-301108.lean
private lemma sumExp_pos {n : ℕ} (z : Fin (n + 1) → ℝ) :
    0 < ∑ j, Real.exp (z j) :=
  Finset.sum_pos (fun j _ => Real.exp_pos (z j)) univ_nonempty

private lemma split_deformed_sum {n : ℕ} (u : Fin (n + 1) → ℝ) (m : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    h * Real.log (∑ j, Real.exp (u j / h)) =
      m + h * Real.log (∑ j, Real.exp ((u j - m) / h)) := by
  have hfactor : (∑ j, Real.exp (u j / h)) =
      Real.exp (m / h) * ∑ j, Real.exp ((u j - m) / h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add, sub_div]
    congr 1
    ring
  rw [hfactor, Real.log_mul (Real.exp_pos _).ne' (sumExp_pos _).ne', Real.log_exp,
    mul_add, mul_div_cancel₀ _ hh]

-- An extremizing term contributes one and every normalized term is at most one.
private lemma log_sum_exp_bounds {n : ℕ} (z : Fin (n + 1) → ℝ)
    {i : Fin (n + 1)} (hi : z i = 0) (hz : ∀ j, z j ≤ 0) :
    0 ≤ Real.log (∑ j, Real.exp (z j)) ∧
      Real.log (∑ j, Real.exp (z j)) ≤ Real.log (n + 1 : ℝ) := by
  have hlower : 1 ≤ ∑ j, Real.exp (z j) := by
    calc
      1 = Real.exp (z i) := by rw [hi, Real.exp_zero]
      _ ≤ _ := Finset.single_le_sum (fun j _ => (Real.exp_pos (z j)).le) (mem_univ i)
  have hupper : (∑ j, Real.exp (z j)) ≤ (n + 1 : ℝ) := by
    calc
      (∑ j, Real.exp (z j)) ≤ ∑ _j : Fin (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Real.exp_le_one_iff.mpr (hz j)
      _ = _ := by simp
  exact ⟨Real.log_nonneg hlower, Real.log_le_log (sumExp_pos z) hupper⟩

private lemma tendsto_deformed_sum {n : ℕ} (u : Fin (n + 1) → ℝ) (m : ℝ)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) {i : Fin (n + 1)} (hi : u i = m)
    (hscaled : ∀ᶠ h in l, h ≠ 0 ∧ ∀ j, (u j - m) / h ≤ 0) :
    Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp (u j / h))) l (𝓝 m) := by
  have hbound : Tendsto (fun h : ℝ => |h| * Real.log (n + 1 : ℝ)) l (𝓝 0) := by
    have hcont : Continuous (fun h : ℝ => |h| * Real.log (n + 1 : ℝ)) :=
      continuous_abs.mul continuous_const
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left hl
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound
  filter_upwards [hscaled] with h hh
  obtain ⟨hlog_nonneg, hlog_le⟩ :=
    log_sum_exp_bounds (fun j => (u j - m) / h) (i := i) (by simp [hi]) hh.2
  rw [Real.dist_eq, split_deformed_sum u m hh.1, add_sub_cancel_left, abs_mul,
    abs_of_nonneg hlog_nonneg]
  exact mul_le_mul_of_nonneg_left hlog_le (abs_nonneg h)

theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  refine ⟨fun h hh => split_deformed_sum u _ hh.ne',
    fun h hh => split_deformed_sum u _ hh.ne, ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty u
    apply tendsto_deformed_sum u _ nhdsWithin_le_nhds hi.symm
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h := hh
    exact ⟨hpos.ne', fun j =>
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_sup' u (mem_univ j))) hpos.le⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty u
    apply tendsto_deformed_sum u _ nhdsWithin_le_nhds hi.symm
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hneg : h < 0 := hh
    exact ⟨hneg.ne, fun j =>
      div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (inf'_le u (mem_univ j))) hneg.le⟩
