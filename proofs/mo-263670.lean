import OMAStatements.S_mo_263670
import Mathlib

namespace H263670
open Filter Topology Finset

lemma split {n : ℕ} (u : Fin (n + 1) → ℝ) (c h : ℝ) (hh : h ≠ 0) :
    h * Real.log (∑ j, Real.exp (u j / h)) =
      c + h * Real.log (∑ j, Real.exp ((u j - c) / h)) := by
  have hs : ∑ j, Real.exp (u j / h) = Real.exp (c / h) * ∑ j, Real.exp ((u j - c) / h) := by
    rw [mul_sum]; congr 1; ext j; rw [← Real.exp_add]; congr 1; field_simp; ring
  have hp : 0 < ∑ j : Fin (n+1), Real.exp ((u j - c) / h) :=
    sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  rw [hs, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
  field_simp

lemma bounds {n : ℕ} (u : Fin (n + 1) → ℝ) (c h : ℝ) (hc : ∃ j, u j = c)
    (hle : ∀ j, (u j - c) / h ≤ 0) :
    0 ≤ Real.log (∑ j, Real.exp ((u j - c) / h)) ∧
      Real.log (∑ j, Real.exp ((u j - c) / h)) ≤ Real.log (n + 1) := by
  obtain ⟨j0, hj0⟩ := hc
  have h1 : 1 ≤ ∑ j, Real.exp ((u j - c) / h) := by
    have := single_le_sum (f := fun j => Real.exp ((u j - c) / h))
      (fun j _ => (Real.exp_pos _).le) (mem_univ j0)
    simp only [hj0, sub_self, zero_div, Real.exp_zero] at this
    exact this
  have h2 : ∑ j, Real.exp ((u j - c) / h) ≤ n + 1 := by
    calc ∑ j, Real.exp ((u j - c) / h) ≤ ∑ _j : Fin (n+1), (1:ℝ) :=
          sum_le_sum (fun j _ => Real.exp_le_one_iff.mpr (hle j))
      _ = n + 1 := by simp
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩

end H263670

open Filter Topology Finset H263670 in
theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  set M := univ.sup' univ_nonempty u
  set m := univ.inf' univ_nonempty u
  have hM : ∃ j, u j = M := by
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty u; exact ⟨j, hj.symm⟩
  have hm : ∃ j, u j = m := by
    obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty u; exact ⟨j, hj.symm⟩
  have hMj : ∀ j, u j ≤ M := fun j => le_sup' u (mem_univ j)
  have hmj : ∀ j, m ≤ u j := fun j => inf'_le u (mem_univ j)
  refine ⟨fun h hh => split u M h hh.ne', fun h hh => split u m h hh.ne, ?_, ?_⟩
  · have key : ∀ h : ℝ, 0 < h → M ≤ h * Real.log (∑ j, Real.exp (u j / h)) ∧
        h * Real.log (∑ j, Real.exp (u j / h)) ≤ M + h * Real.log (n + 1) := by
      intro h hh
      obtain ⟨b1, b2⟩ := bounds u M h hM (fun j => div_nonpos_of_nonpos_of_nonneg
        (by linarith [hMj j]) hh.le)
      rw [split u M h hh.ne']
      constructor
      · nlinarith
      · nlinarith
    have hlim : Tendsto (fun h : ℝ => M + h * Real.log (n + 1)) (𝓝[>] 0) (𝓝 M) := by
      have : Tendsto (fun h : ℝ => M + h * Real.log (n + 1)) (𝓝 0) (𝓝 (M + 0 * Real.log (n+1))) :=
        (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds))
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh using (key h hh).1
    · filter_upwards [self_mem_nhdsWithin] with h hh using (key h hh).2
  · have key : ∀ h : ℝ, h < 0 → m + h * Real.log (n + 1) ≤ h * Real.log (∑ j, Real.exp (u j / h)) ∧
        h * Real.log (∑ j, Real.exp (u j / h)) ≤ m := by
      intro h hh
      obtain ⟨b1, b2⟩ := bounds u m h hm (fun j => div_nonpos_of_nonneg_of_nonpos
        (by linarith [hmj j]) hh.le)
      rw [split u m h hh.ne]
      constructor
      · nlinarith
      · nlinarith
    have hlim : Tendsto (fun h : ℝ => m + h * Real.log (n + 1)) (𝓝[<] 0) (𝓝 m) := by
      have : Tendsto (fun h : ℝ => m + h * Real.log (n + 1)) (𝓝 0) (𝓝 (m + 0 * Real.log (n+1))) :=
        (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds))
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh using (key h hh).1
    · filter_upwards [self_mem_nhdsWithin] with h hh using (key h hh).2
