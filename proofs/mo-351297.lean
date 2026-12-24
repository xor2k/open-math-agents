import OMAStatements.S_mo_351297
import Mathlib

namespace OMA_Helpers
open MeasureTheory Set Laplacian OMA.S_mo_351297.BallPDE

lemma cube_neg (a : ℝ) : (-a) ^ (3:ℝ) = -(a ^ (3:ℝ)) := by
  have h : (3:ℝ) = ((3:ℕ):ℝ) := by norm_num
  rw [h, Real.rpow_natCast, Real.rpow_natCast]
  ring

lemma energy_neg {n : ℕ} (t : ℝ) (u : FieldOn n) : energy 3 t (-u) = energy 3 t u := by
  unfold energy
  congr 1
  funext x
  rw [fderiv_neg, norm_neg, Pi.neg_apply, cube_neg]
  ring

lemma solution_neg {n : ℕ} {t : ℝ} {u : FieldOn n} (h : solution 3 t u) :
    solution 3 t (-u) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.neg, fun x hx => by simp [h2 x hx], fun x hx => ⟨Or.inr ⟨3, by norm_num⟩, ?_⟩, ?_⟩
  · have hc : ContDiffAt ℝ 2 u x :=
      h1.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
        Metric.ball_subset_closedBall)
    have e : (Δ (-u)) x = -(Δ u) x := by
      have := InnerProductSpace.laplacian_smul (-1 : ℝ) hc
      simpa using this
    rw [e, Pi.neg_apply, cube_neg]
    have := (h3 x hx).2
    linarith
  · simpa using h4

lemma ground_neg {n : ℕ} {t : ℝ} {u : FieldOn n} (h : ground 3 t u) : ground 3 t (-u) :=
  ⟨solution_neg h.1, fun v hv => by rw [energy_neg]; exact h.2 v hv⟩

lemma pairing_neg {n : ℕ} (v u : FieldOn n) : pairing v (-u) = - pairing v u := by
  simp [pairing, integral_neg]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_351297.BallPDE in
theorem OMA.solution : type_of% @OMA.S_mo_351297.main := by
  intro H
  have ha : admissible 3 3 := by
    unfold admissible
    norm_num
  obtain ⟨h1, hex⟩ := H 3 3 ha
  obtain ⟨w, hw⟩ := hex 1 ⟨one_pos, h1⟩
  have key : ∀ t : ℝ, ∃ u : FieldOn 3, (t ∈ Set.Ioo 0 (first 3) → ground 3 t u) ∧
      (t ≠ 1 → pairing w u ≤ 0) ∧ (t = 1 → u = w) := by
    intro t
    by_cases h : t = 1
    · subst h
      exact ⟨w, fun _ => hw, fun h => absurd rfl h, fun _ => rfl⟩
    by_cases ht : t ∈ Set.Ioo 0 (first 3)
    · obtain ⟨u, hu⟩ := hex t ht
      rcases le_total (pairing w u) 0 with h0 | h0
      · exact ⟨u, fun _ => hu, fun _ => h0, fun h' => absurd h' h⟩
      · exact ⟨-u, fun _ => ground_neg hu, fun _ => by rw [pairing_neg]; linarith,
          fun h' => absurd h' h⟩
    · exact ⟨0, fun h' => absurd h' ht, fun _ => by simp [pairing], fun h' => absurd h' h⟩
  choose U hU1 hU2 hU3 using key
  have hnc : ¬ ContinuousAt (fun t => pairing w (U t)) 1 := by
    intro hc
    have hpos : 0 < pairing w (U 1) := by
      rw [hU3 1 rfl]
      have := hw.1.2.2.2
      simpa [pairing, pow_two] using this
    have hev := (hc.eventually (lt_mem_nhds hpos)).filter_mono
      (nhdsWithin_le_nhds (s := {(1:ℝ)}ᶜ))
    obtain ⟨t, ht, hne⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd ht (not_lt.mpr (hU2 t hne))
  exact ⟨3, 3, ha, h1, U, w, fun t ht => hU1 t ht, hw.1.1, hnc,
    fun hd => hnc hd.continuousAt⟩
