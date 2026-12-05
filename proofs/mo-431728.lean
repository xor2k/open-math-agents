import OMAStatements.S_mo_431728
open OMA.S_mo_431728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431728.main) := by
  intro h
  obtain ⟨q, hq, hn, D, hc, d, he, hh⟩ := h 2 (by decide)
  let E := EuclideanSpace ℂ (Fin 2)
  let U : Set E := Metric.ball 0 1 \ {0}
  have hComplete : CompleteSpace ↥U := hh
  have hClosed : IsClosed U := by
    apply IsComplete.isClosed
    exact?
  have hZero : (0 : E) ∈ closure U := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let r : ℝ := min (ε / 2) (1 / 2)
    have hr : 0 < r := lt_min (by linarith) (by norm_num)
    have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
    have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let z : E := (r : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    have hz : ‖z‖ = r := by
      have hs : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by
        first | simpa using EuclideanSpace.norm_single (0 : Fin 2) (1 : ℂ) | exact?
      simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hs]
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · simpa [Metric.mem_ball, hz] using hr1
    · intro hz0
      have hz0' : z = 0 := hz0
      rw [hz0', norm_zero] at hz
      linarith
    · simpa [dist_comm, dist_eq_norm, hz] using hrε
  rw [hClosed.closure_eq] at hZero
  exact hZero.2 rfl
