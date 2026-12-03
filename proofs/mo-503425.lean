import OMAStatements.S_mo_503425
import Mathlib

open OMA.S_mo_503425 in
theorem OMA.solution : type_of% @OMA.S_mo_503425.main := by
  rintro ⟨inc, rS, rL, -, -, h3, h4⟩
  have hsub : ∀ U V : SmallCover, U = V := by
    have : ∀ U : SmallCover, (U : Set ℝ) = centers := by
      rintro ⟨U, x, hx, rfl⟩
      simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      ext y
      simp only [centers, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Metric.mem_ball, Real.dist_eq]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩
        rcases hx with rfl | rfl <;> rcases h with rfl | rfl <;> norm_num [abs_lt]
    intro U V; exact Subtype.ext ((this U).trans (this V).symm)
  let U0 : SmallCover := ⟨centers ∩ Metric.ball (1/4) 1, 1/4, by simp [centers], rfl⟩
  have e := h4 U0
  rw [hsub (rS U0) U0] at e
  have h := h3 (inc U0)
  rw [← e] at h
  clear e
  generalize inc U0 = V0 at h
  obtain ⟨V, x, hx, hV⟩ := V0
  subst hV
  simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have : (1:ℝ) ∈ augmented ∩ Metric.ball (-(1/4)) 1 :=
      h ⟨-1, by simp [augmented, Real.dist_eq, abs_lt]; norm_num, by simp⟩
    have := this.2; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at this; norm_num at this
  · have : (-1:ℝ) ∈ augmented ∩ Metric.ball (1/4) 1 :=
      h ⟨1, by simp [augmented, Real.dist_eq, abs_lt]; norm_num, by simp⟩
    have := this.2; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at this; norm_num at this
