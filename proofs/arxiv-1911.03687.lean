import OMAStatements.S_arxiv_1911_03687
import Mathlib

namespace Hlp
open OMA.S_arxiv_1911_03687 Filter Topology
noncomputable def net : Network 1 2 where
  input := fun _ _ => 1
  output := fun i _ => if i = 0 then 2 else 0
  rate := fun _ => 1
  rate_pos := fun _ => one_pos
  changes := by intro i h; have := congrFun h 0; fin_cases i <;> simp at this

lemma field_zero (x : State 1) : field net x = 0 := by
  funext j
  simp [field, flux, change, net, Fin.sum_univ_two]; ring

end Hlp
open OMA.S_arxiv_1911_03687 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro h
  obtain ⟨f, B, -, -, -, δ, hδ, hA⟩ := h 1 2 one_pos two_pos Hlp.net (fun _ => 1)
    (fun _ => one_pos) (Hlp.field_zero _) (by
      intro ε hε
      refine ⟨ε, hε, ?_⟩
      intro T hT u hu _ h0 t ht
      have key : ∀ s ∈ Set.Icc (0:ℝ) T, u s = u 0 := by
        intro s hs
        have := norm_image_sub_le_of_norm_deriv_le_segment' (f := u) (f' := fun _ => (0 : State 1)) (C := 0)
          (fun x hx => by have := (hu x (Set.Icc_subset_Icc le_rfl le_rfl hx)).2; rw [Hlp.field_zero] at this; exact this)
          (fun x _ => by simp) s hs
        have h2 : ‖u s - u 0‖ ≤ 0 := by simpa using this
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
      rw [key t ht]; exact h0)
  set x : State 1 := fun _ => 1 + δ/2
  have hx : x ∈ positiveClass Hlp.net (fun _ => 1) := by
    refine ⟨fun _ => by positivity, ?_⟩
    have : x - (fun _ => (1:ℝ)) = (δ/2) • change Hlp.net 0 := by
      funext j; simp [x, change, Hlp.net]; norm_num
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hn : ‖x - (fun _ => (1:ℝ))‖ < δ := by
    rw [pi_norm_lt_iff hδ]; intro j; simp [x]; rw [abs_of_pos (by positivity)]; linarith
  have hT := (hA x hx hn).2 (fun _ => x) ⟨rfl, fun t _ => ⟨fun _ => by positivity, by rw [Hlp.field_zero]; exact hasDerivWithinAt_const _ _ _⟩⟩
  have := tendsto_nhds_unique tendsto_const_nhds hT
  have := congrFun this 0
  simp [x] at this; linarith
