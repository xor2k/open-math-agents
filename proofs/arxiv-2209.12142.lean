import OMAStatements.S_arxiv_2209_12142
import Mathlib

open OMA.S_arxiv_2209_12142 Set

namespace OMA_Helpers

def g0 : Game 0 where
  graph := ⊥
  regulatorAdjacent := fun i => i.elim0
  input := 0
  running := fun i => i.elim0
  terminal := fun i => i.elim0
  runningSymm := fun i => i.elim0
  terminalSymm := fun i => i.elim0
  horizon := 1
  horizonPos := one_pos

lemma key (u : ℝ → ℝ) (a : ℝ → Fin 0 → ℝ) (x : ℝ → State 0) (hd : g0.dynamics u a x)
    (v : Vertex 0) : ∀ t ∈ Icc (0:ℝ) 1, Real.exp (-t) * x t v = x 0 v := by
  have hder : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => Real.exp (-s) * x s v) 0 (Icc 0 1) t := by
    intro t ht
    have h1 := hd t ht v
    have h2 : HasDerivWithinAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) (Icc 0 1) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt
    have h3 := h2.mul h1
    refine h3.congr_deriv ?_
    have e : g0.input v = 0 := rfl
    simp [e]
  have hc : ContinuousOn (fun s => Real.exp (-s) * x s v) (Icc 0 1) :=
    fun t ht => (hder t ht).continuousWithinAt
  have := constant_of_has_deriv_right_zero hc (fun t ht =>
    (hder t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
  intro t ht
  have h := this t ht
  simpa using h

lemma ass : g0.assumptionOne := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro initial u _
  refine ⟨fun _ i => i.elim0, fun t v => Real.exp t * initial v, by simp, ?_, ?_, ?_⟩
  · intro i; exact i.elim0
  · intro t ht v
    have := ((Real.hasDerivAt_exp t).mul_const (initial v)).hasDerivWithinAt (s := Icc 0 g0.horizon)
    refine this.congr_deriv ?_
    have e : g0.input v = 0 := rfl
    simp [e]
  · intro i; exact i.elim0

lemma notctrl : ¬ g0.controllable := by
  intro h
  obtain ⟨u, a, x, _, h0, h1, hn⟩ := h (fun _ => 1) (fun _ => 0)
  have := key u a x hn.2.1 0 1 ⟨zero_le_one, le_rfl⟩
  have h1' : x 1 0 = 0 := by
    have := congrFun h1 0
    simpa [g0] using this
  have h0' : x 0 0 = 1 := congrFun h0 0
  rw [h1', h0'] at this
  simp at this

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_12142.main) := by
  intro h
  obtain ⟨p, _, v, w, hne, _⟩ := h 0 OMA_Helpers.g0 OMA_Helpers.ass OMA_Helpers.notctrl
  exact hne (Subsingleton.elim (α := Fin 1) v w)
