import OMAStatements.S_arxiv_1901_03787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03787.main := by
  intro p w hw
  obtain ⟨a, b⟩ := w
  intro c top
  have hc : ∀ i, c i = min (p-1) (a i + b i) := fun i => by
    simp [c, Finsupp.mapRange_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    show c i ≤ p - 1
    rw [hc]; exact min_le_left _ _
  · refine ⟨c - a, fun i => ?_, ?_, ?_⟩
    · have : a i ≤ p - 1 := hw i
      simp only [top, Finsupp.coe_tsub, Pi.sub_apply, hc]; omega
    · ext i
      have : a i ≤ p - 1 := hw i
      simp only [top, Finsupp.coe_tsub, Pi.sub_apply, hc]; omega
    · ext i
      have : a i ≤ p - 1 := hw i
      simp only [top, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply, hc]; omega
  · rintro x hx ⟨m, hm, h1, h2⟩
    refine ⟨c - x.1, fun i => ?_, ?_, ?_⟩
    · have := hx i; have := hm i
      simp only [top, Finsupp.coe_tsub, Pi.sub_apply, hc]
      have h3 := congrArg (fun f => f i) h1
      have h4 := congrArg (fun f => f i) h2
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply] at h3 h4
      omega
    · ext i
      have := hx i; have := hm i
      have h3 := congrArg (fun f => f i) h1
      have h4 := congrArg (fun f => f i) h2
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply] at h3 h4
      simp only [top, Finsupp.coe_tsub, Pi.sub_apply, hc]
      omega
    · ext i
      have := hx i; have := hm i
      have h3 := congrArg (fun f => f i) h1
      have h4 := congrArg (fun f => f i) h2
      have h5 : a i ≤ p - 1 := hw i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply] at h3 h4
      simp only [top, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply, hc]
      omega
