import OMAStatements.S_mo_83013

namespace OMA.Helper83013
open OMA.S_mo_83013

lemma hasFDeriv_g (p : ℝ × ℝ) :
    HasFDerivAt g (ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => q.1 + q.2 * q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
        + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_fst).add ((hasFDerivAt_snd).mul (hasFDerivAt_snd))
  have hg : g = fun q : ℝ × ℝ => q.1 + q.2 * q.2 := by
    funext q; simp [g, sq]
  rw [hg]
  refine h.congr_fderiv ?_
  ext <;> simp; ring

lemma fib_zero_eq (q r : Fib (⟨0, Set.mem_Ici.mpr le_rfl⟩ : B)) : q = r := by
  have key : ∀ s : Fib (⟨0, Set.mem_Ici.mpr le_rfl⟩ : B), s.1.1.val = 0 ∧ s.1.2 = 0 := by
    intro s
    have h := congrArg Subtype.val s.2
    simp only [π, g] at h
    have h1 := s.1.1.2
    simp only [Set.mem_Ici] at h1
    have h2 := sq_nonneg s.1.2
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨a1, a2⟩ := key q
  obtain ⟨b1, b2⟩ := key r
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext; rw [a1, b1]
  · rw [a2, b2]

end OMA.Helper83013

open OMA.S_mo_83013 OMA.Helper83013 in
theorem OMA.solution : type_of% @OMA.S_mo_83013.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    refine ⟨(b, 0), ?_⟩
    apply Subtype.ext
    simp [π, g]
  · unfold g
    fun_prop
  · intro p t
    refine ⟨(t, 0), ?_⟩
    rw [(hasFDeriv_g _).fderiv]
    simp
  · intro h
    obtain ⟨U, hU, h0, hc⟩ := h ⟨0, Set.mem_Ici.mpr le_rfl⟩
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU _ h0
    let c : B := ⟨ε / 2, by simp only [Set.mem_Ici]; positivity⟩
    have hcU : c ∈ U := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq]
      simp only [c, Real.dist_eq, sub_zero]
      rw [abs_of_pos (by positivity)]
      linarith
    obtain ⟨e⟩ := hc c hcU
    let a1 : Fib c := ⟨(c, 0), by apply Subtype.ext; simp [π, g, c]⟩
    let a2 : Fib c := ⟨(⟨0, Set.mem_Ici.mpr le_rfl⟩, Real.sqrt (ε / 2)), by
      apply Subtype.ext
      simp only [π, g, c]
      rw [Real.sq_sqrt (by positivity)]
      ring⟩
    have heq : a1 = a2 := e.injective (fib_zero_eq _ _)
    have := congrArg (fun a : Fib c => a.1.1.val) heq
    simp [a1, a2, c] at this
    linarith
