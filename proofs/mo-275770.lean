import OMAStatements.S_mo_275770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275770.main := by
  intro n T
  constructor
  · rintro ⟨a, ha1, ha2⟩
    exact ⟨⟨a, ha1⟩, ⟨a, ha2⟩⟩
  · rintro ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
    let line : Fin n → Polynomial ℝ :=
      fun i => Polynomial.C (a₁ i) + Polynomial.X * Polynomial.C (a₂ i - a₁ i)
    have hline : ∀ t i, (line i).eval t = a₁ i + t * (a₂ i - a₁ i) := by
      intro t i
      simp [line]
    let p : Polynomial ℝ :=
      ∑ i, ∑ j, ∑ k, Polynomial.C (T i j k) * line i * line j * line k
    have hp_eval : ∀ t, p.eval t =
        OMA.S_mo_275770.cube T (fun i => a₁ i + t * (a₂ i - a₁ i)) := by
      intro t
      simp [p, OMA.S_mo_275770.cube, hline, Polynomial.eval_finset_sum]
    let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
      Matrix.of fun i j => ∑ k, Polynomial.C (T i j k) * line k
    let q : Polynomial ℝ := M.det
    have hq_eval : ∀ t, q.eval t =
        (OMA.S_mo_275770.lefschetzMatrix T (fun i => a₁ i + t * (a₂ i - a₁ i))).det := by
      intro t
      change (Polynomial.evalRingHom t) M.det = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [M, OMA.S_mo_275770.lefschetzMatrix, hline, Polynomial.eval_finset_sum]
    have hp_ne : p ≠ 0 := by
      intro h0
      apply ha₁
      have h := hp_eval 0
      simp [h0] at h
      exact h.symm
    have hq_ne : q ≠ 0 := by
      intro h0
      apply ha₂
      have h := hq_eval 1
      simp [h0] at h
      exact h.symm
    have hpq_ne : p * q ≠ 0 := mul_ne_zero hp_ne hq_ne
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (p * q).eval t ≠ 0 := by
      by_contra h
      push_neg at h
      exact hpq_ne (Polynomial.funext fun t => by simpa using h t)
    have hpt : p.eval t ≠ 0 := by
      intro h0
      exact ht (by simp [h0])
    have hqt : q.eval t ≠ 0 := by
      intro h0
      exact ht (by simp [h0])
    exact ⟨fun i => a₁ i + t * (a₂ i - a₁ i), by rwa [← hp_eval t], by rwa [← hq_eval t]⟩
