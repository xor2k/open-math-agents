import OMAStatements.S_mo_353514

open OMA.S_mo_353514
open OMA.S_mo_353514.Term

namespace SmallBLC

private theorem lower (t : Term) : 2 ≤ size t := by
  cases t <;> simp only [size] <;> omega

private theorem small (t : Term) (hc : ClosedAt 0 t) (hs : size t ≤ 7) :
    t = lam (var 0) ∨ t = lam (lam (var 0)) ∨ t = lam (lam (var 1)) := by
  cases t with
  | var n => simp [ClosedAt] at hc
  | app a b =>
    simp only [ClosedAt, size] at hc hs
    have ha : 4 ≤ size a := by
      cases a with
      | var n => simp [ClosedAt] at hc
      | lam u => have := lower u; simp only [size]; omega
      | app u v => have := lower u; simp only [size]; omega
    have := lower b
    omega
  | lam a =>
    cases a with
    | var n =>
      simp only [ClosedAt] at hc
      left
      rw [show n = 0 by omega]
    | app u v =>
      have := lower u
      have := lower v
      simp only [size] at hs
      omega
    | lam b =>
      cases b with
      | var n =>
        simp only [size] at hs
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
      | lam u =>
        have := lower u
        simp only [size] at hs
        omega
      | app u v =>
        have := lower u
        simp only [size] at hs
        omega

private theorem normalVar (n : ℕ) : IsNormal (var n) := by
  intro u h
  cases h

private theorem normalLam {t : Term} (ht : IsNormal t) : IsNormal (lam t) := by
  intro u h
  cases h with
  | lam h => exact ht _ h

private theorem normalDelta : IsNormal (lam (app (var 0) (var 0))) := by
  apply normalLam
  intro u h
  cases h with
  | appL h => cases h
  | appR h => cases h

private theorem fixed {u : Term} (h : Step omegaTerm u) : u = omegaTerm := by
  unfold omegaTerm at *
  cases h with
  | beta => rfl
  | appL h => exact (normalDelta _ h).elim
  | appR h => exact (normalDelta _ h).elim

private theorem reachable (u : Term) (h : Relation.ReflTransGen Step omegaTerm u) :
    u = omegaTerm := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [ih] at h; exact fixed h

end SmallBLC

open SmallBLC

theorem OMA.solution : type_of% @OMA.S_mo_353514.main := by
  refine ⟨?_, ?_, normalLam (normalVar 0), ?_, normalLam (normalLam (normalVar 0)),
    ?_, normalLam (normalLam (normalVar 1)), ?_, rfl, reachable, ?_⟩
  · intro t hc
    by_cases hs : size t ≤ 7
    · rcases small t hc hs with rfl | rfl | rfl <;> simp [size]
    · omega
  · intro t
    constructor
    · rintro ⟨hc, hs⟩
      rcases small t hc (by omega) with rfl | rfl | rfl <;> simp_all [size]
    · rintro rfl
      simp [ClosedAt, size]
  · intro t
    constructor
    · rintro ⟨hc, hs⟩
      rcases small t hc (by omega) with rfl | rfl | rfl <;> simp_all [size]
    · rintro rfl
      simp [ClosedAt, size]
  · intro t
    constructor
    · rintro ⟨hc, hs⟩
      rcases small t hc (by omega) with rfl | rfl | rfl <;> simp_all [size]
    · rintro rfl
      simp [ClosedAt, size]
  · simp [omegaTerm, ClosedAt]
  · rintro ⟨u, h, hn⟩
    rw [reachable u h] at hn
    exact hn _ (Step.beta _ _)
