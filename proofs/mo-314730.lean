import OMAStatements.S_mo_314730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314730.main := by
  intro G _ e t ρ assoc central h0 hup hdown he hmul htr
  have hc : ∀ y, OMA.S_mo_314730.hyp t * y = y * OMA.S_mo_314730.hyp t := by
    apply central
    intro i
    by_cases hi : i = 0
    · subst hi; exact h0
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      unfold OMA.S_mo_314730.hyp
      rw [assoc, ← hdown j, ← assoc, ← hup j, assoc]
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H; have := congrArg (fun x => ρ x (0,1,0,0)) H
    simp [OMA.S_mo_314730.hyp, OMA.S_mo_314730.up, OMA.S_mo_314730.down, hmul, htr, he, OMA.S_mo_314730.trans] at this
  · intro H; have := congrArg (fun x => ρ x (0,1,0,0)) H
    simp [OMA.S_mo_314730.hyp, OMA.S_mo_314730.up, OMA.S_mo_314730.down, hmul, htr, he, OMA.S_mo_314730.trans] at this
  · intro H; have := congrArg (fun x => ρ x (0,1,0,0)) H
    simp [OMA.S_mo_314730.hyp, OMA.S_mo_314730.up, OMA.S_mo_314730.down, hmul, htr, he, OMA.S_mo_314730.trans] at this
  · intro H; have := congrArg (fun x => ρ x (0,1,0,0)) H
    simp [OMA.S_mo_314730.hyp, OMA.S_mo_314730.up, OMA.S_mo_314730.down, hmul, htr, he, OMA.S_mo_314730.trans] at this
  · intro H; have := congrArg (fun x => ρ x (0,1,0,0)) H
    simp [OMA.S_mo_314730.hyp, OMA.S_mo_314730.up, OMA.S_mo_314730.down, hmul, htr, he, OMA.S_mo_314730.trans] at this
  · intro H; have := congrArg (fun x => ρ x (0,1,0,0)) H
    simp [OMA.S_mo_314730.hyp, OMA.S_mo_314730.up, OMA.S_mo_314730.down, hmul, htr, he, OMA.S_mo_314730.trans] at this
  · intro C tw act hinj hcanc hact hcomp x
    have hx : ∀ y, act (OMA.S_mo_314730.hyp t) y = y := by
      intro y
      apply hinj
      apply hcanc _ _ (OMA.S_mo_314730.hyp t)
      rw [hact, hc]
    refine ⟨hx x, by rw [hcomp, hx], fun P => ?_⟩
    rw [hcomp, hx, hx]
    cases P x <;> cases P (act (t 0) x) <;> rfl
