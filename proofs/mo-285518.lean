import OMAStatements.S_mo_285518
import Mathlib

open OMA.S_mo_285518

theorem OMA.solution : type_of% @OMA.S_mo_285518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V α B I hI x y hxy
    induction hxy with
    | rel a b hab => exact hI a b hab
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro V B rho hrho n x y hxy
    induction hxy with
    | refl a => simp
    | up hB _ ih =>
      have h1 := hrho _ _ hB
      have habs : |rho _ - rho _| ≤ _ := ih.1
      constructor
      · rw [abs_le] at habs ⊢
        omega
      · omega
    | down hB _ ih =>
      have h1 := hrho _ _ hB
      have habs : |rho _ - rho _| ≤ _ := ih.1
      constructor
      · rw [abs_le] at habs ⊢
        omega
      · omega
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · cases s; simp [blPt, bdPt]
    · cases s; simp [blPt, bdPt]
    · intro h
      have := congrArg SurfInv.rho h
      simp [blPt] at this
  · intro steps
    induction steps with
    | nil =>
      intro s
      simp [applySteps]
    | cons b rest ih =>
      intro s
      cases b with
      | true =>
        rcases ih (blPt s) with ⟨h1, h2, h3, _, h5, h6⟩
        dsimp only [applySteps, blPt] at h1 h2 h3 h5 h6 ⊢
        refine ⟨by omega, h2, by omega, ?_, ?_, ?_⟩
        · intro hno; omega
        · simp only [List.count_cons_self]
          rw [show (true :: rest).count false = rest.count false by simp]
          omega
        · simp only [List.length_cons]
          omega
      | false =>
        rcases ih (bdPt s) with ⟨h1, h2, h3, _, h5, h6⟩
        dsimp only [applySteps, bdPt] at h1 h2 h3 h5 h6 ⊢
        refine ⟨by omega, h2, by omega, ?_, ?_, ?_⟩
        · intro hno; omega
        · simp only [List.count_cons_self]
          rw [show (false :: rest).count true = rest.count true by simp]
          omega
        · simp only [List.length_cons]
          omega
