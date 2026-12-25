import OMAStatements.S_mo_309727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309727.main := by
  intro C _ m d R tr ev hinj htr hev
  have hb : ∀ c i, |tr c i| ≤ ((d * R : ℕ) : ℤ) := by
    intro c i
    have h1 : ‖(tr c i : ℂ)‖ ≤ (d : ℝ) * R := by
      rw [htr c i]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (fun j _ => hev c i j)).trans ?_
      simp
    rw [Complex.norm_intCast] at h1
    exact_mod_cast h1
  classical
  let S : Finset (Fin m → ℤ) :=
    Fintype.piFinset (fun _ => Finset.Icc (-((d * R : ℕ) : ℤ)) ((d * R : ℕ) : ℤ))
  have hS : S.card = (2 * d * R + 1) ^ m := by
    have h2 : (((d * R : ℕ) : ℤ) + 1 - -((d * R : ℕ) : ℤ)).toNat = 2 * d * R + 1 := by
      rw [mul_assoc]
      omega
    simp only [S, Fintype.card_piFinset, Int.card_Icc, h2, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [← hS, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn tr ?_ hinj.injOn
  intro c _
  refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
  exact Finset.mem_Icc.2 (abs_le.1 (hb c i))
