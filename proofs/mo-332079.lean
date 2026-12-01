import OMAStatements.S_mo_332079
import Mathlib

open scoped BigOperators
open OMA.S_mo_332079 Polynomial

private lemma card_offLine (d : ℕ) : Fintype.card (OffLine d) = (d + 1).choose 2 := by
  simp only [OffLine, Fintype.card_sigma, Fintype.card_fin]
  induction d with
  | zero => simp [Nat.choose]
  | succ d ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [ih, Nat.choose_succ_succ (d + 1) 1, Nat.choose_one_right]

private lemma finrank_evalPoints_ker (K : Type) [Field K] (s : Finset K) (b : ℕ) :
    Module.finrank K (LinearMap.ker (evalPoints K s b)) = b - s.card := by
  classical
  by_cases h : s.card ≤ b
  · let e := Lagrange.funEquivDegreeLT (s := s) (v := id) (fun _ _ _ _ hxy => hxy)
    have hsurj : Function.Surjective (evalPoints K s b) := by
      intro f
      obtain ⟨p, hp⟩ := e.surjective f
      exact ⟨⟨p.val, degreeLT_mono h p.property⟩, hp⟩
    have hdim : Module.finrank K (degreeLT K b) = b := by
      simpa using Module.finrank_eq_card_basis (degreeLT.basis K b)
    have hrank := (evalPoints K s b).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe,
      hdim] at hrank
    omega
  · have hle : b ≤ s.card := Nat.le_of_not_ge h
    have hker : LinearMap.ker (evalPoints K s b) = ⊥ := by
      refine LinearMap.ker_eq_bot'.mpr ?_
      intro p hp
      apply Subtype.ext
      change (p : K[X]) = 0
      refine eq_zero_of_degree_lt_of_eval_finset_eq_zero s
        ((mem_degreeLT.mp p.property).trans_le (WithBot.coe_le_coe.mpr hle)) ?_
      intro x hx
      exact congrFun hp ⟨x, hx⟩
    rw [hker, finrank_bot, Nat.sub_eq_zero_of_le hle]

theorem OMA.solution : type_of% @OMA.S_mo_332079.main := by
  intro K _ _ d s infinity
  have hcard : Nat.card (LinearMap.ker (evalPoints K s (d + 1 - infinity.toNat))) =
      Nat.card K ^ (d + 1 - (s.card + infinity.toNat)) := by
    rw [Module.natCard_eq_pow_finrank (K := K), finrank_evalPoints_ker, Nat.sub_sub,
      Nat.add_comm infinity.toNat s.card]
  rw [Projectivization.card'', Nat.card_prod, Nat.card_fun, hcard,
    Nat.card_eq_fintype_card (α := OffLine d), card_offLine, ← pow_add]
