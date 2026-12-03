import OMAStatements.S_arxiv_2602_06011
import Mathlib

open OMA.S_arxiv_2602_06011
open scoped BigOperators

lemma oma_cluster_sign_sum (n : ℕ) :
    (∑ b : Bool, OMA.S_arxiv_2602_06011.sign b ^ n) =
      if Even n then (2 : ℤ) else 0 := by
  rw [Fintype.sum_bool]
  change (-1 : ℤ) ^ n + (1 : ℤ) ^ n = _
  rw [one_pow, neg_one_pow_eq_ite]
  by_cases h : Even n <;> norm_num [h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  let n : C → ℕ := fun c => (A.filter fun v => cluster v = c).card
  calc
    (∑ spins : C → Bool, ∏ v ∈ A, OMA.S_arxiv_2602_06011.sign (spins (cluster v))) =
        ∑ spins : C → Bool, ∏ c : C, OMA.S_arxiv_2602_06011.sign (spins c) ^ n c := by
      refine Finset.sum_congr rfl ?_
      intro spins _
      simpa only [Finset.prod_const, n] using
        (Finset.prod_fiberwise' A cluster
          (fun c => OMA.S_arxiv_2602_06011.sign (spins c))).symm
    _ = ∏ c : C, ∑ b : Bool, OMA.S_arxiv_2602_06011.sign b ^ n c :=
      (Fintype.prod_sum (κ := fun _ : C => Bool)
        (fun c b => OMA.S_arxiv_2602_06011.sign b ^ n c)).symm
    _ = ∏ c : C, (if Even (n c) then (2 : ℤ) else 0) := by
      exact Finset.prod_congr rfl (fun c _ => oma_cluster_sign_sum (n c))
    _ = if ∀ c : C, Even (n c) then (2 : ℤ) ^ Fintype.card C else 0 := by
      by_cases h : ∀ c : C, Even (n c)
      · rw [if_pos h]
        calc
          (∏ c : C, (if Even (n c) then (2 : ℤ) else 0)) = ∏ _c : C, (2 : ℤ) :=
            Finset.prod_congr rfl (fun c _ => if_pos (h c))
          _ = (2 : ℤ) ^ Fintype.card C := by
            simp only [Finset.prod_const, Finset.card_univ]
      · rw [if_neg h]
        obtain ⟨c, hc⟩ := not_forall.mp h
        exact Finset.prod_eq_zero
          (f := fun d : C => if Even (n d) then (2 : ℤ) else 0)
          (Finset.mem_univ c) (if_neg hc)
