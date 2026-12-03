import OMAStatements.S_arxiv_2312_17577

open OMA.S_arxiv_2312_17577

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_17577.main := by
  intro n m r N Ω A Abar B Bbar M hM C hC x w z v
  have step (a b c : Fin n → ℝ) (d : Fin r → ℝ) (e : ℝ) :
      (b = A a + B (M (c - Abar a, d)) + e • (Abar a + Bbar (M (c - Abar a, d)))) ↔
      a = C b - C (B (M (c, 0))) - C (B (M (0, d))) - e • C c := by
    have coordinates : (c - Abar a, d) = (c, 0) + (0, d) - (Abar a, 0) := by
      ext <;> simp
    have drift : A a + B (M (c - Abar a, d)) =
        C.symm a + B (M (c, 0)) + B (M (0, d)) := by
      simp only [coordinates, map_add, map_sub, hC]
      abel
    have noise : Abar a + Bbar (M (c - Abar a, d)) = c := by
      rw [hM]
      abel
    rw [noise, drift]
    calc
      _ ↔ C b = C (C.symm a + B (M (c, 0)) + B (M (0, d)) + e • c) :=
        C.injective.eq_iff.symm
      _ ↔ _ := by
        simp only [map_add, map_smul, LinearEquiv.apply_symm_apply]
        constructor <;> intro h <;> rw [h] <;> abel
  exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun ω =>
    step (x k ω) (x (k + 1) ω) (z k ω) (v k ω) (w k ω)
