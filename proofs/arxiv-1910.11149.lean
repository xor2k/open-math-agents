import OMAStatements.S_arxiv_1910_11149

open Module OMA.S_arxiv_1910_11149

private lemma firstLine_eq_prod (m : ℕ) :
    firstLine m = (⊤ : Submodule ℝ ℝ).prod ((⊥ : Submodule ℝ (Fin m → ℝ)).prod ⊥) := by
  rw [Submodule.prod_bot]
  ext x
  simp only [firstLine, Submodule.mem_span_singleton, Submodule.mem_prod,
    Submodule.mem_top, true_and, Submodule.mem_bot]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro hx
    refine ⟨x.1, Prod.ext (by simp) ?_⟩
    change x.1 • (0 : (Fin m → ℝ) × ℝ) = x.2
    rw [smul_zero, hx]

private lemma finrank_firstLine (m : ℕ) : finrank ℝ (firstLine m) = 1 := by
  apply finrank_span_singleton
  exact fun h => one_ne_zero (congrArg Prod.fst h)

private lemma firstLine_le_lastHyperplane (m : ℕ) :
    firstLine m ≤ lastHyperplane m := by
  rw [firstLine_eq_prod, lastHyperplane]
  exact Submodule.prod_mono le_rfl (Submodule.prod_mono bot_le le_rfl)

private lemma exchangedFlag_le_lastHyperplane (m r : ℕ) :
    exchangedFlag m r ≤ lastHyperplane m :=
  Submodule.prod_mono le_rfl (Submodule.prod_mono le_top le_rfl)

private lemma finrank_inf_exchangedFlag {m : ℕ} (U : Submodule ℝ (Ambient m))
    (hline : firstLine m ≤ U) (hhyper : U ≤ lastHyperplane m) (r : ℕ) :
    finrank ℝ ↥(U ⊓ exchangedFlag m r) = finrank ℝ ↥(U ⊓ oppositeFlag m r) + 1 := by
  have hflag : exchangedFlag m r = firstLine m ⊔ (oppositeFlag m r ⊓ lastHyperplane m) := by
    simp [firstLine_eq_prod, exchangedFlag, oppositeFlag, lastHyperplane]
  have hsplit : U ⊓ exchangedFlag m r = (U ⊓ oppositeFlag m r) ⊔ firstLine m := by
    rw [hflag, inf_comm U, sup_inf_assoc_of_le _ hline, inf_assoc, inf_eq_right.mpr hhyper,
      inf_comm (oppositeFlag m r) U, sup_comm]
  rw [hsplit, firstLine]
  apply Submodule.finrank_sup_span_singleton
  simp [oppositeFlag]

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  ext U
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hU, hline, hhyper, hI⟩
    refine ⟨hU, ?_, ?_⟩
    · rw [inf_eq_right.mpr hline, finrank_firstLine]
    · intro i
      rw [finrank_inf_exchangedFlag U hline hhyper]
      exact Nat.add_le_add_right (hI i) 1
  · rintro ⟨hU, hfirst, hI⟩
    have hline : firstLine m ≤ U := by
      apply inf_eq_right.mp
      apply Submodule.eq_of_le_of_finrank_le inf_le_right
      rwa [finrank_firstLine]
    have hhyper : U ≤ lastHyperplane m := by
      cases t with
      | zero =>
        have heq : firstLine m = U :=
          Submodule.eq_of_le_of_finrank_le hline (by rw [hU, finrank_firstLine])
        rw [← heq]
        exact firstLine_le_lastHyperplane m
      | succ t =>
        have hfull : U ≤ exchangedFlag m ((I (Fin.last t)).val + 1) := by
          apply inf_eq_left.mp
          apply Submodule.eq_of_le_of_finrank_le inf_le_left
          rw [hU]
          exact hI (Fin.last t)
        exact hfull.trans (exchangedFlag_le_lastHyperplane m _)
    refine ⟨hU, hline, hhyper, fun i => ?_⟩
    have hi := hI i
    rw [finrank_inf_exchangedFlag U hline hhyper] at hi
    exact Nat.le_of_add_le_add_right (b := 1) hi
