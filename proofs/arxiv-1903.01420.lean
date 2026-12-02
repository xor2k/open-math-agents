import OMAStatements.S_arxiv_1903_01420

open OMA.S_arxiv_1903_01420

private theorem f_succ {n d : ℕ} (Q : Fin (d + 1) → Fin n) (t : Fin (d + 1) → ℝ) :
    f n (d + 1) Q t = x n (Q 0) (t 0) * f n d (fun k => Q k.succ) (fun k => t k.succ) := by
  simp only [f, List.ofFn_succ, List.prod_cons]

private theorem x_mul_entry {n : ℕ} (j : Fin n) (a : ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i k : Fin (n + 1)) :
    (x n j a * A) i k = A i k + if i = j.castSucc then a * A j.succ k else 0 := by
  by_cases h : i = j.castSucc
  · subst i
    simp [x, add_mul, Matrix.add_apply]
  · simp [x, add_mul, Matrix.add_apply, h]

private theorem f_on_or_below_diagonal {n d : ℕ} (Q : Fin d → Fin n) (t : Fin d → ℝ)
    (i k : Fin (n + 1)) (hk : k.val ≤ i.val) :
    f n d Q t i k = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i k := by
  induction d generalizing i k with
  | zero => simp [f]
  | succ d ih =>
    rw [f_succ, x_mul_entry, ih _ _ i k hk]
    by_cases h : i = (Q 0).castSucc
    · have hlt : k.val < (Q 0).succ.val := by
        rw [h] at hk
        exact Nat.lt_succ_of_le hk
      have hne : (Q 0).succ ≠ k := fun e => hlt.ne (congrArg Fin.val e).symm
      rw [if_pos h, ih _ _ _ _ hlt.le, Matrix.one_apply_ne hne, mul_zero, add_zero]
    · rw [if_neg h, add_zero]

private theorem sum_superdiagonal {n d : ℕ} (Q : Fin d → Fin n) (t : Fin d → ℝ) :
    (∑ j : Fin n, f n d Q t j.castSucc j.succ) = ∑ k, t k := by
  induction d with
  | zero =>
    simp [f, Matrix.one_apply_ne (Fin.ne_of_lt Fin.castSucc_lt_succ)]
  | succ d ih =>
    rw [Fin.sum_univ_succ, ← ih (fun k => Q k.succ) (fun k => t k.succ)]
    calc
      _ = ∑ j : Fin n,
          (f n d (fun k => Q k.succ) (fun k => t k.succ) j.castSucc j.succ +
            if j = Q 0 then t 0 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [f_succ, x_mul_entry]
        by_cases h : j = Q 0
        · subst j
          rw [f_on_or_below_diagonal _ _ _ _ le_rfl]
          simp
        · have hcast : j.castSucc ≠ (Q 0).castSucc :=
            fun e => h (Fin.castSucc_injective n e)
          simp [h, hcast]
      _ = _ := by rw [Finset.sum_add_distrib, add_comm]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_01420.main := by
  intro n d Q p hp
  let K : ℝ := ∑ j : Fin n, p j.castSucc j.succ
  have sum_eq (t : Fin d → ℝ) (ht : f n d Q t = p) : (∑ k, t k) = K := by
    simpa only [ht, K] using (sum_superdiagonal Q t).symm
  by_cases hfiber : ∃ t : Fin d → ℝ, (∀ k, 0 ≤ t k) ∧ f n d Q t = p
  · obtain ⟨u, hu, hup⟩ := hfiber
    refine ⟨K, ?_, ?_⟩
    · rw [← sum_eq u hup]
      apply lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hu k)
      intro hzero
      have hcoords := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hu k).mp hzero.symm
      have hfactors : (fun k => x n (Q k) (u k)) = fun _ => 1 := by
        funext k
        simp [x, hcoords k (Finset.mem_univ k)]
      apply hp
      rw [← hup, f, hfactors]
      simp
    · ext t
      exact ⟨fun ⟨ht, htp⟩ => ⟨⟨ht, sum_eq t htp⟩, htp⟩,
        fun ⟨⟨ht, _⟩, htp⟩ => ⟨ht, htp⟩⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    ext t
    exact ⟨fun ht => (hfiber ⟨t, ht⟩).elim, fun ⟨⟨ht, _⟩, htp⟩ => ⟨ht, htp⟩⟩
