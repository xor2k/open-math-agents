import OMAStatements.S_arxiv_1808_00582

open MvPolynomial OMA.S_arxiv_1808_00582

private theorem sum_esymm_eq_prod {R : Type*} [CommRing R] (w : Multiset R) (t : R) :
    (∑ s ∈ Finset.range (w.card + 1), (-t) ^ s * w.esymm (w.card - s)) =
      (w.map fun x => x - t).prod := by
  have h := congrArg (Polynomial.evalRingHom (-t)) w.prod_X_add_C_eq_sum_esymm
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_multiset_prod, Multiset.map_map,
    Function.comp_apply, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    map_sum, map_mul, map_pow] at h
  calc
    _ = ∑ j ∈ Finset.range (w.card + 1), w.esymm j * (-t) ^ (w.card - j) := by
      rw [← Finset.sum_range_reflect
        (fun j => w.esymm j * (-t) ^ (w.card - j)) (w.card + 1)]
      apply Finset.sum_congr rfl
      intro s hs
      have hle : s ≤ w.card := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      simp [Nat.sub_sub_self hle, mul_comm]
    _ = _ := by simpa only [sub_eq_add_neg, add_comm] using h.symm

private theorem rows_sum {n : ℕ} (μ : Nat.Partition n) : (rows μ).sum = n := by
  rw [← Multiset.sum_coe, rows, Multiset.sort_eq, μ.parts_sum]

private theorem cellWeights_card {n : ℕ} (μ : Nat.Partition n) :
    (cellWeights μ).card = n := by
  simpa only [cellWeights, Multiset.coe_card, List.length_flatMap, List.length_map,
    List.length_range, List.zipIdx_map_fst] using rows_sum μ

private theorem second_row_weight {n : ℕ} (hn : n ≠ 0) {μ : Nat.Partition n}
    (hμ : μ ≠ Nat.Partition.indiscrete n) :
    (X 1 : MvPolynomial (Fin 2) ℚ) ∈ cellWeights μ := by
  have hsum := rows_sum μ
  match hr : rows μ with
  | [] => exact (hn (by simpa [hr] using hsum.symm)).elim
  | [a] =>
    have ha : a = n := by simpa [hr] using hsum
    exfalso
    apply hμ
    apply Nat.Partition.ext
    rw [Nat.Partition.indiscrete_parts hn, ← Multiset.sort_eq μ.parts (· ≥ ·)]
    change (↑(rows μ) : Multiset ℕ) = {n}
    simp [hr, ha]
  | a :: b :: rest =>
    have hb : 0 < b := μ.parts_pos (by
      simpa only [rows, Multiset.mem_sort] using (show b ∈ rows μ by simp [hr]))
    rw [cellWeights, Multiset.mem_coe, List.mem_flatMap]
    refine ⟨(b, 1), by simp [hr], ?_⟩
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hb, by simp⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00582.main := by
  intro n hn μ
  have hn' : n ≠ 0 := Nat.ne_of_gt hn
  have hprod := sum_esymm_eq_prod (cellWeights μ) (X 1)
  rw [cellWeights_card μ] at hprod
  rw [hprod]
  split_ifs with hμ
  · subst μ
    have hr : rows (Nat.Partition.indiscrete n) = [n] := by
      simp [rows, hn']
    simp [cellWeights, hr, Finset.prod, Finset.range_val,
      ← Multiset.coe_range, List.map_map, Function.comp_def]
  · exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
      ⟨X 1, second_row_weight hn' hμ, sub_self _⟩)
