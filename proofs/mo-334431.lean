import OMAStatements.S_mo_334431

open OMA.S_mo_334431 Polynomial

/-- The binomial coefficient formula generalizes the Hasse derivative argument for
`affine_shift_next_coeff` in Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H2.lean. -/
private lemma coeff_translate {R : Type} [CommRing R] (p : Polynomial R) (c : R)
    {n : ℕ} (hp : p.natDegree ≤ n) (k : ℕ) :
    (p.comp (X + C c)).coeff k =
      ∑ l ∈ Finset.range (n - k + 1), ((l + k).choose k : R) * p.coeff (l + k) * c ^ l := by
  have hd : (hasseDeriv k p).natDegree < n - k + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le p k).trans (Nat.sub_le_sub_right hp k))
  rw [← taylor_apply, taylor_coeff, eval_eq_sum_range' hd]
  simp only [hasseDeriv_coeff]

theorem OMA.solution : type_of% @OMA.S_mo_334431.main := by
  constructor
  · intro R _ a d n
    unfold consecutive
    rw [two_mul, Finset.prod_range_add, prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sub_comp, X_comp, C_comp]
    simp only [Nat.cast_add, add_mul, map_add]
    abel
  · intro R _ p c n hp hf k hk
    rw [coeff_translate p c hp k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hfact : ((l + k).choose k : R) * (l.factorial : R) * (k.factorial : R) =
        ((l + k).factorial : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (fun m : ℕ => (m : R)) (Nat.add_choose_mul_factorial_mul_factorial l k)
    rw [Nat.add_comm k l, ← hfact]
    have hl' := Finset.mem_range.mp hl
    apply (eq_div_iff (hf l (by omega))).2
    ring
