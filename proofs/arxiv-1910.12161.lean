import OMAStatements.S_arxiv_1910_12161

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12161.main := by
  intro p z hz
  have ratio_mul (f g : Polynomial ℂ) (hf : f.eval z ≠ 0) (hg : g.eval z ≠ 0) :
      (f * g).derivative.eval z / (f * g).eval z =
        f.derivative.eval z / f.eval z + g.derivative.eval z / g.eval z := by
    rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_mul]
    field_simp [hf, hg]
  let factors (s : Multiset ℂ) : Polynomial ℂ :=
    (s.map fun w ↦ X - C w).prod
  have ratio_factors (s : Multiset ℂ) (hs : (factors s).eval z ≠ 0) :
      (factors s).derivative.eval z / (factors s).eval z =
        (s.map fun w ↦ 1 / (z - w)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp [factors]
    | cons w s ih =>
      have hcons : factors (w ::ₘ s) = (X - C w) * factors s := by
        simp [factors]
      rw [hcons, eval_mul] at hs
      have hw := left_ne_zero_of_mul hs
      have htail := right_ne_zero_of_mul hs
      rw [hcons, ratio_mul _ _ hw htail, ih htail]
      simp
  have hfactor : p = C p.leadingCoeff * factors p.roots :=
    (IsAlgClosed.splits p).eq_prod_roots
  have hprod : (C p.leadingCoeff * factors p.roots).eval z ≠ 0 := by
    rwa [← hfactor]
  rw [eval_mul] at hprod
  have hlead := left_ne_zero_of_mul hprod
  have hroots := right_ne_zero_of_mul hprod
  calc
    p.derivative.eval z / p.eval z =
        (C p.leadingCoeff * factors p.roots).derivative.eval z /
          (C p.leadingCoeff * factors p.roots).eval z := by rw [← hfactor]
    _ = _ := by
      rw [ratio_mul _ _ hlead hroots, ratio_factors _ hroots]
      simp
