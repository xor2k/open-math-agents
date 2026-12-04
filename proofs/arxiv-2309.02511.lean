import OMAStatements.S_arxiv_2309_02511

open OMA.S_arxiv_2309_02511
open MvPolynomial

lemma conic_pow_coefficient {k : Type*} [CommRing k] (c : k) (n : ℕ) :
    coeff (xyDegree n) (conic c ^ n) = 1 := by
  induction n with
  | zero =>
      simp [xyDegree]
  | succ n ih =>
      have hadd : xyDegree (n + 1) = xyDegree 1 + xyDegree n := by
        simp only [xyDegree, Finsupp.single_add]
        ac_rfl
      have hnot : ¬ Finsupp.single (2 : Fin 3) 2 ≤ xyDegree (n + 1) := by
        intro hle
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        simpa [xyDegree, Finsupp.single_apply, h02, h12] using hle (2 : Fin 3)
      have hzero :
          coeff (xyDegree (n + 1))
            (monomial (Finsupp.single (2 : Fin 3) 2) c * conic c ^ n) = 0 := by
        rw [coeff_monomial_mul', if_neg hnot]
      rw [pow_succ']
      nth_rewrite 1 [conic]
      rw [sub_mul, coeff_sub, hzero, sub_zero, hadd, coeff_monomial_mul, one_mul, ih]

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_02511.main := by
  intro k _ p e d _ _ ha _ hd smoothConic
  let c : k := if smoothConic then 1 else 0
  let n := p ^ e - 1
  change coeff (xyDegree n + Finsupp.single 2 n)
    ((X 2 ^ (d - 2) * conic c) * (X 2 ^ (n - (d - 2)) * conic c ^ (p ^ e - 2))) = 1
  have hz : d - 2 + (n - (d - 2)) = n := by
    dsimp [n] at *
    omega
  have hc : 1 + (p ^ e - 2) = n := by
    dsimp [n]
    omega
  have hprod :
      (X 2 ^ (d - 2) * conic c) * (X 2 ^ (n - (d - 2)) * conic c ^ (p ^ e - 2)) =
        X 2 ^ n * conic c ^ n := by
    calc
      _ = (X 2 ^ (d - 2) * X 2 ^ (n - (d - 2))) *
          (conic c ^ 1 * conic c ^ (p ^ e - 2)) := by
            rw [pow_one]
            ac_rfl
      _ = _ := by rw [← pow_add, ← pow_add, hz, hc]
  rw [hprod, X_pow_eq_monomial, add_comm (xyDegree n), coeff_monomial_mul, one_mul]
  exact conic_pow_coefficient c n
