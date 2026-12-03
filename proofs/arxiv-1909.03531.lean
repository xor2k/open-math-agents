import OMAStatements.S_arxiv_1909_03531
import Mathlib

open OMA.S_arxiv_1909_03531

private lemma det_derivative_eval_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) :
    (Polynomial.derivative M.det).eval 0 =
      ∑ j : Fin n, (Matrix.of (fun i k =>
        if k = j then (Polynomial.derivative (M i j)).eval 0 else (M i k).eval 0)).det := by
  rw [Matrix.det_apply, Polynomial.derivative_sum]
  simp_rw [Polynomial.derivative_smul]
  rw [Polynomial.eval_finsetSum]
  have hprod : ∀ (σ : Equiv.Perm (Fin n)),
      (Polynomial.derivative (∏ i : Fin n, M (σ i) i)).eval 0 =
        ∑ j : Fin n, ∏ i : Fin n,
          if i = j then (Polynomial.derivative (M (σ i) i)).eval 0 else (M (σ i) i).eval 0 := by
    intro σ
    have hd : Polynomial.derivative (∏ i : Fin n, M (σ i) i) =
        ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, M (σ i) i) * Polynomial.derivative (M (σ j) j) := by
      change Polynomial.derivative (Multiset.map (fun i => M (σ i) i) Finset.univ.val).prod =
        (Multiset.map (fun j => (Multiset.map (fun i => M (σ i) i) (Finset.univ.val.erase j)).prod *
          Polynomial.derivative (M (σ j) j)) Finset.univ.val).sum
      exact Polynomial.derivative_prod
    rw [hd, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hmem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
    rw [← Finset.mul_prod_erase Finset.univ _ hmem, mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hij]
  simp_rw [Polynomial.eval_smul, hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma det_mul_col {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (c : R) :
    (Matrix.of (fun i k => if k = j then c * M i j else M i k)).det = c * M.det := by
  rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm]
  congr 1
  have hmem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
  rw [← Finset.mul_prod_erase Finset.univ _ hmem, ← Finset.mul_prod_erase Finset.univ _ hmem]
  simp only [Matrix.of_apply, ↓reduceIte]
  rw [mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  simp [hij]

private lemma det_col_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (hj : ∀ i, M i j = 0) :
    M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hprod : (∏ i : Fin n, M (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hj (σ j))
  simp [hprod]

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main := by
  intro n a x θ
  dsimp only
  rw [det_derivative_eval_zero]
  set M := hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X)
    (fun i => Polynomial.C (θ i)) a.val
  have heval : ∀ i (k : Fin n), (M i k).eval 0 = hookMatrix x θ a.val i k := by
    intro i k
    simp only [M, hookMatrix]
    split_ifs <;> simp
  have hderiv : ∀ i (j : Fin n),
      (Polynomial.derivative (M i j)).eval 0 =
        if j.val = 0 then 0
        else ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
          x i ^ (exponent a.val j.val - 1) := by
    intro i j
    simp only [M, hookMatrix]
    split_ifs with hj
    · simp
    · rw [Polynomial.derivative_pow]
      simp [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X]
  have hterm : ∀ j : Fin n,
      (Matrix.of (fun i k =>
        if k = j then (Polynomial.derivative (M i j)).eval 0 else (M i k).eval 0)).det =
        if j.val = a.val + 1 then
          ((a.val + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
            (hookMatrix x θ (a.val + 1)).det
        else 0 := by
    intro j
    have hmat : (fun i k =>
        if k = j then (Polynomial.derivative (M i j)).eval 0 else (M i k).eval 0) =
        fun i k =>
          if k = j then
            if j.val = 0 then 0
            else ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
              x i ^ (exponent a.val j.val - 1)
          else hookMatrix x θ a.val i k := by
      funext i k
      by_cases h : k = j
      · simp [h, hderiv]
      · simp [h, heval]
    rw [show Matrix.of (fun i k =>
        if k = j then (Polynomial.derivative (M i j)).eval 0 else (M i k).eval 0) =
        Matrix.of (fun i k =>
          if k = j then
            if j.val = 0 then 0
            else ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
              x i ^ (exponent a.val j.val - 1)
          else hookMatrix x θ a.val i k) from congrArg Matrix.of hmat]
    by_cases hj0 : j.val = 0
    · have hne : j.val ≠ a.val + 1 := by omega
      simp only [hj0, ↓reduceIte]
      exact det_col_zero _ j (fun i => by simp)
    · simp only [hj0, ↓reduceIte]
      by_cases hja : j.val = a.val + 1
      · simp only [hja, ↓reduceIte]
        have hexp : exponent a.val (a.val + 1) = a.val + 1 := by
          simp [exponent]
        rw [hexp]
        have hcol : (fun i k =>
            if k = j then ((a.val + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
              x i ^ (a.val + 1 - 1)
            else hookMatrix x θ a.val i k) =
            (fun i k =>
              if k = j then ((a.val + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
                hookMatrix x θ (a.val + 1) i j
              else hookMatrix x θ (a.val + 1) i k) := by
          funext i k
          split_ifs with hkj
          · simp [hookMatrix, exponent, hja]
          · simp only [hookMatrix, exponent]
            split_ifs with hk0 hka hka1 <;> first | rfl | omega
        rw [show Matrix.of (fun i k =>
            if k = j then ((a.val + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
              x i ^ (a.val + 1 - 1)
            else hookMatrix x θ a.val i k) =
            Matrix.of (fun i k =>
              if k = j then ((a.val + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
                hookMatrix x θ (a.val + 1) i j
              else hookMatrix x θ (a.val + 1) i k) from congrArg Matrix.of hcol]
        exact det_mul_col (hookMatrix x θ (a.val + 1)) j _
      · simp only [hja, ↓reduceIte]
        by_cases hj1 : j.val = 1 ∧ 1 ≤ a.val
        · have hexp0 : exponent a.val j.val = 0 := by
            simp [exponent, hj1.1, hj1.2]
          rw [hexp0]
          exact det_col_zero _ j (fun i => by simp)
        · let M' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
            Matrix.of (fun i k =>
              if k = j then x i ^ (exponent a.val j.val - 1)
              else hookMatrix x θ a.val i k)
          have hmul : (Matrix.of (fun i k =>
              if k = j then ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
                x i ^ (exponent a.val j.val - 1)
              else hookMatrix x θ a.val i k)).det =
              ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) * M'.det := by
            have hcol' : (fun i k =>
                if k = j then ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
                  x i ^ (exponent a.val j.val - 1)
                else hookMatrix x θ a.val i k) =
                (fun i k =>
                  if k = j then ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
                    M' i j
                  else M' i k) := by
              funext i k
              split_ifs with hkj <;> simp [M', hkj]
            rw [show Matrix.of (fun i k =>
                if k = j then ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
                  x i ^ (exponent a.val j.val - 1)
                else hookMatrix x θ a.val i k) =
                Matrix.of (fun i k =>
                  if k = j then ((exponent a.val j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
                    M' i j
                  else M' i k) from congrArg Matrix.of hcol']
            exact det_mul_col M' j _
          rw [hmul]
          have hM' : M'.det = 0 := by
            let j' : Fin n := ⟨j.val - 1, by omega⟩
            have hj'ne : j' ≠ j := by
              intro h
              have := congrArg Fin.val h
              dsimp [j'] at this
              omega
            refine Matrix.det_zero_of_column_eq hj'ne (fun i => ?_)
            have hj'0 : j'.val ≠ 0 := by
              dsimp [j']
              omega
            have hexp_eq : exponent a.val j'.val = exponent a.val j.val - 1 := by
              dsimp [j', exponent]
              split_ifs <;> omega
            simp [M', hj'ne, hookMatrix, hj'0, hexp_eq]
          simp [hM']
  simp_rw [hterm]
  split_ifs with hlt
  · let j₀ : Fin n := ⟨a.val + 1, hlt⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hjne
      have : j.val ≠ a.val + 1 := fun h => hjne (Fin.ext h)
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : j.val ≠ a.val + 1 := fun h => hlt (h ▸ j.isLt)
    simp [this]
