import OMAStatements.S_mo_115457

open scoped BigOperators
open Finset

namespace OMA.CutDiscrepancy

open OMA.S_mo_115457 (cutEdges cutDisc)

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def signedSum {ι : Type*} [Fintype ι] (a : ι → ℝ) (σ : ι → Bool) : ℝ :=
  ∑ i, sign (σ i) * a i

/-- adapted from `finConsBoolEquiv` in proofs/mo-28942.lean. -/
private def signCons (m : ℕ) : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.cons (α := fun _ => Bool) p.1 p.2
  invFun σ := (σ 0, fun i => σ i.succ)
  left_inv p := by ext <;> simp
  right_inv σ := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma expect_signCons {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    (𝔼 σ, f σ) = 𝔼 σ : Fin m → Bool,
      (f (signCons m (true, σ)) + f (signCons m (false, σ))) / 2 := by
  calc
    (𝔼 σ, f σ) = 𝔼 p : (Fin m → Bool) × Bool, f (signCons m (p.2, p.1)) :=
      (Fintype.expect_equiv ((Equiv.prodComm _ _).trans (signCons m)) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      refine Finset.expect_congr rfl (fun σ _ => ?_)
      simp [Finset.expect, div_eq_mul_inv, add_comm, mul_comm, NNRat.smul_def, mul_add]

/-- adapted from `khintchine_sq_and_fourth` in proofs/mo-28942.lean. -/
private lemma signMoments (m : ℕ) (a : Fin m → ℝ) (ha : ∀ i, a i ^ 2 = 1) :
    (𝔼 σ, signedSum a σ ^ 2) = m ∧ (𝔼 σ, signedSum a σ ^ 4) ≤ 3 * (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp [signedSum]
  | succ m ih =>
    let a' : Fin m → ℝ := fun i => a i.succ
    obtain ⟨h2, h4⟩ := ih a' (fun i => ha i.succ)
    have hsplit (b : Bool) (σ : Fin m → Bool) :
        signedSum a (signCons m (b, σ)) = sign b * a 0 + signedSum a' σ := by
      simp [signedSum, Fin.sum_univ_succ, a', signCons]
    have hsq (σ : Fin m → Bool) :
        (signedSum a (signCons m (true, σ)) ^ 2 +
          signedSum a (signCons m (false, σ)) ^ 2) / 2 = signedSum a' σ ^ 2 + 1 := by
      rw [hsplit, hsplit]
      simp only [sign, if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul]
      linear_combination ha 0
    have hfour (σ : Fin m → Bool) :
        (signedSum a (signCons m (true, σ)) ^ 4 +
          signedSum a (signCons m (false, σ)) ^ 4) / 2 =
            signedSum a' σ ^ 4 + 6 * signedSum a' σ ^ 2 + 1 := by
      rw [hsplit, hsplit]
      simp only [sign, if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul]
      linear_combination (a 0 ^ 2 + 1 + 6 * signedSum a' σ ^ 2) * ha 0
    constructor
    · rw [expect_signCons]
      simp_rw [hsq, Finset.expect_add_distrib]
      rw [Fintype.expect_const, h2, Nat.cast_succ]
    · rw [expect_signCons]
      simp_rw [hfour, Finset.expect_add_distrib]
      rw [← Finset.mul_expect, Fintype.expect_const, h2, Nat.cast_succ]
      nlinarith

private lemma signMeanAbsFin {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, a i ^ 2 = 1) :
    Real.sqrt (m : ℝ) / 8 ≤ 𝔼 σ, |signedSum a σ| := by
  by_cases hm : m = 0
  · subst m
    simp [signedSum]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  let r := Real.sqrt (m : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 hm'
  have hrsq : r ^ 2 = m := Real.sq_sqrt hm'.le
  obtain ⟨h2, h4⟩ := signMoments m a ha
  have hpoint (x : ℝ) : 4 * (m : ℝ) * x ^ 2 ≤ (8 * (m : ℝ) * r) * |x| + x ^ 4 := by
    by_cases hx : |x| ≤ 2 * r
    · have h := mul_le_mul_of_nonneg_right hx (mul_nonneg (by positivity : 0 ≤ 4 * (m : ℝ)) (abs_nonneg x))
      rw [← sq_abs x]
      nlinarith [show 0 ≤ x ^ 4 by positivity]
    · have h := mul_self_le_mul_self (show 0 ≤ 2 * r by positivity) (le_of_not_ge hx)
      have h' : 4 * (m : ℝ) ≤ x ^ 2 := by nlinarith [sq_abs x]
      nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg x),
        mul_nonneg (show 0 ≤ 8 * (m : ℝ) * r by positivity) (abs_nonneg x)]
  have h := Finset.expect_le_expect (s := (univ : Finset (Fin m → Bool)))
    (fun σ _ => hpoint (signedSum a σ))
  rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect, h2] at h
  change r / 8 ≤ _
  by_contra! hlt
  have hcoef : 0 < 8 * (m : ℝ) * r := by positivity
  have hlt' := mul_lt_mul_of_pos_left hlt hcoef
  have heq : (8 * (m : ℝ) * r) * (r / 8) = (m : ℝ) ^ 2 := by
    calc
      _ = (m : ℝ) * r ^ 2 := by ring
      _ = _ := by rw [hrsq, pow_two]
  rw [heq] at hlt'
  linarith

private lemma signMeanAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : ∀ i, a i ^ 2 = 1) :
    Real.sqrt (Fintype.card ι : ℝ) / 8 ≤ 𝔼 σ, |signedSum a σ| := by
  let e := Fintype.equivFin ι
  let b := a ∘ e.symm
  have h := signMeanAbsFin b (fun i => ha (e.symm i))
  convert h using 1
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun σ => ?_)
  congr 1
  unfold signedSum
  exact Fintype.sum_equiv e _ _ (fun i => by simp [b])

private noncomputable def weight {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ := by
  classical
  exact if G.Adj i j then 1 else -1

private lemma weight_sq {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    weight G i j ^ 2 = 1 := by
  classical
  by_cases h : G.Adj i j <;> norm_num [weight, h]

private noncomputable def rect {n : ℕ} (G : SimpleGraph (Fin n))
    (S T : Finset (Fin n)) : ℝ :=
  ∑ j ∈ T, ∑ i ∈ S, weight G i j

private lemma rect_comm {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    rect G S T = rect G T S := by
  classical
  unfold rect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [weight, G.adj_comm i j]

private lemma rect_union_right {n : ℕ} (G : SimpleGraph (Fin n)) (S T U : Finset (Fin n))
    (h : Disjoint T U) : rect G S (T ∪ U) = rect G S T + rect G S U := by
  exact Finset.sum_union h

private lemma rect_cut_bound {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    |rect G S Sᶜ| ≤ 2 * cutDisc G := by
  classical
  have hcut : rect G S Sᶜ = 2 * ((cutEdges G S : ℝ) -
      (S.card : ℝ) * (Sᶜ.card : ℝ) / 2) := by
    unfold rect
    rw [← Finset.sum_product_right']
    have hw (p : Fin n × Fin n) : weight G p.1 p.2 =
        2 * (if G.Adj p.1 p.2 then (1 : ℝ) else 0) - 1 := by
      by_cases h : G.Adj p.1 p.2 <;> norm_num [weight, h]
    simp_rw [hw]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    simp [cutEdges, Finset.card_product]
    ring
  rw [hcut, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold cutDisc
  exact Finset.le_sup' (s := Finset.univ)
    (fun T : Finset (Fin n) => |(cutEdges G T : ℝ) - (T.card : ℝ) * (Tᶜ.card : ℝ) / 2|)
    (Finset.mem_univ S)

/-- Twice the sum between disjoint sets is the sum of their cut weights minus the cut weight of their union. -/
private lemma rect_bound {n : ℕ} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (hST : Disjoint S T) : |rect G S T| ≤ 3 * cutDisc G := by
  let U := (S ∪ T)ᶜ
  have hdis (i : Fin n) : i ∈ S → i ∈ T → False := fun hi hj => Finset.disjoint_left.mp hST hi hj
  have hs : Sᶜ = T ∪ U := by
    ext i
    simp only [U, Finset.mem_compl, Finset.mem_union]
    tauto
  have ht : Tᶜ = S ∪ U := by
    ext i
    simp only [U, Finset.mem_compl, Finset.mem_union]
    tauto
  have hSU : Disjoint S U := Finset.disjoint_left.mpr fun i hi hu =>
    Finset.mem_compl.mp hu (Finset.mem_union_left _ hi)
  have hTU : Disjoint T U := Finset.disjoint_left.mpr fun i hi hu =>
    Finset.mem_compl.mp hu (Finset.mem_union_right _ hi)
  have h₁ : rect G S Sᶜ = rect G S T + rect G S U := by
    rw [hs, rect_union_right _ _ _ _ hTU]
  have h₂ : rect G T Tᶜ = rect G S T + rect G T U := by
    rw [ht, rect_union_right _ _ _ _ hSU, rect_comm G T S]
  have h₃ : rect G (S ∪ T) U = rect G S U + rect G T U := by
    rw [rect_comm G (S ∪ T) U, rect_union_right _ _ _ _ hST, rect_comm G U S,
      rect_comm G U T]
  have heq : 2 * rect G S T = rect G S Sᶜ + rect G T Tᶜ - rect G (S ∪ T) U := by
    rw [h₁, h₂, h₃]
    ring
  have hb := calc
    |2 * rect G S T| = |(rect G S Sᶜ + rect G T Tᶜ) + -rect G (S ∪ T) U| := by
      rw [heq, sub_eq_add_neg]
    _ ≤ |rect G S Sᶜ + rect G T Tᶜ| + |rect G (S ∪ T) U| := by
      simpa only [abs_neg] using abs_add_le (rect G S Sᶜ + rect G T Tᶜ) (-rect G (S ∪ T) U)
    _ ≤ |rect G S Sᶜ| + |rect G T Tᶜ| + |rect G (S ∪ T) U| :=
      add_le_add (abs_add_le _ _) le_rfl
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  linarith [rect_cut_bound G S, rect_cut_bound G T, rect_cut_bound G (S ∪ T)]

private lemma sum_sign_eq {ι : Type*} (A : Finset ι) (σ : ι → Bool) (f : ι → ℝ) :
    (∑ i ∈ A, sign (σ i) * f i) = (∑ i ∈ A.filter (fun i => σ i), f i) -
      ∑ i ∈ A.filter (fun i => ¬σ i), f i := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases σ i <;> simp [sign]

private lemma signed_rows_bound {n : ℕ} (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (σ : Fin n → Bool) :
    (∑ j ∈ B, |∑ i ∈ A, sign (σ i) * weight G i j|) ≤ 12 * cutDisc G := by
  classical
  let row (j : Fin n) := ∑ i ∈ A, sign (σ i) * weight G i j
  let τ (j : Fin n) := decide (0 ≤ row j)
  let Ap := A.filter (fun i => σ i)
  let Am := A.filter (fun i => ¬σ i)
  let Bp := B.filter (fun j => τ j)
  let Bm := B.filter (fun j => ¬τ j)
  have hs (j : Fin n) : |row j| = sign (τ j) * row j := by
    by_cases hj : 0 ≤ row j
    · simp [τ, hj, sign, abs_of_nonneg hj]
    · simp [τ, hj, sign, abs_of_neg (lt_of_not_ge hj)]
  have hrow (T : Finset (Fin n)) :
      (∑ j ∈ T, row j) = rect G Ap T - rect G Am T := by
    simp only [row, sum_sign_eq, Ap, Am, rect, Finset.sum_sub_distrib]
  have hid : (∑ j ∈ B, |row j|) =
      (rect G Ap Bp - rect G Am Bp) - (rect G Ap Bm - rect G Am Bm) := by
    simp_rw [hs]
    rw [sum_sign_eq]
    exact congrArg₂ (· - ·) (hrow Bp) (hrow Bm)
  have hb (S T : Finset (Fin n)) (hS : S ⊆ A) (hT : T ⊆ B) :
      |rect G S T| ≤ 3 * cutDisc G :=
    rect_bound G (hAB.mono hS hT)
  have hpp := abs_le.mp (hb Ap Bp (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hmp := abs_le.mp (hb Am Bp (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hpm := abs_le.mp (hb Ap Bm (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hmm := abs_le.mp (hb Am Bm (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  change (∑ j ∈ B, |row j|) ≤ _
  rw [hid]
  linarith [hpp.2, hmp.1, hpm.1, hmm.2]

private lemma cutDisc_bound_of_disjoint {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (B.card : ℝ) * Real.sqrt (A.card : ℝ) ≤ 96 * cutDisc G := by
  classical
  let row (σ : A → Bool) (j : Fin n) :=
    signedSum (fun i : A => weight G i j) σ
  have hrow (σ : A → Bool) :
      (∑ j ∈ B, |row σ j|) ≤ 12 * cutDisc G := by
    let σ' (i : Fin n) : Bool := if hi : i ∈ A then σ ⟨i, hi⟩ else false
    have heq (j : Fin n) : row σ j = ∑ i ∈ A, sign (σ' i) * weight G i j := by
      rw [← Finset.sum_attach A (fun i => sign (σ' i) * weight G i j)]
      unfold row signedSum
      rw [Finset.attach_eq_univ]
      exact Finset.sum_congr rfl (fun i _ => by simp [σ', i.property])
    simp_rw [heq]
    exact signed_rows_bound G hAB σ'
  have hupper : (𝔼 σ : A → Bool, ∑ j ∈ B, |row σ j|) ≤ 12 * cutDisc G := by
    rw [← Fintype.expect_const (ι := A → Bool) (12 * cutDisc G)]
    exact Finset.expect_le_expect (fun σ _ => hrow σ)
  have hlower (j : Fin n) :
      Real.sqrt (A.card : ℝ) / 8 ≤ 𝔼 σ : A → Bool, |row σ j| := by
    simpa [row] using signMeanAbs (fun i : A => weight G i j) (fun i => weight_sq G i j)
  rw [Finset.expect_sum_comm] at hupper
  have hsum := (Finset.sum_le_sum fun j (_ : j ∈ B) => hlower j).trans hupper
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- Every graph on at least two vertices has cut discrepancy of order at least (n^{3/2}). -/
private lemma cutDisc_lower {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 384 * cutDisc G := by
  classical
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n / 2) (by simp; omega)
  have hB := Finset.card_compl A
  simp only [Fintype.card_fin, hA] at hB
  have hA' : (n : ℝ) ≤ 4 * (A.card : ℝ) := by
    exact_mod_cast (show n ≤ 4 * A.card by omega)
  have hB' : (n : ℝ) ≤ 2 * (Aᶜ.card : ℝ) := by
    exact_mod_cast (show n ≤ 2 * Aᶜ.card by omega)
  have hroot : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (A.card : ℝ) := by
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (4 * (A.card : ℝ)) := Real.sqrt_le_sqrt hA'
      _ = 2 * Real.sqrt (A.card : ℝ) := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hmul := mul_le_mul hB' hroot (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2 * (Aᶜ.card : ℝ))
  have hbound := cutDisc_bound_of_disjoint G (disjoint_compl_right : Disjoint A Aᶜ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  linarith

end OMA.CutDiscrepancy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115457.main) := by
  rintro ⟨n, hn, G, hG⟩
  obtain ⟨K, hK⟩ := hG (1 / 768) (by norm_num)
  let k := max K 2
  have hkn : 2 ≤ n k := (le_max_right K 2).trans (hn.le_apply)
  have hupper := hK k (le_max_left K 2)
  have hlower := OMA.CutDiscrepancy.cutDisc_lower hkn (G k)
  have hpos : 0 < (n k : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n k by omega)) _
  linarith
