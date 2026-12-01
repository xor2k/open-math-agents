import OMAStatements.S_mo_278622
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum

namespace OMA_mo_278622

open OMA.S_mo_278622 Polynomial
open scoped BigOperators

private theorem transition_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) :
    0 ≤ transition M b₀ b₁ u v := by
  have he := Real.exp_pos (-(b₀ + b₁ * (u : ℝ)))
  have hp : 0 ≤ success b₀ b₁ u := by
    unfold success
    positivity
  have hq : 0 ≤ 1 - success b₀ b₁ u := by
    apply sub_nonneg.mpr
    unfold success
    exact (div_le_one (by positivity)).mpr (by linarith)
  unfold transition
  split
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg hq _)
  · exact le_rfl

private theorem mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) (t : ℕ) :
    ∀ v, 0 ≤ mass M b₀ b₁ t v := by
  induction t with
  | zero =>
    intro v
    rw [mass]
    split <;> norm_num
  | succ t ih =>
    intro v
    rw [mass]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih u) (transition_nonneg M b₀ b₁ u v)

private theorem transition_eq_zero_of_lt (M : ℕ) (b₀ b₁ : ℝ) {u v : ℕ} (h : v < u) :
    transition M b₀ b₁ u v = 0 := by
  simp [transition, not_le_of_gt h]

-- The transition row is the binomial expansion of (p + (1 - p))^(M-u).
private theorem transition_sum (M : ℕ) (b₀ b₁ : ℝ) {u : ℕ} (hu : u ≤ M) :
    ∑ v ∈ Finset.range (M + 1), transition M b₀ b₁ u v = 1 := by
  rw [← Finset.sum_range_add_sum_Ico _ (show u ≤ M + 1 by omega)]
  have hz : ∑ v ∈ Finset.range u, transition M b₀ b₁ u v = 0 :=
    Finset.sum_eq_zero fun _ hv => transition_eq_zero_of_lt M b₀ b₁ (Finset.mem_range.mp hv)
  rw [hz, zero_add, Finset.sum_Ico_eq_sum_range]
  have hlen : M + 1 - u = M - u + 1 := by omega
  rw [hlen]
  calc
    _ = ∑ k ∈ Finset.range (M - u + 1),
          success b₀ b₁ u ^ k * (1 - success b₀ b₁ u) ^ (M - u - k) *
            ((M - u).choose k : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have h₁ : u ≤ u + k := by omega
        have h₂ : u + k ≤ M := by omega
        have h₃ : M - (u + k) = M - u - k := by omega
        rw [transition, if_pos ⟨h₁, h₂⟩, Nat.add_sub_cancel_left, h₃]
        ring
    _ = (success b₀ b₁ u + (1 - success b₀ b₁ u)) ^ (M - u) := (add_pow _ _ _).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private theorem mass_succ_sum (M : ℕ) (b₀ b₁ : ℝ) (t : ℕ) {v n : ℕ} (hv : v ≤ n) :
    mass M b₀ b₁ (t + 1) v =
      ∑ u ∈ Finset.range (n + 1), mass M b₀ b₁ t u * transition M b₀ b₁ u v := by
  rw [mass]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hv))
  intro u _ hu
  have h : ¬ u < v + 1 := fun h => hu (Finset.mem_range.mpr h)
  rw [transition_eq_zero_of_lt M b₀ b₁ (by omega : v < u), mul_zero]

private theorem mass_sum (M : ℕ) (b₀ b₁ : ℝ) (t : ℕ) :
    ∑ v ∈ Finset.range (M + 1), mass M b₀ b₁ t v = 1 := by
  induction t with
  | zero => simp [mass, Finset.sum_ite_eq']
  | succ t ih =>
    calc
      _ = ∑ v ∈ Finset.range (M + 1), ∑ u ∈ Finset.range (M + 1),
            mass M b₀ b₁ t u * transition M b₀ b₁ u v :=
        Finset.sum_congr rfl fun v hv =>
          mass_succ_sum M b₀ b₁ t (Nat.le_of_lt_succ (Finset.mem_range.mp hv))
      _ = ∑ u ∈ Finset.range (M + 1), ∑ v ∈ Finset.range (M + 1),
            mass M b₀ b₁ t u * transition M b₀ b₁ u v := Finset.sum_comm
      _ = 1 := by
        rw [← ih]
        apply Finset.sum_congr rfl
        intro u hu
        rw [← Finset.mul_sum,
          transition_sum M b₀ b₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hu)), mul_one]

private theorem binary_depth (P : ℝ[X]) (t : ℕ) :
    (binaryRun P t).2 = if t = 0 then 0 else t.log2 + 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp [binaryRun]
    | succ t =>
      rw [binaryRun.eq_2]
      simp only [Nat.succ_ne_zero, if_false, Nat.log2_def t.succ]
      change (binaryRun P ((t + 1) / 2)).2 + 1 =
        (if 2 ≤ t + 1 then ((t + 1) / 2).log2 + 1 else 0) + 1
      rw [ih _ (by omega : (t + 1) / 2 < t + 1)]
      by_cases h : 2 ≤ t + 1
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega)]

private theorem characteristic_natDegree (M m : ℕ) (b₀ b₁ : ℝ) :
    (characteristic M m b₀ b₁).natDegree = m + 1 := by
  unfold characteristic
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, Nat.cast_id]

private theorem binary_degree {P : ℝ[X]} {m : ℕ} (hP : P.Monic)
    (hd : P.natDegree = m + 1) (t : ℕ) : (binaryPower P t).natDegree ≤ m := by
  cases t with
  | zero => simp [binaryPower, binaryRun]
  | succ t =>
    have hne : P ≠ 1 := by
      intro h
      rw [h, natDegree_one] at hd
      omega
    rw [binaryPower, binaryRun.eq_2]
    have h := natDegree_modByMonic_lt
      ((binaryRun P ((t + 1) / 2)).1 ^ 2 * X ^ ((t + 1) % 2)) hP hne
    rw [hd] at h
    exact Nat.le_of_lt_succ h

private noncomputable def transitionMatrix (M m : ℕ) (b₀ b₁ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => transition M b₀ b₁ i.val j.val

private theorem transitionMatrix_charpoly (M m : ℕ) (hm : m ≤ M) (b₀ b₁ : ℝ) :
    (transitionMatrix M m b₀ b₁).charpoly = characteristic M m b₀ b₁ := by
  have htri : (transitionMatrix M m b₀ b₁).IsUpperTriangular := by
    intro i j h
    exact transition_eq_zero_of_lt M b₀ b₁ h
  rw [Matrix.charpoly_of_isUpperTriangular _ htri, characteristic]
  apply Finset.prod_congr rfl
  intro i _
  have hi : i.val ≤ M := (Nat.le_of_lt_succ i.isLt).trans hm
  simp [transitionMatrix, transition, hi]

-- Paths ending at v ≤ m lie entirely in the states from 0 to m.
private theorem transitionMatrix_pow (M m : ℕ) (b₀ b₁ : ℝ) (t : ℕ) (v : Fin (m + 1)) :
    (transitionMatrix M m b₀ b₁ ^ t) 0 v = mass M b₀ b₁ t v.val := by
  induction t generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply, mass]
    have hz : (0 : Fin (m + 1)) = v ↔ v.val = 0 := by
      rw [← Fin.val_eq_val]
      exact eq_comm
    simp only [hz]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, transitionMatrix]
    rw [Fin.sum_univ_eq_sum_range
      (fun u => mass M b₀ b₁ t u * transition M b₀ b₁ u v.val)]
    exact (mass_succ_sum M b₀ b₁ t (Nat.le_of_lt_succ v.isLt)).symm

-- Cayley–Hamilton permits reduction after each squaring.
private theorem aeval_binaryPower {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℝ) (t : ℕ) :
    aeval T (binaryPower T.charpoly t) = T ^ t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp [binaryPower, binaryRun]
    | succ t =>
      have h := ih ((t + 1) / 2) (by omega)
      rw [binaryPower, binaryRun.eq_2]
      change aeval T ((binaryPower T.charpoly ((t + 1) / 2) ^ 2 *
        X ^ ((t + 1) % 2)) %ₘ T.charpoly) = T ^ (t + 1)
      rw [← Matrix.aeval_eq_aeval_mod_charpoly, map_mul, map_pow, map_pow, aeval_X, h,
        ← pow_mul, ← pow_add]
      congr 1
      have hdiv := Nat.div_add_mod (t + 1) 2
      omega

private theorem aeval_apply_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℝ) (R : ℝ[X]) {d : ℕ} (hR : R.natDegree < d) (i j : n) :
    (aeval T R) i j = ∑ k ∈ Finset.range d, R.coeff k * (T ^ k) i j := by
  conv_lhs => rw [R.as_sum_range_C_mul_X_pow' hR]
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end OMA_mo_278622

open OMA.S_mo_278622 OMA_mo_278622 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm b₀ b₁ t
  refine ⟨mass_nonneg M b₀ b₁ t, mass_sum M b₀ b₁ t, ?_⟩
  let T := transitionMatrix M m b₀ b₁
  let P := characteristic M m b₀ b₁
  let R := binaryPower P t
  change R.natDegree ≤ m ∧
    mass M b₀ b₁ t m = (∑ j ∈ Finset.range (m + 1), R.coeff j * mass M b₀ b₁ j m) ∧
    (binaryRun P t).2 = (if t = 0 then 0 else t.log2 + 1)
  have hc : T.charpoly = P := transitionMatrix_charpoly M m hm b₀ b₁
  have hP : P.Monic := hc ▸ Matrix.charpoly_monic T
  have hR : R.natDegree ≤ m := binary_degree hP (characteristic_natDegree M m b₀ b₁) t
  refine ⟨hR, ?_, binary_depth P t⟩
  have hEval : aeval T R = T ^ t := by
    simpa only [hc] using aeval_binaryPower T t
  let v : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  calc
    mass M b₀ b₁ t m = (T ^ t) 0 v := (transitionMatrix_pow M m b₀ b₁ t v).symm
    _ = (aeval T R) 0 v := by rw [hEval]
    _ = ∑ j ∈ Finset.range (m + 1), R.coeff j * (T ^ j) 0 v :=
      aeval_apply_eq_sum T R (Nat.lt_succ_of_le hR) 0 v
    _ = ∑ j ∈ Finset.range (m + 1), R.coeff j * mass M b₀ b₁ j m := by
      exact Finset.sum_congr rfl fun j _ => congrArg (R.coeff j * ·)
        (transitionMatrix_pow M m b₀ b₁ j v)
