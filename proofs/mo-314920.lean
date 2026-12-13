import OMAStatements.S_mo_314920
import Mathlib

open scoped BigOperators
open OMA.S_mo_314920

namespace OMA.SpinProof

variable {k : Type} [Field k] {n : ℕ}

private def toggle (i : Fin n) (S : Finset (Fin n)) :=
  if i ∈ S then S.erase i else insert i S

private lemma mem_toggle {i j : Fin n} (h : j ≠ i) (S : Finset (Fin n)) :
    j ∈ toggle i S ↔ j ∈ S := by
  by_cases hi : i ∈ S <;> simp [toggle, hi, h]

private lemma self_toggle (i : Fin n) (S : Finset (Fin n)) :
    i ∈ toggle i S ↔ i ∉ S := by
  by_cases hi : i ∈ S <;> simp [toggle, hi]

private lemma toggle_self (i : Fin n) (S : Finset (Fin n)) :
    toggle i (toggle i S) = S := by
  by_cases hi : i ∈ S <;> simp [toggle, hi]

private lemma toggle_comm {i j : Fin n} (h : i ≠ j) (S : Finset (Fin n)) :
    toggle j (toggle i S) = toggle i (toggle j S) := by
  ext x
  by_cases hx : x = i
  · subst x
    rw [mem_toggle h, self_toggle, self_toggle, mem_toggle h]
  by_cases hy : x = j
  · subst x
    rw [self_toggle, mem_toggle h.symm, mem_toggle h.symm, self_toggle]
  rw [mem_toggle hy, mem_toggle hx, mem_toggle hx, mem_toggle hy]

private lemma sign_insert (i j : Fin n) (S : Finset (Fin n)) (hj : j ∉ S) :
    (sgn i (insert j S) : k) = (if j < i then -1 else 1) * sgn i S := by
  by_cases h : j < i
  · have hf : j ∉ S.filter (· < i) := fun hm => hj (Finset.mem_filter.mp hm).1
    simp [sgn, Finset.filter_insert, h, Finset.card_insert_of_notMem hf, pow_succ, mul_comm]
  · simp [sgn, Finset.filter_insert, h]

private lemma sign_toggle (i j : Fin n) (S : Finset (Fin n)) :
    (sgn i (toggle j S) : k) = (if j < i then -1 else 1) * sgn i S := by
  by_cases hj : j ∈ S
  · have hh := sign_insert (k := k) i j (S.erase j) (Finset.notMem_erase j S)
    rw [Finset.insert_erase hj] at hh
    by_cases h : j < i <;> simp [toggle, hj, h] at hh ⊢
    · rw [hh, neg_neg]
    · exact hh.symm
  · simpa [toggle, hj] using sign_insert (k := k) i j S hj

private abbrev L {k : Type} [Field k] {n : ℕ} := Module.End k (Finset (Fin n) → k)

private def op (b : Bool) (i : Fin n) : L (k := k) (n := n) where
  toFun φ S := if decide (i ∈ S) = b then sgn i S * φ (toggle i S) else 0
  map_add' φ ψ := by
    funext S
    by_cases h : decide (i ∈ S) = b <;> simp [h, mul_add]
  map_smul' r φ := by
    funext S
    by_cases h : decide (i ∈ S) = b <;> simp [h, mul_left_comm]

private abbrev a (i : Fin n) : L (k := k) (n := n) := op false i
private abbrev c (i : Fin n) : L (k := k) (n := n) := op true i

private lemma a_apply (i : Fin n) (φ : Finset (Fin n) → k) :
    a i φ = annihilate i φ := by
  funext S
  by_cases hi : i ∈ S <;> simp [op, toggle, annihilate, hi]

private lemma c_apply (i : Fin n) (φ : Finset (Fin n) → k) :
    c i φ = create i φ := by
  funext S
  by_cases hi : i ∈ S <;> simp [op, toggle, create, hi]

private def ac (x y : L (k := k) (n := n)) := x * y + y * x
private def co (x y : L (k := k) (n := n)) := x * y - y * x

private lemma ac_off (b d : Bool) {i j : Fin n} (h : i ≠ j) :
    ac (op (k := k) b i) (op d j) = 0 := by
  apply LinearMap.ext
  intro φ
  funext S
  change
    (if decide (i ∈ S) = b then sgn i S *
      (if decide (j ∈ toggle i S) = d then sgn j (toggle i S) *
        φ (toggle j (toggle i S)) else 0) else 0) +
    (if decide (j ∈ S) = d then sgn j S *
      (if decide (i ∈ toggle j S) = b then sgn i (toggle j S) *
        φ (toggle i (toggle j S)) else 0) else 0) = (0 : k)
  simp only [mem_toggle h.symm, mem_toggle h, toggle_comm h, sign_toggle]
  rcases lt_or_gt_of_ne h with hij | hji <;>
    by_cases hb : decide (i ∈ S) = b <;> by_cases hd : decide (j ∈ S) = d <;>
    simp [*, not_lt_of_gt] <;> ring

private lemma op_sq (b : Bool) (i : Fin n) :
    op (k := k) b i * op (k := k) b i = 0 := by
  apply LinearMap.ext
  intro φ
  funext S
  change (if decide (i ∈ S) = b then sgn i S *
    (if decide (i ∈ toggle i S) = b then sgn i (toggle i S) *
        φ (toggle i (toggle i S)) else 0) else 0) = (0 : k)
  simp only [self_toggle]
  cases b <;> by_cases hi : i ∈ S <;> simp [hi]

private lemma ac_diag (i : Fin n) : ac (a (k := k) i) (c i) = 1 := by
  apply LinearMap.ext
  intro φ
  funext S
  change
    (if decide (i ∈ S) = false then sgn i S *
      (if decide (i ∈ toggle i S) = true then sgn i (toggle i S) *
        φ (toggle i (toggle i S)) else 0) else 0) +
    (if decide (i ∈ S) = true then sgn i S *
      (if decide (i ∈ toggle i S) = false then sgn i (toggle i S) *
        φ (toggle i (toggle i S)) else 0) else 0) = φ S
  simp only [self_toggle, toggle_self, sign_toggle]
  have hs : (sgn i S : k) * sgn i S = 1 := by
    rw [sgn, ← mul_pow]
    simp
  by_cases hi : i ∈ S <;> simp [hi, ← mul_assoc, hs]

private lemma ac_same (b : Bool) (i j : Fin n) :
    ac (op (k := k) b i) (op b j) = 0 := by
  by_cases h : i = j
  · subst j
    simp [ac, op_sq]
  · exact ac_off b b h

private lemma ac_ac (i j : Fin n) :
    ac (a (k := k) i) (c j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    exact ac_diag i
  · exact ac_off false true h

private lemma ac_swap (x y : L (k := k) (n := n)) : ac x y = ac y x := add_comm _ _

private def pair (r : k) (x y : L (k := k) (n := n)) :=
  x * y + r • (y * x)

private lemma pair_ac (x y : L (k := k) (n := n)) : pair (1 : k) x y = ac x y := by
  simp [pair, ac]

private lemma pair_co (x y : L (k := k) (n := n)) : pair (-1 : k) x y = co x y := by
  unfold pair co
  exact (congrArg (fun w : L (k := k) (n := n) => x * y + w)
    (neg_one_smul k (y * x))).trans (sub_eq_add_neg _ _).symm

private lemma pair_add_left (r : k) (x y z : L (k := k) (n := n)) :
    pair r (x + y) z = pair r x z + pair r y z := by
  simp only [pair, add_mul, mul_add, smul_add]
  abel

private lemma pair_add_right (r : k) (x y z : L (k := k) (n := n)) :
    pair r x (y + z) = pair r x y + pair r x z := by
  simp only [pair, add_mul, mul_add, smul_add]
  abel

private lemma pair_sum_left {ι : Type} (s : Finset ι) (r : k)
    (x : ι → L (k := k) (n := n)) (y : L (k := k) (n := n)) :
    pair r (∑ i ∈ s, x i) y = ∑ i ∈ s, pair r (x i) y := by
  simp only [pair, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.sum_add_distrib]

private lemma pair_sum_right {ι : Type} (s : Finset ι) (r : k)
    (x : L (k := k) (n := n)) (y : ι → L (k := k) (n := n)) :
    pair r x (∑ i ∈ s, y i) = ∑ i ∈ s, pair r x (y i) := by
  simp only [pair, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.sum_add_distrib]

private lemma pair_smul_left (r t : k) (x y : L (k := k) (n := n)) :
    pair r (t • x) y = t • pair r x y := by
  simp only [pair, smul_mul_assoc, mul_smul_comm, smul_add]
  rw [smul_comm r t]

private lemma pair_smul_right (r t : k) (x y : L (k := k) (n := n)) :
    pair r x (t • y) = t • pair r x y := by
  simp only [pair, smul_mul_assoc, mul_smul_comm, smul_add]
  rw [smul_comm r t]

private def X (v : Fin n → k) : L (k := k) (n := n) := ∑ i, v i • a i
private def Y (ξ : Fin n → k) : L (k := k) (n := n) := ∑ j, ξ j • c j
private def Q (v ξ : Fin n → k) := X v + Y ξ

private lemma ac_XY (v ξ : Fin n → k) :
    ac (X v) (Y ξ) = (∑ i, v i * ξ i) • (1 : L (k := k) (n := n)) := by
  rw [← pair_ac]
  simp only [X, Y, pair_sum_left, pair_smul_left, pair_sum_right, pair_smul_right,
    pair_ac, ac_ac, Finset.smul_sum, smul_ite, smul_zero, smul_smul]
  simp [← Finset.sum_smul, mul_comm]

private lemma square (h₂ : (2 : k) ≠ 0) (v ξ : Fin n → k) :
    Q v ξ * Q v ξ = (∑ i, v i * ξ i) • (1 : L (k := k) (n := n)) := by
  have hx : ac (X v) (X v) = 0 := by
    rw [← pair_ac]
    simp [X, pair_sum_left, pair_smul_left, pair_sum_right, pair_smul_right,
      pair_ac, ac_same]
  have hy : ac (Y ξ) (Y ξ) = 0 := by
    rw [← pair_ac]
    simp [Y, pair_sum_left, pair_smul_left, pair_sum_right, pair_smul_right,
      pair_ac, ac_same]
  have he : (2 : k) • (Q v ξ * Q v ξ) = (2 : k) •
      ((∑ i, v i * ξ i) • (1 : L (k := k) (n := n))) := by
    calc
      _ = ac (Q v ξ) (Q v ξ) := by rw [two_smul, ac]
      _ = _ := by
        rw [← pair_ac]
        simp only [Q, pair_add_left, pair_add_right, pair_ac, hx, hy,
          ac_XY, ac_swap (Y ξ) (X v), zero_add, add_zero, two_smul]
  simpa [smul_smul, h₂] using congrArg (fun z : L (k := k) (n := n) => (2 : k)⁻¹ • z) he

private def E (A : Fin n → Fin n → k) : L (k := k) (n := n) :=
  ∑ i, ∑ j, A i j • (-(c j * a i))

private def T (A : Fin n → Fin n → k) : L (k := k) (n := n) :=
  (∑ i, A i i) • 1

private def P (A : Fin n → Fin n → k) : L (k := k) (n := n) :=
  (2 : k)⁻¹ • ∑ i, ∑ j, A i j • (a i * c j - c j * a i)

private lemma spin_eq (h₂ : (2 : k) ≠ 0) (A : Fin n → Fin n → k) :
    P A = E A + (2 : k)⁻¹ • T A := by
  have ht (i j : Fin n) : a (k := k) i * c j - c j * a i =
      (2 : k) • (-(c j * a i)) + ac (a i) (c j) := by
    rw [two_smul, ac]
    abel
  have htrace : (∑ i, ∑ j, A i j • ac (a i) (c j)) = T A := by
    simp [ac_ac, T, ← Finset.sum_smul]
  unfold P
  simp only [ht, smul_add, Finset.sum_add_distrib, htrace]
  have hh : (∑ i, ∑ j, A i j • ((2 : k) • (-(c j * a i)))) = (2 : k) • E A := by
    simp only [E, Finset.smul_sum, smul_comm (2 : k)]
  rw [hh]
  simp [smul_smul, h₂]

private lemma neg_mul_commutator {R : Type*} [Ring R] (x y z : R) :
    -(x * y) * z - z * (-(x * y)) = (x * z + z * x) * y - x * (y * z + z * y) := by
  noncomm_ring

private lemma co_neg_mul (x y z : L (k := k) (n := n)) :
    co (-(x * y)) z = ac x z * y - x * ac y z :=
  neg_mul_commutator x y z

private lemma co_a (i j l : Fin n) :
    co (-(c (k := k) j * a i)) (a l) = if l = j then a i else 0 := by
  rw [co_neg_mul, ac_swap (c j) (a l), ac_ac, ac_same]
  split_ifs <;> simp

private lemma co_c (i j l : Fin n) :
    co (-(c (k := k) j * a i)) (c l) = if i = l then -c j else 0 := by
  rw [co_neg_mul, ac_same, ac_ac]
  split_ifs <;> simp

private lemma co_E_a (A : Fin n → Fin n → k) (l : Fin n) :
    co (E A) (a l) = ∑ i, A i l • a i := by
  rw [← pair_co]
  simp only [E, pair_sum_left, pair_smul_left, pair_co, co_a, smul_ite, smul_zero]
  simp

private lemma co_E_c (A : Fin n → Fin n → k) (l : Fin n) :
    co (E A) (c l) = ∑ j, (-A l j) • c j := by
  rw [← pair_co]
  simp only [E, pair_sum_left, pair_smul_left, pair_co, co_c]
  rw [Finset.sum_comm]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro j _
  exact (smul_neg (A l j) (c (k := k) j)).trans (neg_smul (A l j) (c (k := k) j)).symm

private lemma co_EX (A : Fin n → Fin n → k) (v : Fin n → k) :
    co (E A) (X v) = X (fun i => ∑ j, A i j * v j) := by
  rw [← pair_co]
  simp only [X, pair_sum_right, pair_smul_right, pair_co, co_E_a, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul, mul_comm]

private lemma co_EY (A : Fin n → Fin n → k) (ξ : Fin n → k) :
    co (E A) (Y ξ) = Y (fun j => -∑ i, A i j * ξ i) := by
  rw [← pair_co]
  simp only [Y, pair_sum_right, pair_smul_right, pair_co, co_E_c, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul, ← Finset.sum_neg_distrib, mul_neg, mul_comm]

private lemma covariance (h₂ : (2 : k) ≠ 0) (A : Fin n → Fin n → k) (v ξ : Fin n → k) :
    co (P A) (Q v ξ) = Q (fun i => ∑ j, A i j * v j) (fun j => -∑ i, A i j * ξ i) := by
  rw [spin_eq h₂, ← pair_co, pair_add_left, pair_smul_left]
  have hT : pair (-1 : k) (T A) (Q v ξ) = 0 := by
    rw [T, pair_smul_left, pair_co]
    simp [co]
  rw [hT, smul_zero, add_zero]
  simp only [Q, pair_add_right, pair_co, co_EX, co_EY]

private lemma Q_apply (v ξ : Fin n → k) (φ : Finset (Fin n) → k) :
    Q v ξ φ = cliffAct v ξ φ := by
  funext S
  simp only [Q, X, Y, cliffAct, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    a_apply, c_apply]

private lemma E_apply (A : Fin n → Fin n → k) (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    E A φ S = extAct A φ S := by
  simp only [E, extAct, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    Module.End.mul_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul,
    c_apply, a_apply, mul_neg, Finset.sum_neg_distrib]

private lemma P_apply (A : Fin n → Fin n → k) (φ : Finset (Fin n) → k) :
    P A φ = spinAct A φ := by
  funext S
  simp only [P, spinAct, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul,
    a_apply, c_apply]

private lemma result (h₂ : (2 : k) ≠ 0) (v ξ : Fin n → k) (A : Fin n → Fin n → k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) :
    (cliffAct v ξ (cliffAct v ξ φ) S = (∑ i : Fin n, v i * ξ i) * φ S) ∧
    (spinAct A φ S = extAct A φ S + (2 : k)⁻¹ * (∑ i : Fin n, A i i) * φ S) ∧
    (spinAct A (cliffAct v ξ φ) S - cliffAct v ξ (spinAct A φ) S =
      cliffAct (fun i => ∑ j : Fin n, A i j * v j)
               (fun j => - ∑ i : Fin n, A i j * ξ i) φ S) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun z : L (k := k) (n := n) => z φ S) (square h₂ v ξ)
    simpa only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      Module.End.one_apply, Q_apply] using h
  · have h := congrArg (fun z : L (k := k) (n := n) => z φ S) (spin_eq h₂ A)
    simpa only [T, smul_smul, LinearMap.add_apply, Pi.add_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, Module.End.one_apply, P_apply, E_apply] using h
  · have h := congrArg (fun z : L (k := k) (n := n) => z φ S) (covariance h₂ A v ξ)
    simpa only [co, LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply, P_apply,
      Q_apply] using h

end OMA.SpinProof

theorem OMA.solution : type_of% @OMA.S_mo_314920.main := by
  intro k inst h₂ n v ξ A φ S
  exact OMA.SpinProof.result h₂ v ξ A φ S
