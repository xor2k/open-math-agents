import OMAStatements.S_mo_149734

open OMA.S_mo_149734
open LaurentPolynomial (T)

namespace Mo149734Proof

lemma coeffShift (x : L) (n k : ℤ) :
    (x * T n).coeff k = x.coeff (k - n) := by
  change (x * AddMonoidAlgebra.single n (1 : ℚ)).coeff k = _
  first
  | rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]
  | simpa only [mul_one, sub_eq_add_neg] using
      (AddMonoidAlgebra.mul_single_apply x (1 : ℚ) n k)

lemma coeffAdd (x y : L) (k : ℤ) :
    (x + y).coeff k = x.coeff k + y.coeff k := by
  first | rfl | simp

lemma coeffSub (x y : L) (k : ℤ) :
    (x - y).coeff k = x.coeff k - y.coeff k := by
  first | rfl | simp

lemma coeffNeg (x : L) (k : ℤ) : (-x).coeff k = -x.coeff k := by
  first | rfl | simp

lemma coeffZero (k : ℤ) : (0 : L).coeff k = 0 := by
  first | rfl | simp

lemma regOfNonneg {r : ℕ} (d : Fin r → ℤ) (m : ℤ)
    (h : ∀ j, 0 ≤ d j + m) : reg d m := by
  intro a
  let b : Sec r := fun j =>
    AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun k : ℤ => 0 ≤ k) (a j).coeff)
  let c : Sec r := fun j =>
    AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun k : ℤ => ¬ 0 ≤ k) (a j).coeff)
  have hb (j : Fin r) (k : ℤ) :
      (b j).coeff k = if 0 ≤ k then (a j).coeff k else 0 := by
    change Finsupp.filter (fun l : ℤ => 0 ≤ l) (a j).coeff k = _
    exact Finsupp.filter_apply _ _ _
  have hc (j : Fin r) (k : ℤ) :
      (c j).coeff k = if ¬ 0 ≤ k then (a j).coeff k else 0 := by
    change Finsupp.filter (fun l : ℤ => ¬ 0 ≤ l) (a j).coeff k = _
    exact Finsupp.filter_apply _ _ _
  refine ⟨b, c, ?_, ?_, ?_⟩
  · intro j k hk
    change k < 0 at hk
    simp [hb, not_le_of_gt hk]
  · intro j k hk
    change d j + (m - 1) < k at hk
    have hj := h j
    have hk' : 0 ≤ k := by omega
    simp [hc, hk']
  · funext j
    apply LaurentPolynomial.ext
    intro k
    change (a j).coeff k = (b j + c j).coeff k
    rw [coeffAdd, hb, hc]
    by_cases hk : 0 ≤ k <;> simp [hk]

lemma finOne (j : Fin 1) : j = 0 := by
  apply Fin.ext
  change j.val = 0
  have hj := j.isLt
  omega

lemma finTwo (j : Fin 2) : j = 0 ∨ j = 1 := by
  have hj := j.isLt
  by_cases h : j.val = 0
  · exact Or.inl (Fin.ext h)
  · right
    apply Fin.ext
    change j.val = 1
    omega

def pairSec (x y : L) : Sec 2 := fun j => if j = 0 then x else y

lemma pairZero (x y : L) : pairSec x y 0 = x := by rfl

lemma pairOne (x y : L) : pairSec x y 1 = y := by rfl

set_option maxHeartbeats 1000000 in
lemma exampleSES :
    ∃ (i : Sec 1 →ₗ[L] Sec 2) (p : Sec 2 →ₗ[L] Sec 1),
      SES (fun _ => -2) (fun _ => 0) (fun _ => 2) i p := by
  let i : Sec 1 →ₗ[L] Sec 2 :=
    { toFun := fun a => pairSec (a 0 * T 2) (a 0)
      map_add' := by
        intro a b
        funext j
        rcases finTwo j with rfl | rfl
        · change (a 0 + b 0) * T 2 = a 0 * T 2 + b 0 * T 2
          exact add_mul _ _ _
        · rfl
      map_smul' := by
        intro c a
        funext j
        rcases finTwo j with rfl | rfl
        · change (c * a 0) * T 2 = c * (a 0 * T 2)
          exact mul_assoc _ _ _
        · rfl }
  let p : Sec 2 →ₗ[L] Sec 1 :=
    { toFun := fun b _ => b 0 - b 1 * T 2
      map_add' := by
        intro a b
        funext j
        change (a 0 + b 0) - (a 1 + b 1) * T 2 =
          (a 0 - a 1 * T 2) + (b 0 - b 1 * T 2)
        ring
      map_smul' := by
        intro c b
        funext j
        change c * b 0 - (c * b 1) * T 2 = c * (b 0 - b 1 * T 2)
        rw [mul_sub, mul_assoc] }
  have hi0 (a : Sec 1) : i a 0 = a 0 * T 2 := by rfl
  have hi1 (a : Sec 1) : i a 1 = a 0 := by rfl
  have hp (b : Sec 2) (j : Fin 1) : p b j = b 0 - b 1 * T 2 := by rfl
  have hinj : Function.Injective i := by
    intro a b h
    have hab : i a 1 = i b 1 := congrFun h (1 : Fin 2)
    funext j
    rw [finOne j]
    simpa only [hi1] using hab
  refine ⟨i, p, ?_⟩
  intro t v
  refine ⟨?_, ?_, hinj, ?_, ?_⟩
  · intro a ha j k hk
    rcases finTwo j with rfl | rfl
    · rw [hi0, coeffShift]
      apply ha 0 (k - 2)
      cases v
      · change k < 0 at hk
        change k - 2 < 0
        omega
      · change (0 : ℤ) + t < k at hk
        change (-2 : ℤ) + t < k - 2
        omega
    · rw [hi1]
      apply ha 0 k
      cases v
      · exact hk
      · change (0 : ℤ) + t < k at hk
        change (-2 : ℤ) + t < k
        omega
  · intro b hb j k hk
    have h0 : (b 0).coeff k = 0 := by
      apply hb 0 k
      cases v
      · exact hk
      · change (2 : ℤ) + t < k at hk
        change (0 : ℤ) + t < k
        omega
    have h1 : (b 1).coeff (k - 2) = 0 := by
      apply hb 1 (k - 2)
      cases v
      · change k < 0 at hk
        change k - 2 < 0
        omega
      · change (2 : ℤ) + t < k at hk
        change (0 : ℤ) + t < k - 2
        omega
    simp only [hp, coeffSub, coeffShift, h0, h1, sub_self]
  · intro b hb
    constructor
    · intro h
      have h0 : p b 0 = (0 : L) := congrFun h (0 : Fin 1)
      have he : b 0 = b 1 * T 2 := by
        rw [hp] at h0
        exact sub_eq_zero.mp h0
      refine ⟨fun _ => b 1, ?_, ?_⟩
      · intro j k hk
        change (b 1).coeff k = 0
        cases v
        · exact hb 1 k hk
        · have hbk : (b 0).coeff (k + 2) = 0 := by
            apply hb 0 (k + 2)
            change (-2 : ℤ) + t < k at hk
            change (0 : ℤ) + t < k + 2
            omega
          have hindex : k + 2 - 2 = k := by omega
          rw [he, coeffShift, hindex] at hbk
          exact hbk
      · funext j
        rcases finTwo j with rfl | rfl
        · change b 1 * T 2 = b 0
          exact he.symm
        · rfl
    · rintro ⟨a, _, rfl⟩
      funext j
      change p (i a) j = (0 : L)
      rw [hp, hi0, hi1, sub_self]
  · intro c hc
    cases v
    · refine ⟨pairSec (c 0) 0, ?_, ?_⟩
      · intro j k hk
        rcases finTwo j with rfl | rfl
        · rw [pairZero]
          exact hc 0 k hk
        · rw [pairOne, coeffZero]
      · funext j
        simp only [hp, pairZero, pairOne, zero_mul, sub_zero, finOne j]
    · refine ⟨pairSec 0 (-(c 0 * T (-2))), ?_, ?_⟩
      · intro j k hk
        rcases finTwo j with rfl | rfl
        · rw [pairZero, coeffZero]
        · have hck : (c 0).coeff (k - (-2)) = 0 := by
            apply hc 0 (k - (-2))
            change (0 : ℤ) + t < k at hk
            change (2 : ℤ) + t < k - (-2)
            omega
          simp only [pairOne, coeffNeg, coeffShift, hck, neg_zero]
      · funext j
        have hindex : (-2 : ℤ) + 2 = 0 := by norm_num
        have hcancel : c 0 * T (-2) * T 2 = c 0 := by
          rw [LaurentPolynomial.mul_T_assoc, hindex, LaurentPolynomial.T_zero, mul_one]
        simp only [hp, pairZero, pairOne, neg_mul, zero_sub, neg_neg, hcancel, finOne j]

lemma exampleNotReg : ¬ reg (fun _ : Fin 1 => (-2 : ℤ)) 0 := by
  intro h
  obtain ⟨b, c, hb, hc, hs⟩ := h (fun _ => T (-1))
  have hb' : (b 0).coeff (-1) = 0 := by
    apply hb 0 (-1)
    change (-1 : ℤ) < 0
    omega
  have hc' : (c 0).coeff (-1) = 0 := by
    apply hc 0 (-1)
    change (-2 : ℤ) + (0 - 1) < -1
    omega
  have hs' := congrArg (fun a : Sec 1 => (a 0).coeff (-1)) hs
  change (T (-1) : L).coeff (-1) = (b 0 + c 0).coeff (-1) at hs'
  have hbad : (1 : ℚ) = 0 := by
    simpa [LaurentPolynomial.T_apply, coeffAdd, hb', hc'] using hs'
  exact one_ne_zero hbad

end Mo149734Proof

open Mo149734Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
  intro h
  obtain ⟨i, p, hses⟩ := exampleSES
  have hf : reg (fun _ : Fin 1 => (2 : ℤ)) (0 - 1) := by
    apply regOfNonneg
    intro j
    change (0 : ℤ) ≤ 2 + (0 - 1)
    omega
  have he : reg (fun _ : Fin 2 => (0 : ℤ)) 0 := by
    apply regOfNonneg
    intro j
    change (0 : ℤ) ≤ 0 + 0
    omega
  exact exampleNotReg (@h 1 2 1 (fun _ => -2) (fun _ => 0) (fun _ => 2) i p 0 hses hf he)
