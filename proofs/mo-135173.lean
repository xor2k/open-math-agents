import OMAStatements.S_mo_135173
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_mo_135173.Helper

private lemma finSum_eq_sum {K : Type*} [AddCommMonoid K] :
    ∀ {n : ℕ} (f : Fin n → K), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, finSum_eq_sum, Fin.sum_univ_castSucc]

variable {K : Type} [Field K] {n : ℕ}

private lemma alt_of_skew (h2 : (2 : K) ≠ 0) {c : Fin n → Fin n → Fin n → K}
    (h : ∀ i j k, c i j k + c j i k = 0) : IsAlt c := by
  refine ⟨fun i k => ?_, h⟩
  apply (mul_eq_zero.mp (show (2 : K) * c i i k = 0 by rw [two_mul, h])).resolve_left h2

variable {c : Fin n → Fin n → Fin n → K}

private lemma gl_skew (hc : IsAlt c) (g v : Fin n → Fin n → K) (i j k : Fin n) :
    glAct g v c i j k + glAct g v c j i k = 0 := by
  simp only [glAct, finSum_eq_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [eq_neg_of_add_eq_zero_left (hc.2 q p r)]
  ring

private def nested (c : Fin n → Fin n → Fin n → K) (i j l m : Fin n) :=
  ∑ r, c i j r * c r l m

private lemma cyclic (hc : IsLieLaw c) (i j l m : Fin n) :
    nested c i j l m + nested c j l i m + nested c l i j m = 0 := by
  simpa only [jacobi, finSum_eq_sum, Finset.sum_add_distrib, nested] using hc.2 i j l m

private lemma contract (c : Fin n → Fin n → Fin n → K) (g v : Fin n → Fin n → K)
    (hv : matMul v g = matId) (t l m : Fin n) :
    (∑ r, v t r * glAct g v c r l m) = ∑ d, ∑ s, g l d * c t d s * v s m := by
  have inv (u : Fin n) : (∑ r, v t r * g r u) = if t = u then 1 else 0 := by
    simpa only [matMul, matId, finSum_eq_sum] using congrFun (congrFun hv t) u
  let F (u : Fin n) := ∑ d, ∑ s, g l d * c u d s * v s m
  have expand (r : Fin n) : glAct g v c r l m = ∑ u, g r u * F u := by
    simp only [glAct, finSum_eq_sum, F, Finset.mul_sum, mul_assoc]
  simp only [expand, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, inv, ite_mul, one_mul, zero_mul]
  simp [F]

private def pull (F : Fin n → Fin n → Fin n → Fin n → K) (x y z w : Fin n → K) :=
  ∑ a, ∑ b, ∑ d, ∑ s, x a * y b * z d * F a b d s * w s

private lemma rotate (F : Fin n → Fin n → Fin n → Fin n → K) (x y z w : Fin n → K) :
    pull F z x y w = pull (fun a b d s => F d a b s) x y z w := by
  unfold pull
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun s _ => by ring

private lemma gl_nested (c : Fin n → Fin n → Fin n → K) (g v : Fin n → Fin n → K)
    (hv : matMul v g = matId) (i j l m : Fin n) :
    nested (glAct g v c) i j l m = pull (nested c) (g i) (g j) (g l) (fun s => v s m) := by
  unfold pull
  conv_lhs =>
    unfold nested
    arg 2
    ext r
    lhs
    unfold glAct
  simp only [finSum_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have step (t : Fin n) :
      (∑ r, g i a * g j b * c a b t * v t r * glAct g v c r l m) =
      ∑ d, ∑ s, g i a * g j b * c a b t * (g l d * c t d s * v s m) := by
    simp only [mul_assoc (g i a * g j b * c a b t), ← Finset.mul_sum,
      contract c g v hv]
  simp only [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [nested, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => by ring

private lemma gl_jacobi (hc : IsLieLaw c) (g v : Fin n → Fin n → K)
    (hv : matMul v g = matId) (i j l m : Fin n) :
    jacobi (glAct g v c) i j l m = 0 := by
  rw [jacobi, finSum_eq_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  change nested (glAct g v c) i j l m + nested (glAct g v c) j l i m + nested (glAct g v c) l i j m = 0
  simp only [gl_nested c g v hv]
  rw [rotate _ (g l) (g i) (g j), rotate _ (g i) (g j) (g l),
    rotate _ (g i) (g j) (g l)]
  simp only [pull, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun s _ => ?_
  rw [← add_mul, ← add_mul, ← mul_add, ← mul_add, cyclic hc, mul_zero, zero_mul]

private lemma ce_skew (hc : IsAlt c) (φ : Fin n → Fin n → K) (i j k : Fin n) :
    ceCoboundary c φ i j k + ceCoboundary c φ j i k = 0 := by
  simp only [ceCoboundary, finSum_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  linear_combination φ i r * hc.2 r j k + φ j r * hc.2 i r k - φ r k * hc.2 i j r

private lemma ce_term (c : Fin n → Fin n → Fin n → K) (φ : Fin n → Fin n → K)
    (i j l m : Fin n) :
    (∑ r, (ceCoboundary c φ i j r * c r l m + c i j r * ceCoboundary c φ r l m)) =
    ∑ s, (φ i s * nested c s j l m + φ j s * nested c i s l m +
      φ l s * nested c i j s m - nested c i j l s * φ s m) := by
  simp only [ceCoboundary, finSum_eq_sum, nested, Finset.sum_mul, Finset.mul_sum,
    sub_mul, add_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc]
  rw [Finset.sum_comm (f := fun r s => φ i s * (c s j r * c r l m)),
      Finset.sum_comm (f := fun r s => φ j s * (c i s r * c r l m)),
      Finset.sum_comm (f := fun r s => c i j s * (φ s r * c r l m)),
      Finset.sum_comm (f := fun r s => c i j r * (φ l s * c r s m)),
      Finset.sum_comm (f := fun r s => c i j r * (c r l s * φ s m))]
  simp only [mul_left_comm (c i j _) (φ l _)]
  ring

private lemma ce_jacobi (hc : IsLieLaw c) (φ : Fin n → Fin n → K) (i j l m : Fin n) :
    ceTwoCoboundary c (ceCoboundary c φ) i j l m = 0 := by
  rw [ceTwoCoboundary, finSum_eq_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ce_term, ce_term, ce_term, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  linear_combination φ i s * cyclic hc s j l m + φ j s * cyclic hc i s l m +
    φ l s * cyclic hc i j s m - φ s m * cyclic hc i j l s

private lemma finSum3 (f : Fin 3 → K) : finSum f = f 0 + f 1 + f 2 := by
  simp [finSum, Fin.last, Fin.castSucc]

set_option maxHeartbeats 1200000 in
private lemma so_lie : IsLieLaw (so3Law (K := K)) := by
  refine ⟨⟨fun i k => ?_, fun i j k => ?_⟩, fun i j l m => ?_⟩
  · fin_cases i <;> fin_cases k <;> simp [so3Law]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [so3Law]
  · fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
      simp [jacobi, finSum3, so3Law]

private lemma so_killing (i j : Fin 3) :
    killingForm (so3Law (K := K)) i j = if i = j then (-2 : K) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [killingForm, finSum3, so3Law] <;> ring

private def homotopy (ω : Fin 3 → Fin 3 → Fin 3 → K) : Fin 3 → Fin 3 → K
  | 0, 0 => (ω 0 1 2 + ω 2 0 1) / 2
  | 1, 1 => (ω 0 1 2 + ω 1 2 0) / 2
  | 2, 2 => (ω 1 2 0 + ω 2 0 1) / 2
  | 0, 1 => -ω 1 2 1
  | 0, 2 => -ω 0 1 0
  | 1, 2 => -ω 0 1 1
  | _, _ => 0

set_option maxHeartbeats 800000 in
private lemma so_rigid (h2 : (2 : K) ≠ 0) :
    IsInfinitesimallyRigid (so3Law (K := K)) := by
  intro ω hω
  refine ⟨homotopy ω, ?_⟩
  have skew (i j k : Fin 3) : ω i j k = -ω j i k :=
    eq_neg_of_add_eq_zero_left (hω.1.2 i j k)
  have hc0 := hω.2 0 1 2 0
  have hc1 := hω.2 0 1 2 1
  have hc2 := hω.2 0 1 2 2
  simp only [ceTwoCoboundary, finSum3, so3Law, hω.1.1, zero_mul, mul_zero,
    mul_one, mul_neg, add_zero, zero_add] at hc0 hc1 hc2
  have e0 : ω 2 0 2 = ω 0 1 1 := by linear_combination -hc0
  have e1 : ω 1 2 2 = ω 0 1 0 := by linear_combination hc1
  have e2 : ω 2 0 0 = ω 1 2 1 := by linear_combination hc2
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ceCoboundary, finSum3, so3Law, homotopy, hω.1.1,
      skew 1 0, skew 2 1, skew 0 2, e0, e1, e2] <;>
    field_simp [h2] <;> ring

end OMA.S_mo_135173.Helper

open OMA.S_mo_135173 OMA.S_mo_135173.Helper

theorem OMA.solution : type_of% @OMA.S_mo_135173.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K _ h2 n c hc
    exact ⟨fun g v _ hv => ⟨alt_of_skew h2 (gl_skew hc.1 g v), gl_jacobi hc g v hv⟩,
      fun φ => ⟨alt_of_skew h2 (ce_skew hc.1 φ), ce_jacobi hc φ⟩⟩
  · intro K _ h2
    exact ⟨so_lie, so_killing, so_rigid h2⟩
  · intro X I IsOpen m C O cover irr ho disj
    have meet (a : I) : ∃ k, ∃ x, C k x ∧ O a x := by
      obtain ⟨x, hx⟩ := (ho a).1
      obtain ⟨k, hk⟩ := cover x
      exact ⟨k, x, hk, hx⟩
    let f (a : I) := (meet a).choose
    have hf (a : I) : ∃ x, C (f a) x ∧ O a x := (meet a).choose_spec
    refine ⟨f, ?_⟩
    intro a b hab
    have hb : ∃ x, C (f a) x ∧ O b x := hab.symm ▸ hf b
    obtain ⟨x, _, ha, hb'⟩ := irr (f a) (O a) (O b) (ho a).2 (ho b).2 (hf a) hb
    exact disj a b x ha hb'
  · intro I m hf
    haveI : ∀ n, Countable (I n) := fun n => (hf n).choose_spec.countable
    exact Countable.exists_injective_nat _
  · haveI : Countable (List (List (ℕ × ℕ) × ℕ)) := inferInstance
    haveI (d : ℕ) : Countable (Fin d → Fin d → Fin d) := inferInstance
    haveI (d : ℕ) : Countable (Fin d → ℕ) := inferInstance
    haveI (d : ℕ) : Countable (Fin d → Fin d → ℕ) := inferInstance
    haveI : Countable ((d : ℕ) × (Fin d → Fin d → Fin d) × (Fin d → ℕ) ×
        (Fin d → Fin d → ℕ)) := inferInstance
    exact Countable.exists_injective_nat _
