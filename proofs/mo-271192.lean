import OMAStatements.S_mo_271192
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

noncomputable section

namespace OMA.Sol

open OMA.S_mo_271192

private lemma signNeg (a b : ℤ) : sgnProd (-a) (-b) = -sgnProd a b := by
  unfold sgnProd
  split_ifs <;> first | omega | ring

private lemma signComm (a b : ℤ) : sgnProd a b = sgnProd b a := by
  unfold sgnProd
  split_ifs <;> first | omega | ring

private lemma mutation (n : ℕ) (B : Fin n → Fin n → ℤ) (k : Fin n) (h : IsSkewSymm B) :
    IsSkewSymm (mutateMatrix B k) ∧ mutateMatrix (mutateMatrix B k) k = B := by
  constructor
  · intro i j
    unfold mutateMatrix
    by_cases e : i = k ∨ j = k
    · rw [if_pos e, if_pos (Or.symm e), h i j]
    · rw [if_neg e, if_neg (mt Or.symm e), h i j, h j k, h k i, signNeg,
          signComm (B k j) (B i k)]
      ring
  · funext i j
    simp only [mutateMatrix, or_true, true_or, ↓reduceIte, signNeg]
    split <;> ring

private lemma absent (L : Laur2) (a b : ℤ) (h : ∀ p ∈ L, p.1 ≠ (a,b)) :
    coeffOf L a b = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simpa [coeffOf, h p List.mem_cons_self] using ht

private lemma test (L M : Laur2) : laurEqBool L M = true ↔ laurEq L M := by
  simp only [laurEqBool, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h a b
    by_cases e : ∃ p ∈ L ++ M, p.1 = (a,b)
    · obtain ⟨p,hp,he⟩ := e
      simpa only [he] using h p hp
    · have h' : ∀ p ∈ L ++ M, p.1 ≠ (a,b) := fun p hp he => e ⟨p,hp,he⟩
      rw [absent L a b (fun p hp => h' p (List.mem_append_left M hp)),
          absent M a b (fun p hp => h' p (List.mem_append_right L hp))]
  · exact fun h p _ => h _ _

private abbrev R := AddMonoidAlgebra ℤ (ℤ × ℤ)

private def poly : Laur2 → R
  | [] => 0
  | p :: L => AddMonoidAlgebra.single p.1 p.2 + poly L

private lemma coeff (L : Laur2) (a b : ℤ) : (poly L).coeff (a,b) = coeffOf L a b := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [poly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : p.1 = (a,b) <;> simp [coeffOf, h]

private lemma interpret (L M : Laur2) : laurEq L M ↔ poly L = poly M := by
  constructor
  · intro h
    apply AddMonoidAlgebra.coeff_injective
    ext ⟨a,b⟩
    rw [coeff, coeff, h]
  · intro h a b
    rw [← coeff, ← coeff, h]

private lemma append (L M : Laur2) : poly (L ++ M) = poly L + poly M := by
  induction L with
  | nil => simp [poly]
  | cons p L ih => simp only [List.cons_append, poly, ih, add_assoc]

private lemma sub (L M : Laur2) : poly (laurSub L M) = poly L - poly M := by
  have hn : poly (laurNeg M) = -poly M := by
    unfold laurNeg
    induction M with
    | nil => simp [poly]
    | cons p M ih =>
      have he : (AddMonoidAlgebra.single p.1 (-p.2) : R) =
          -AddMonoidAlgebra.single p.1 p.2 :=
        map_neg (AddMonoidAlgebra.singleAddHom p.1 : ℤ →+ R) _
      simp only [List.map_cons, poly, he, ih, neg_add]
  unfold laurSub laurAdd
  rw [append, hn, sub_eq_add_neg]

private lemma mul (L M : Laur2) : poly (laurMul L M) = poly L * poly M := by
  unfold laurMul
  induction L with
  | nil => simp [poly]
  | cons p L ih =>
    rw [List.flatMap_cons, append, ih, poly, add_mul]
    congr 1
    clear ih
    induction M with
    | nil => simp [poly]
    | cons q M ih =>
      rw [List.map_cons, poly, ih, poly, mul_add, AddMonoidAlgebra.single_mul_single]
      rfl

private def ev : R →ₐ[ℤ] ℤ := AddMonoidAlgebra.lift ℤ ℤ (ℤ × ℤ) 1

private lemma evalPoly (L : Laur2) : ev (poly L) = eval11 L := by
  induction L with
  | nil => exact map_zero ev
  | cons p L ih =>
    rw [poly, map_add, ih]
    simp [ev, AddMonoidAlgebra.lift_single, eval11]

private lemma evalEq (L M : Laur2) (h : laurEq L M) : eval11 L = eval11 M := by
  rw [← evalPoly, ← evalPoly, (interpret L M).mp h]

private lemma cycleEq (m n : ℤ) (h : (m - 1) % 5 = (n - 1) % 5) :
    a2Var m = a2Var n := by
  apply congrArg a2Cycle
  apply Fin.ext
  simp only [h]

private lemma cycleLaw (m : ℤ) :
    a2Var (m + 5) = a2Var m ∧
    laurEq (laurMul (a2Var (m - 1)) (a2Var (m + 1))) (laurAdd (a2Var m) laurOne) := by
  refine ⟨cycleEq _ _ (by omega), ?_⟩
  let r := (m - 1) % 5
  have hr : 0 ≤ r ∧ r < 5 := by omega
  rw [cycleEq (m - 1) r (by omega), cycleEq (m + 1) (r + 2) (by omega),
      cycleEq m (r + 1) (by omega), ← test]
  obtain ⟨hl,hu⟩ := hr
  interval_cases r <;> decide

private lemma cycleDecision (L : Laur2) :
    decideA2 L = true ↔ ∃ m : ℤ, laurEq L (a2Var m) := by
  simp only [decideA2, List.any_eq_true, List.mem_range, test]
  constructor
  · rintro ⟨k,_,h⟩
    exact ⟨_,h⟩
  · rintro ⟨m,h⟩
    refine ⟨((m - 1) % 5).toNat, by omega, ?_⟩
    change laurEq L (a2Var (↑((m - 1) % 5).toNat + 1))
    rwa [cycleEq _ m (by omega)]

private lemma posIndex (n : ℕ) : kronVar (↑n + 1) = kronPos n := by
  rw [show (↑n : ℤ) + 1 = Int.ofNat (n+1) from rfl, kronVar]

private lemma negIndex (n : ℕ) : kronVar (2 - (n : ℤ)) = kronNeg n := by
  match n with
  | 0 | 1 | 2 => rfl
  | k + 3 =>
    rw [show 2 - (↑(k+3) : ℤ) = Int.negSucc k by omega, kronVar]

private def U (m : ℤ) := poly (kronVar m)

private lemma linear (m : ℤ) :
    U (m - 1) + U (m + 1) = poly laurKronT * U m := by
  unfold U
  by_cases hm : 2 ≤ m
  · let n := (m - 2).toNat
    have e : m = (n : ℤ) + 2 := by omega
    rw [show m - 1 = (n : ℤ) + 1 by omega, show m + 1 = (↑(n+2) : ℤ) + 1 by omega,
        show m = (↑(n+1) : ℤ) + 1 by omega, posIndex, posIndex, posIndex,
        show kronPos (n+2) = laurSub (laurMul laurKronT (kronPos (n+1))) (kronPos n)
          by rw [kronPos], sub, mul]
    ring
  · let n := (1 - m).toNat
    have e : m = 1 - (n : ℤ) := by omega
    rw [show m - 1 = 2 - (↑(n+2) : ℤ) by omega, show m + 1 = 2 - (n : ℤ) by omega,
        show m = 2 - (↑(n+1) : ℤ) by omega, negIndex, negIndex, negIndex,
        show kronNeg (n+2) = laurSub (laurMul laurKronT (kronNeg (n+1))) (kronNeg n)
          by rw [kronNeg], sub, mul]
    ring

private def det (m : ℤ) := U (m - 1) * U (m + 1) - U m * U m

private lemma detStep (m : ℤ) : det (m + 1) = det m := by
  have h := linear (m + 1)
  rw [add_sub_cancel_right] at h
  unfold det
  rw [add_sub_cancel_right]
  linear_combination U m * h - U (m + 1) * linear m

private lemma exchange (m : ℤ) :
    laurEq (laurMul (kronVar (m - 1)) (kronVar (m + 1)))
      (laurAdd (laurMul (kronVar m) (kronVar m)) laurOne) := by
  have hd : det m = det 1 := by
    refine m.inductionOn' 1 rfl (fun k _ ih => (detStep k).trans ih) ?_
    intro k _ ih
    rw [← detStep (k - 1), sub_add_cancel, ih]
  have hb : laurEq (laurMul (kronVar (1 - 1)) (kronVar (1 + 1)))
      (laurAdd (laurMul (kronVar 1) (kronVar 1)) laurOne) := by
    rw [← test]
    decide
  rw [interpret, laurAdd, append, mul, mul] at hb ⊢
  unfold det U at hd
  rw [hb] at hd
  linear_combination hd

private lemma growth (b : ℕ) (hb : 2 ≤ b) (w : ℕ → ℤ) (h0 : w 0 = 1) (h1 : w 1 = 1)
    (recw : ∀ k, w k * w (k+2) = w (k+1) ^ b + 1) (k : ℕ) :
    w (k+1) < w (k+2) ∧ (k : ℤ) + 1 ≤ w (k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hp : 1 ≤ w k ∧ w k ≤ w (k+1) ∧ (k : ℤ) + 1 ≤ w (k+1) := by
      cases k with
      | zero => simp [h0,h1]
      | succ n =>
        change 1 ≤ w (n+1) ∧ w (n+1) ≤ w (n+2) ∧ (↑(n+1) : ℤ) + 1 ≤ w (n+2)
        have hn := ih n (by omega)
        omega
    refine ⟨?_, hp.2.2⟩
    have hy : 1 ≤ w (k+1) := by omega
    have ht : w k * w (k+1) < w k * w (k+2) := by
      rw [recw]
      calc
        _ ≤ w (k+1) * w (k+1) := mul_le_mul_of_nonneg_right hp.2.1 (by omega)
        _ = w (k+1) ^ 2 := (sq _).symm
        _ ≤ w (k+1) ^ b := pow_le_pow_right₀ hy hb
        _ < _ := by omega
    exact lt_of_mul_lt_mul_left ht (by omega)

private lemma bounds (b : ℕ) (v : ℤ → ℤ) (hb : 2 ≤ b) (h1 : v 1 = 1) (h2 : v 2 = 1)
    (hr : ∀ m : ℤ, v (m - 1) * v (m + 1) = v m ^ b + 1) :
    (∀ k : ℕ, v (↑k + 2) < v (↑k + 3) ∧ (k : ℤ) + 1 ≤ v (↑k + 2)) ∧
    (∀ k : ℕ, v (1 - ↑k) < v (-↑k) ∧ (k : ℤ) + 1 ≤ v (1 - ↑k)) ∧
    (∀ m N : ℤ, v m = N → 1 - N ≤ m ∧ m ≤ N + 2) := by
  have f (k : ℕ) : v (↑k + 2) < v (↑k + 3) ∧ (k : ℤ) + 1 ≤ v (↑k + 2) := by
    have h := growth b hb (fun n => v (↑n + 1)) h1 h2 (by
      intro n
      rw [show (↑n : ℤ) + 1 = ↑(n+1) + 1 - (1 : ℤ) by omega,
          show (↑(n+2) : ℤ) + 1 = ↑(n+1) + 1 + (1 : ℤ) by omega]
      exact hr _) k
    rwa [show (↑(k+1) : ℤ) + 1 = ↑k + 2 by omega,
         show (↑(k+2) : ℤ) + 1 = ↑k + 3 by omega] at h
  have g (k : ℕ) : v (1 - ↑k) < v (-↑k) ∧ (k : ℤ) + 1 ≤ v (1 - ↑k) := by
    have h := growth b hb (fun n => v (2 - ↑n)) h2 h1 (by
      intro n
      rw [mul_comm, show 2 - (↑(n+2) : ℤ) = 2 - ↑(n+1) - 1 by omega,
          show 2 - (↑n : ℤ) = 2 - ↑(n+1) + 1 by omega]
      exact hr _) k
    rwa [show 2 - (↑(k+1) : ℤ) = 1 - ↑k by omega,
         show 2 - (↑(k+2) : ℤ) = -↑k by omega] at h
  refine ⟨f,g,?_⟩
  intro m N hm
  by_cases he : 2 ≤ m
  · have h := (f (m-2).toNat).2
    rw [show (↑(m-2).toNat : ℤ) + 2 = m by omega, hm] at h
    omega
  · have h := (g (1-m).toNat).2
    rw [show 1 - (↑(1-m).toNat : ℤ) = m by omega, hm] at h
    omega

private lemma kronDecision :
    (∀ i j : ℕ, i ≠ j → ¬ laurEq (kronVar (↑i + 2)) (kronVar (↑j + 2))) ∧
    (∀ L : Laur2, decideKronecker L = true ↔ ∃ m : ℤ, laurEq L (kronVar m)) := by
  let v (m : ℤ) := eval11 (kronVar m)
  have hr (m : ℤ) : v (m - 1) * v (m + 1) = v m ^ 2 + 1 := by
    have h := (interpret _ _).mp (exchange m)
    rw [laurAdd, append, mul, mul] at h
    have e := congrArg ev h
    simp only [map_add, map_mul, evalPoly] at e
    rw [sq]
    exact e
  have hb := bounds 2 v le_rfl (by rfl) (by rfl) hr
  constructor
  · have hs : StrictMono (fun k : ℕ => v (↑k + 2)) := by
      apply strictMono_nat_of_lt_succ
      intro k
      rw [show (↑(k+1) : ℤ) + 2 = ↑k + 3 by omega]
      exact (hb.1 k).1
    exact fun i j hij he => hij (hs.injective (evalEq _ _ he))
  · intro L
    simp only [decideKronecker, List.any_eq_true, List.mem_range, test]
    constructor
    · rintro ⟨k,_,h⟩
      exact ⟨_,h⟩
    · rintro ⟨m,hm⟩
      have h := hb.2.2 m (eval11 L) (evalEq _ _ hm).symm
      let N := (eval11 L).toNat
      refine ⟨(m + ↑N + 1).toNat, by omega, ?_⟩
      change laurEq L (kronVar (↑(m + ↑N + 1).toNat - ↑N - 1))
      rwa [show (↑(m + ↑N + 1).toNat : ℤ) - ↑N - 1 = m by omega]

end OMA.Sol

end

open OMA.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_271192.main :=
  ⟨mutation, fun L M => ⟨test L M, evalEq L M⟩, ⟨cycleLaw, cycleDecision⟩,
    ⟨exchange, kronDecision⟩, fun b v hb h1 h2 _ hr => bounds b v hb h1 h2 hr⟩
