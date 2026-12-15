import OMAStatements.S_mo_459834
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

open OMA.S_mo_459834

namespace Springer
variable {n : Nat}

private lemma sums (f : Fin n → Int) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

private lemma tangent (x Y : Mat n) :
    InSpringerTangent x Y ↔ IsStrictlyLower Y ∧
      ∀ i j : Fin n, j.val ≤ i.val → matMul x Y i j = matMul Y x i j := by
  simp [InSpringerTangent, funext_iff, springerDiff, projLowerWeak, matBracket,
    matZero, ite_eq_right_iff, sub_eq_zero]

private lemma assoc (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, sums, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma cyclic (A B : Mat n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul, sums]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private lemma dual (n : Nat) (x Y Z : Mat n)
    (_ : IsStrictlyUpper x) (_ : IsStrictlyLower Y) (hz : IsUpper Z) :
    matTrace (matMul Z (springerDiff x Y)) = matTrace (matMul (matBracket Z x) Y) := by
  have p : matTrace (matMul Z (springerDiff x Y)) =
      matTrace (matMul Z (matBracket x Y)) := by
    simp only [matTrace, matMul, sums, springerDiff, projLowerWeak]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split
    · rfl
    · rw [hz i j (by omega), zero_mul, zero_mul]
  have q : matTrace (matMul Z (matMul x Y)) - matTrace (matMul Z (matMul Y x)) =
      matTrace (matMul (matMul Z x) Y) - matTrace (matMul (matMul x Z) Y) := by
    rw [assoc Z x Y, ← assoc Z Y x, cyclic (matMul Z Y) x, assoc x Z Y]
  rw [p]
  simpa only [matTrace, matBracket, matMul, sums, mul_sub, sub_mul, Finset.sum_sub_distrib]
    using q

private lemma criterion (n : Nat) (x Y : Mat n)
    (hx : IsStrictlyUpper x) (hy : IsStrictlyLower Y) :
    InSpringerTangent x Y ↔
      ∀ Z : Mat n, IsUpper Z → matTrace (matMul (matBracket Z x) Y) = 0 := by
  constructor
  · intro h Z hz
    rw [← dual n x Y Z hx hy hz, h.2]
    simp [matTrace, matMul, matZero, sums]
  · intro h
    refine ⟨hy, ?_⟩
    funext i j
    by_cases hji : j.val ≤ i.val
    · have hz : IsUpper (elemMat j i) := by
        intro a b hab
        simp only [elemMat]
        split <;> first | rfl | omega
      have e := h _ hz
      rw [← dual n x Y _ hx hy hz] at e
      simpa [matTrace, matMul, sums, elemMat, ite_and, ite_mul, matZero] using e
    · simp [springerDiff, projLowerWeak, hji, matZero]

private lemma single (f : Fin n → Int) (a : Fin n) (h : ∀ i, i ≠ a → f i = 0) :
    sumFin n f = f a := by
  rw [sums]
  exact Fintype.sum_eq_single a h

private lemma vanish (f : Fin n → Int) (h : ∀ i, f i = 0) : sumFin n f = 0 := by
  rw [sums]
  exact Finset.sum_eq_zero fun i _ => h i

private lemma borel (n : Nat) (x y : Mat n)
    (hx : IsStrictlyUpper x) (h : IsBorelConjugate x y)
    (i : Fin n) (hi : i.val + 1 < n) :
    y i ⟨i.val + 1, hi⟩ = 0 ↔ x i ⟨i.val + 1, hi⟩ = 0 := by
  obtain ⟨b, c, hb, hc, inv, _, rfl⟩ := h
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hj : j.val = i.val + 1 := rfl
  have diag (a : Fin n) : b a a * c a a = 1 := by
    have e := congrFun (congrFun inv a) a
    unfold matMul at e
    rw [single _ a] at e
    · simpa [matId] using e
    · intro t ht
      by_cases l : t.val < a.val
      · rw [hb a t l, zero_mul]
      · rw [hc t a (by omega), mul_zero]
  have entry : matMul (matMul b x) c i j = b i i * x i j * c j j := by
    unfold matMul
    rw [single _ j, single _ i]
    · intro t ht
      by_cases l : t.val < i.val
      · rw [hb i t l, zero_mul]
      · rw [hx t j (by omega), mul_zero]
    · intro t ht
      by_cases l : j.val < t.val
      · rw [hc t j l, mul_zero]
      · apply mul_eq_zero_of_left
        apply vanish
        intro s
        by_cases m : s.val < i.val
        · rw [hb i s m, zero_mul]
        · rw [hx s t (by omega), mul_zero]
  have bi : b i i ≠ 0 := left_ne_zero_of_mul_eq_one (diag i)
  have cj : c j j ≠ 0 := right_ne_zero_of_mul_eq_one (diag j)
  change matMul (matMul b x) c i j = 0 ↔ x i j = 0
  rw [entry]
  simp [bi, cj]

private lemma nil (x : Mat n) (r : Fin n → Nat)
    (step : ∀ i j, x i j ≠ 0 → r i < r j)
    (m : Nat) (bound : ∀ i, r i < m) : matPow x m = matZero n := by
  have aux (d : Nat) (i j : Fin n) (h : r j < r i + d) : matPow x d i j = 0 := by
    induction d generalizing i with
    | zero =>
      have ne : i ≠ j := by rintro rfl; omega
      simp [matPow, matId, ne]
    | succ d ih =>
      rw [matPow]
      apply vanish
      intro t
      by_cases e : x i t = 0
      · rw [e, zero_mul]
      · have := step i t e
        rw [ih t (by omega), mul_zero]
  funext i j
  exact aux m i j (by have := bound j; omega)

private lemma strict (k : Fin (n - 1)) : IsStrictlyUpper (subregNilp n k) := by
  intro i j h
  unfold subregNilp
  split <;> first | rfl | omega

private lemma row (k : Fin (n - 1)) (Y : Mat n) (i t j : Fin n)
    (h : subregNilp n k i t = 1) : matMul (subregNilp n k) Y i j = Y t j := by
  unfold matMul
  rw [single _ t, h, one_mul]
  intro s ne
  apply mul_eq_zero_of_left
  unfold subregNilp at *
  split at h <;> split <;> first | rfl | omega

private lemma subNil (k : Fin (n - 1)) :
    matPow (subregNilp n k) (n - 1) = matZero n := by
  apply nil _ (fun i => if i.val ≤ k.val then i.val else i.val - 1)
  · intro i j h
    unfold subregNilp at h
    split at h <;> split_ifs <;> omega
  · intro i
    split <;> omega

private lemma subNonzero (k : Fin (n - 1)) :
    matPow (subregNilp n k) (n - 2) ≠ matZero n := by
  let p (a : Nat) (ha : a ≤ n - 2) : Fin n :=
    ⟨if k.val = 0 ∨ k.val < a then a + 1 else a, by split <;> omega⟩
  have edge (a : Nat) (h : a + 1 ≤ n - 2) :
      subregNilp n k (p a (by omega)) (p (a + 1) h) = 1 := by
    simp only [p, subregNilp]
    split_ifs <;> omega
  have path (m a : Nat) (h : a + m = n - 2) :
      matPow (subregNilp n k) m (p a (by omega)) (p (n - 2) le_rfl) = 1 := by
    induction m generalizing a with
    | zero =>
      have ha : a = n - 2 := by omega
      subst a
      simp [matPow, matId]
    | succ m ih =>
      rw [matPow, row k _ _ _ _ (edge a (by omega))]
      exact ih (a + 1) (by omega)
  intro e
  have f := path (n - 2) 0 (by omega)
  rw [e] at f
  simp [matZero] at f

private lemma support {x Y : Mat n} (hx : IsStrictlyUpper x)
    (hy : InSpringerTangent x Y) (skip : Nat)
    (step : ∀ i j : Fin n, j.val < i.val → i.val ≠ skip →
      ∃ a : Fin n, j.val ≤ a.val ∧ matMul x Y a j = Y i j ∧
        ∀ t, x t j ≠ 0 → a.val ≠ skip)
    (i j : Fin n) (hi : i.val ≠ skip) : Y i j = 0 := by
  obtain ⟨hl, he⟩ := (tangent _ _).mp hy
  by_cases le : i.val ≤ j.val
  · exact hl i j le
  obtain ⟨a, ha, e, ok⟩ := step i j (by omega) hi
  rw [← e, he a j ha]
  apply vanish
  intro t
  by_cases z : x t j = 0
  · rw [z, mul_zero]
  · have lt : t.val < j.val := by
      by_contra h
      exact z (hx t j (by omega))
    rw [support hx hy skip step a t (ok t z), zero_mul]
termination_by j.val

private lemma regular (n : Nat) :
    IsStrictlyUpper (regularNilp n) ∧ matPow (regularNilp n) n = matZero n ∧
    ∀ Y : Mat n, InSpringerTangent (regularNilp n) Y → Y = matZero n := by
  have hx : IsStrictlyUpper (regularNilp n) := by
    intro i j h
    unfold regularNilp
    split <;> first | rfl | omega
  refine ⟨hx, nil _ Fin.val ?_ n (fun i => i.isLt), ?_⟩
  · intro i j h
    unfold regularNilp at h
    split at h <;> omega
  · intro Y hy
    funext r c
    refine support hx hy n ?_ r c (by omega)
    intro i j lt _
    let a : Fin n := ⟨i.val - 1, by omega⟩
    have ha : a.val + 1 = i.val := by dsimp [a]; omega
    refine ⟨a, by omega, ?_, fun _ _ => by omega⟩
    unfold matMul
    rw [single _ i]
    · simp [regularNilp, ha]
    · intro t ht
      simp [regularNilp, ha, show i.val ≠ t.val by omega]

private lemma offRow (k : Fin (n - 1)) {Y : Mat n}
    (hy : InSpringerTangent (subregNilp n k) Y) (i j : Fin n)
    (hne : i.val ≠ k.val + 1) : Y i j = 0 := by
  refine support (strict k) hy (k.val + 1) ?_ i j hne
  intro r c lt hr
  by_cases jump : r.val = k.val + 2 ∧ c.val ≤ k.val ∧ 0 < k.val
  · let a : Fin n := ⟨k.val, by omega⟩
    have ha : a.val = k.val := rfl
    refine ⟨a, by omega, row k Y a r c ?_, fun _ _ => by omega⟩
    unfold subregNilp
    split <;> first | rfl | omega
  · let a : Fin n := ⟨r.val - 1, by omega⟩
    have ha : a.val + 1 = r.val := by dsimp [a]; omega
    refine ⟨a, by omega, row k Y a r c ?_, ?_⟩
    · unfold subregNilp
      split <;> first | rfl | omega
    · intro t ht
      unfold subregNilp at ht
      split at ht <;> omega

private lemma hook (k : Fin (n - 1)) (Y : Mat n) :
    InSpringerTangent (subregNilp n k) Y ↔
      ∃ c : Int, Y = matSmul c (elemMat ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩) := by
  let a : Fin n := ⟨k.val + 1, by omega⟩
  let b : Fin n := ⟨k.val, by omega⟩
  have ha : a.val = k.val + 1 := rfl
  have hb : b.val = k.val := rfl
  change _ ↔ ∃ c : Int, Y = matSmul c (elemMat a b)
  constructor
  · intro hy
    refine ⟨Y a b, ?_⟩
    funext i j
    by_cases ia : i = a
    · subst i
      by_cases jb : j = b
      · subst j
        simp [matSmul, elemMat]
      simp only [matSmul, elemMat, jb, and_false, if_false, mul_zero]
      by_cases le : a.val ≤ j.val
      · exact hy.1 a j le
      let d : Fin n := ⟨j.val + 1, by omega⟩
      have hd : d.val = j.val + 1 := rfl
      have e := ((tangent _ _).mp hy).2 a d (by omega)
      have z : matMul (subregNilp n k) Y a d = 0 := by
        apply vanish
        intro t
        by_cases ht : t.val = k.val + 1
        · rw [strict k a t (by omega), zero_mul]
        · rw [offRow k hy t d ht, mul_zero]
      rw [z] at e
      unfold matMul at e
      rw [single _ j] at e
      · have h : subregNilp n k j d = 1 := by
          unfold subregNilp
          split <;> first | rfl | omega
        rwa [h, mul_one, eq_comm] at e
      · intro t ht
        apply mul_eq_zero_of_right
        unfold subregNilp
        split <;> first | rfl | omega
    · simp [matSmul, elemMat, ia, offRow k hy i j (by omega)]
  · rintro ⟨c, rfl⟩
    rw [tangent]
    constructor
    · intro i j h
      unfold matSmul elemMat
      rw [if_neg (by omega), mul_zero]
    · intro i j h
      trans 0
      · apply vanish
        intro t
        by_cases ht : t = a
        · subst t
          apply mul_eq_zero_of_left
          unfold subregNilp
          split <;> first | rfl | omega
        · simp [matSmul, elemMat, ht]
      · symm
        apply vanish
        intro t
        by_cases hit : i = a ∧ t = b
        · apply mul_eq_zero_of_right
          unfold subregNilp
          split <;> first | rfl | omega
        · simp [matSmul, elemMat, hit]

private lemma separate (k l : Fin (n - 1)) (h : k ≠ l) :
    ¬ IsBorelConjugate (subregNilp n k) (subregNilp n l) := by
  intro hc
  have e := borel n _ _ (strict k) hc ⟨k.val, by omega⟩ (by simp; omega)
  simp [subregNilp, show k.val ≠ l.val from fun he => h (Fin.ext he)] at e

private lemma all4 (P : Fin 4 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h _, h _, h _, h _⟩, ?_⟩
  rintro ⟨a,b,c,d⟩ ⟨i,hi⟩
  match i, hi with
  | 0, _ => exact a
  | 1, _ => exact b
  | 2, _ => exact c
  | 3, _ => exact d

private lemma sum4 (f : Fin 4 → Int) : sumFin 4 f = f 0 + f 1 + f 2 + f 3 := by
  rw [sums, Fin.sum_univ_four]

set_option maxHeartbeats 800000 in
private lemma small :
    (∀ Y : Mat 4, InSpringerTangent twoRowC1 Y ↔
      ∃ a b : Int, Y = matAdd (matSmul a (elemMat 2 1))
        (matSmul b (matAdd (elemMat 2 0) (elemMat 3 1)))) ∧
    (∀ Y : Mat 4, InSpringerTangent twoRowC2 Y ↔
      ∃ a b : Int, Y = matAdd (matSmul a (elemMat 1 0)) (matSmul b (elemMat 3 2))) ∧
    (∀ Y : Mat 4, InSpringerTangent twoRowSing Y ↔
      ∃ a b c : Int, Y = matAdd
        (matAdd (matSmul a (elemMat 1 0)) (matSmul b (elemMat 2 1)))
        (matSmul c (elemMat 3 2))) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro Y
    simp only [tangent, IsStrictlyLower, funext_iff, all4]
    simp [matMul, sum4, twoRowC1, twoRowC2, twoRowSing, matAdd, matSmul, elemMat]
    grind

end Springer

open Springer

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_459834.main := by
  refine ⟨dual, criterion, borel, ?_, regular, ?_, ?_⟩
  · intro n Y hy
    rw [tangent]
    refine ⟨hy, ?_⟩
    intro i j _
    simp [matMul, matZero, sums]
  · intro n _
    exact ⟨fun k => ⟨strict k, subNil k, subNonzero k, hook k⟩, separate⟩
  · have hc : IsStrictlyUpper twoRowC1 := by
      simp only [IsStrictlyUpper, all4]
      decide
    refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, small⟩
    case refine_9 =>
      intro h
      have e := (borel 4 _ _ hc h 0 (by decide)).mp (by rfl)
      exact absurd e (by decide)
    all_goals
      simp only [IsStrictlyUpper, Ne, funext_iff, all4]
      decide
