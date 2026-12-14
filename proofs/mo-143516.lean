import OMAStatements.S_mo_143516

open OMA.S_mo_143516 Finset
namespace CutProof
variable {n : ℕ} {V : Type} [Fintype V]

def diff (x y : Bool) : ℕ := if x ≠ y then 1 else 0

lemma sizes (s : V → Bool) :
    sideSize s true + sideSize s false = Fintype.card V := by
  unfold sideSize
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : V, 1 := by
      apply sum_congr rfl
      intro i _
      cases s i <;> decide
    _ = _ := by simp

lemma cross (s t : V → Bool) :
    (∑ i, ∑ j, diff (s i) (t j)) =
      sideSize s true * sideSize t false + sideSize s false * sideSize t true := by
  unfold sideSize
  rw [sum_mul, sum_mul]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases s i <;> cases t j <;> decide

abbrev row (s : Vertex n → Bool) (i : Fin n) (b : Bool) :=
  fun x : Fin (blockSize n) => s (i,b,x)

def localCut (s : Vertex n → Bool) (i : Fin n) :=
  ∑ x, ∑ y, diff (row s i true x) (row s i false y)

def holes (s : Vertex n → Bool) (u v : Vertex n) :=
  if v.1 = u.1 then
    if v.2.1 = !u.2.1 then diff (s u) (s v) else 0
  else 0

def marks (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) (u v : Vertex n) :=
  if u.2.2 = marker n then
    if v.2.1 = u.2.1 then
      if v.2.2 = marker n then
        if A u.1 v.1 = true ∧ s u ≠ s v then 1 else 0
      else 0
    else 0
  else 0

abbrev pick (s : Vertex n → Bool) (b : Bool) := fun i : Fin n => s (i,b,marker n)

lemma holeSum (s : Vertex n → Bool) :
    (∑ u, ∑ v, holes s u v) = 2 * ∑ i, localCut s i := by
  simp only [Fintype.sum_prod_type, holes, ← ite_sum_zero, sum_ite_eq',
    mem_univ, if_true, Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, if_false, zero_add, add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold localCut row
  rw [two_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact if_congr ne_comm rfl rfl

lemma markSum (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) :
    (∑ u, ∑ v, marks A s u v) =
    doubleCut A (pick s true) + doubleCut A (pick s false) := by
  simp only [Fintype.sum_prod_type, marks, ← ite_sum_zero, sum_ite_eq',
    mem_univ, if_true, Fintype.sum_bool, doubleCut, pick, sum_add_distrib]

lemma valid (A : Fin n → Fin n → Bool) (h : Valid A) : Valid (reduceGraph A) := by
  constructor
  · intro u v
    unfold reduceGraph projection
    simp only [eq_comm (a := v) (b := u), ne_comm (a := v.2.1), ne_comm (a := v.1),
      and_comm (a := v.2.2 = marker n)]
    split_ifs <;> simp [h.1 u.1 v.1]
  · intro u
    simp [reduceGraph, projection]

lemma count (A : Fin n → Fin n → Bool) (s : Vertex n → Bool) :
    doubleCut (reduceGraph A) s + 2 * (∑ i, localCut s i) +
      (doubleCut A (pick s true) + doubleCut A (pick s false)) =
      2 * (sideSize s true * sideSize s false) := by
  rw [← holeSum, ← markSum, two_mul, mul_comm (sideSize s true) (sideSize s false)]
  have e := cross s s
  rw [mul_comm (sideSize s true) (sideSize s false)] at e
  rw [← e]
  unfold doubleCut
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases hs : s u = s v
  · simp [hs, holes, marks, diff]
  have huv : u ≠ v := fun h => hs (congrArg s h)
  simp only [reduceGraph, projection, if_neg huv, holes, marks, diff, hs, ne_eq]
  cases hu : u.2.1 <;> cases hv : v.2.1 <;>
    simp [hs, eq_comm (a := v.1) (b := u.1)] <;>
    split_ifs <;> simp_all <;> grind

def mass (s : Vertex n → Bool) (i : Fin n) (b : Bool) :=
  sideSize (row s i true) b + sideSize (row s i false) b

lemma total (s : Vertex n → Bool) (b : Bool) :
    sideSize s b = ∑ i, mass s i b := by
  simp only [sideSize, Fintype.sum_prod_type, Fintype.sum_bool, mass, row]

lemma localBound (s : Vertex n → Bool) (i : Fin n) (b : Bool) :
    localCut s i ≤ mass s i b * blockSize n := by
  unfold localCut mass
  rw [cross]
  have x := sizes (row s i true)
  have y := sizes (row s i false)
  rw [Fintype.card_fin] at x y
  cases b <;> rw [add_mul] <;>
    nlinarith

lemma globalBound (s : Vertex n → Bool) (b : Bool) :
    (∑ i, localCut s i) ≤ sideSize s b * blockSize n := by
  rw [total, sum_mul]
  exact sum_le_sum fun i _ => localBound s i b

lemma cutBound (A : Fin n → Fin n → Bool) (s : Fin n → Bool) :
    doubleCut A s ≤ n ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      split <;> simp
    _ = _ := by simp [sq]

lemma balance {x y m h : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ht : x + y = 2 * n * m) (hm : m = 2 * n ^ 2 + 2)
    (h₁ : h ≤ x * m) (h₂ : h ≤ y * m)
    (hg : x * y ≤ n * (h + n ^ 2)) : x = n * m ∧ y = n * m := by
  have hn : 0 < n := by by_contra! e; simp [show n = 0 by omega] at ht; omega
  have aux (a b : ℕ) (ha : 0 < a) (hab : a + b = 2 * n * m)
      (hh : h ≤ a * m) (hp : a * b ≤ n * (h + n ^ 2)) : n * m ≤ a := by
    by_contra! he
    have big : n * n ^ 2 + 1 < n * m := by rw [hm]; nlinarith
    nlinarith only [big, hp, Nat.mul_le_mul_left n hh, congrArg (a * ·) hab,
      Nat.mul_le_mul_left (a - 1) (show a + 1 ≤ n * m by omega),
      congrArg (· * (a + 1)) (Nat.sub_add_cancel ha),
      congrArg (· * (n * m)) (Nat.sub_add_cancel ha)]
  have l := aux x y hx ht h₁ hg
  have r := aux y x hy (by omega) h₂ (by rwa [mul_comm])
  constructor <;> nlinarith only [ht, l, r]

lemma scale {m x y d h c k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (e : d + 2 * h + c = 2 * (x * y))
    (p : ((n * m : ℕ) : ℤ) ^ 2 * d ≤
      2 * (((n * m : ℕ) : ℤ) ^ 2 - (n : ℤ) * m ^ 2 - 2 * k) * y * x) :
    2 * (x * y) ≤ n * (2 * h + c) := by
  have ee : (d : ℤ) + 2 * h + c = 2 * (x * y : ℤ) := by exact_mod_cast e
  push_cast at p
  have pos : 0 < (n : ℤ) * m ^ 2 := by positivity
  have q : 2 * ((x : ℤ) * y) ≤ n * (2 * (h : ℤ) + c) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [p, congrArg (fun z : ℤ => ((n : ℤ) * m) ^ 2 * z) ee,
      show 0 ≤ (k : ℤ) * y * x by positivity]
  exact_mod_cast q

lemma balancedTest {m d h c k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (e : d + 2 * h + c = 2 * (n * m * (n * m))) :
    (((n * m : ℕ) : ℤ) ^ 2 * d ≤
      2 * (((n * m : ℕ) : ℤ) ^ 2 - (n : ℤ) * m ^ 2 - 2 * k) * (↑(n * m : ℕ)) * (↑(n * m : ℕ))) ↔
      2 * (n * m ^ 2) + 4 * k ≤ 2 * h + c := by
  have ee : (d : ℤ) + 2 * h + c = 2 * (n * m * (n * m) : ℤ) := by exact_mod_cast e
  push_cast
  rw [mul_assoc (2 * _), ← sq, mul_comm _ (((n : ℤ) * m) ^ 2),
    mul_le_mul_iff_right₀ (by positivity : 0 < ((n : ℤ) * m) ^ 2)]
  have eq : (2 * (n * m ^ 2) + 4 * k ≤ 2 * h + c) ↔
      2 * ((n : ℤ) * m ^ 2) + 4 * k ≤ 2 * (h : ℤ) + c := by norm_cast
  rw [eq]
  constructor <;> intro z <;> linarith

def liftSide (t : Fin n → Bool) (u : Vertex n) :=
  if u.2.1 then t u.1 else !t u.1

lemma liftSize (t : Fin n → Bool) (b : Bool) :
    sideSize (liftSide t) b = n * blockSize n := by
  rw [total]
  calc
    _ = ∑ _ : Fin n, blockSize n := by
      apply sum_congr rfl
      intro i _
      unfold mass sideSize row liftSide
      cases ht : t i <;> cases b <;> simp [ht]
    _ = _ := by simp

lemma liftHoles (t : Fin n → Bool) :
    (∑ i, localCut (liftSide t) i) = n * blockSize n ^ 2 := by
  calc
    _ = ∑ _ : Fin n, blockSize n ^ 2 := by
      apply sum_congr rfl
      intro i _
      unfold localCut row liftSide
      cases t i <;> simp [diff, sq]
    _ = _ := by simp

lemma flip (A : Fin n → Fin n → Bool) (t : Fin n → Bool) :
    doubleCut A (pick (liftSide t) false) = doubleCut A t := by
  simp [doubleCut, pick, liftSide]

end CutProof
open CutProof

theorem OMA.solution : type_of% @OMA.S_mo_143516.main := by
  intro n hn
  have hm : 0 < blockSize n := by unfold blockSize; positivity
  have hc : Fintype.card (Vertex n) = 2 * n * blockSize n := by
    simp [Vertex]
    ring
  refine ⟨hc, by unfold denominator; positivity, ?_⟩
  intro A hA k
  refine ⟨valid A hA, ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨liftSide t, by rw [liftSize]; positivity, by rw [liftSize]; positivity, ?_⟩
    have e := CutProof.count A (liftSide t)
    rw [liftSize, liftSize, liftHoles, CutProof.flip] at e
    rw [liftSize, liftSize]
    unfold numerator denominator
    rw [Nat.cast_pow]
    apply (balancedTest (k := k) hn hm e).mpr
    change 2 * (n * blockSize n ^ 2) + 4 * k ≤
      2 * (n * blockSize n ^ 2) + (doubleCut A t + doubleCut A t)
    omega
  · rintro ⟨s, hf, ht, p⟩
    have e := CutProof.count A s
    unfold numerator denominator at p
    rw [Nat.cast_pow] at p
    have g := scale hn hm e p
    have tot := sizes s
    rw [hc] at tot
    have cb := Nat.add_le_add (cutBound A (pick s true)) (cutBound A (pick s false))
    have gap : sideSize s true * sideSize s false ≤
        n * ((∑ i, localCut s i) + n ^ 2) := by
      linarith only [g, Nat.mul_le_mul_left n cb]
    obtain ⟨tx, fy⟩ := balance ht hf tot rfl (globalBound s true) (globalBound s false) gap
    rw [tx, fy] at e p
    have q := (balancedTest hn hm e).mp p
    have ub := globalBound s true
    rw [tx, mul_assoc, ← sq] at ub
    by_cases h : 2 * k ≤ doubleCut A (pick s true)
    · exact ⟨_, h⟩
    · exact ⟨pick s false, by omega⟩
