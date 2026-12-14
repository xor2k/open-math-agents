import OMAStatements.S_mo_154313
import Mathlib

open OMA.S_mo_154313
namespace Quantum
noncomputable section
open Finset

abbrev R := AddMonoidAlgebra ℤ ℤ

def L (p : LaurentZ) : R :=
  .ofCoeff (Finsupp.ofSupportFinite p.coeff (by
    obtain ⟨N,h⟩ := p.hasBound
    exact (Set.finite_Icc (-(N : ℤ)) N).subset fun i hi => by
      change p.coeff i ≠ 0 at hi
      have := mt (h i) hi
      exact ⟨by omega, by omega⟩))

lemma inj : Function.Injective L := by
  intro p q h
  have e : p.coeff = q.coeff := funext fun i =>
    congrArg (fun r : R => r.coeff i) h
  cases p
  cases q
  congr

def V (d : ℤ) : R := AddMonoidAlgebra.single d 1

@[simp] lemma lv (d) : L (vPow d) = V d := by
  ext i
  change (if i = d then (1 : ℤ) else 0) = (V d).coeff i
  simp [V, Finsupp.single_apply, eq_comm]

@[simp] lemma vv (a b) : V a * V b = V (a+b) := by
  unfold V
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

@[simp] lemma v0 : V 0 = 1 := rfl
@[simp] lemma lo : L laurentOne = 1 := lv 0
@[simp] lemma lz : L laurentZero = 0 := by ext; rfl
@[simp] lemma la (p q) : L (laurentAdd p q) = L p + L q := by ext; rfl

lemma fs (N : ℕ) (f : ℤ → ℤ) :
    finSumInt N f = ∑ i ∈ Icc (-(N : ℤ)) N, f i := by
  induction N with
  | zero => simp [finSumInt]
  | succ n ih =>
    have e : Icc (-((n.succ : ℕ) : ℤ)) (n.succ : ℤ) =
        insert (-(n.succ : ℤ)) (insert (n.succ : ℤ) (Icc (-(n : ℤ)) n)) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [finSumInt, ih, e, sum_insert (by simp; omega), sum_insert (by simp)]
    ring

lemma lm (p q) : L (laurentMul p q) = L p * L q := by
  ext k
  rw [AddMonoidAlgebra.coeff_mul]
  change finSumInt _ _ = _
  rw [fs]
  let N := Classical.choose p.hasBound
  have hs : (L p).coeff.support ⊆ Icc (-(N : ℤ)) N := by
    intro i hi
    have h : p.coeff i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hh : ¬ i.natAbs > N := mt (Classical.choose_spec p.hasBound i) h
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp)]
  apply sum_congr rfl
  intro i _
  rw [Finsupp.sum_eq_single (k-i)]
  · simp only [add_sub_cancel, if_true]
    rfl
  · intro j _ hj
    rw [if_neg (by omega)]
  · simp

@[simp] lemma shift (d p k) :
    (laurentMul (vPow d) p).coeff k = p.coeff (k-d) := by
  change (L (laurentMul (vPow d) p)).coeff k = _
  rw [lm, lv, V, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), Finsupp.sum_eq_single (k-d)]
  · simp only [add_sub_cancel, if_true, one_mul]
    rfl
  · intro j _ hj
    rw [if_neg (by omega)]
  · simp

abbrev I (n) := L (qInt n)
abbrev F (n) := L (qFact n)
abbrev B (m n) := L (qBinom m n)

lemma iz : I 0 = 0 := lz

lemma isuc (n) : I (n+1) = V n + V (-1) * I n := by
  simp only [I, qInt, la, lm, lv, Int.ofNat_eq_coe]

lemma splitI (m n : ℕ) : I (m+n) = V n * I m + V (-(m : ℤ)) * I n := by
  induction m with
  | zero => simp [iz]
  | succ m ih =>
    rw [Nat.succ_add, isuc, ih, isuc m, Nat.cast_add, Nat.cast_succ,
      neg_add, ← vv, ← vv]
    ring

lemma inz (n) : I (n+1) ≠ 0 := by
  have pos : ∀ m k, (qInt m).coeff k ≥ 0 := by
    intro m
    induction m with
    | zero => intro k; exact le_rfl
    | succ m ih =>
      intro k
      simp only [qInt, laurentAdd, shift]
      exact add_nonneg (by simp [vPow]; split <;> simp) (ih _)
  intro h
  have e : (qInt (n+1)).coeff n = 0 := congrArg (fun r : R => r.coeff n) h
  simp only [qInt, laurentAdd, shift] at e
  simp only [vPow, Int.ofNat_eq_coe, if_pos rfl] at e
  have := pos n ((n : ℤ) - -1)
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (by decide : (0 : ℤ) < 1) this)) e

lemma fz : F 0 = 1 := lo
lemma fsuc (n) : F (n+1) = I (n+1) * F n := lm _ _

lemma fnz (n) : F n ≠ 0 := by
  induction n with
  | zero => rw [fz]; exact one_ne_zero
  | succ n ih => rw [fsuc]; exact mul_ne_zero (inz n) ih

lemma bz (n) : B 0 n = 1 := by simp [B, qBinom]
lemma bzr (m) : B m 0 = 1 := by cases m <;> simp [B, qBinom]

lemma bs (m n) : B (m+1) (n+1) =
    V (↑(n+1 : ℕ)) * B m (n+1) + V (-↑(m+1 : ℕ)) * B (m+1) n := by
  simp only [B, qBinom, la, lm, lv]

lemma fact (m n) : B m n * (F m * F n) = F (m+n) := by
  induction m generalizing n with
  | zero => simp [bz, fz]
  | succ m ih =>
    induction n with
    | zero => simp [bzr, fz]
    | succ n jh =>
      rw [bs]
      calc
        _ = V (↑(n+1 : ℕ)) * I (m+1) * (B m (n+1) * (F m * F (n+1))) +
            V (-↑(m+1 : ℕ)) * I (n+1) * (B (m+1) n * (F (m+1) * F n)) := by
              rw [fsuc m, fsuc n]
              ring
        _ = _ := by
          rw [ih, jh, show m+1+n = m+(n+1) by omega, ← add_mul, ← splitI,
            show m+1+(n+1) = (m+(n+1))+1 by omega, fsuc (m+(n+1))]

lemma symmB (m n) : B m n = B n m := by
  apply mul_right_cancel₀ (mul_ne_zero (fnz m) (fnz n))
  rw [fact, mul_comm (F m), fact, Nat.add_comm]

lemma coc (m n k) : B (m+n) k * B m n = B m (n+k) * B n k := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (fnz m) (fnz n)) (fnz k))
  rw [mul_assoc, ← mul_assoc (B m n), fact, fact,
    mul_assoc (F m), mul_assoc, mul_left_comm (B n k), fact, fact, Nat.add_assoc]

lemma multBound (p q : LaurentZ) (k : ℤ) (N : ℕ)
    (h : ∀ i : ℤ, i.natAbs > N → p.coeff i = 0) :
    (laurentMul p q).coeff k = finSumInt N (fun i => p.coeff i * q.coeff (k-i)) := by
  let M := Classical.choose p.hasBound
  have aux (n : ℕ) (hn : ∀ i : ℤ, i.natAbs > n → p.coeff i = 0) (hn' : n ≤ M+N) :
      finSumInt n (fun i => p.coeff i * q.coeff (k-i)) =
      finSumInt (M+N) (fun i => p.coeff i * q.coeff (k-i)) := by
    rw [fs, fs]
    apply sum_subset
    · intro i
      simp only [mem_Icc]
      omega
    · intro i _ hi
      simp only [mem_Icc] at hi
      rw [hn i (by omega), zero_mul]
  exact (aux M (Classical.choose_spec p.hasBound) (by omega)).trans (aux N h (by omega)).symm

lemma bm (p q) : lBar (laurentMul p q) = laurentMul (lBar p) (lBar q) := by
  obtain ⟨N,h⟩ := p.hasBound
  have aux (n) (f : ℤ → ℤ) : finSumInt n f = finSumInt n (fun i => f (-i)) := by
    induction n with
    | zero => simp [finSumInt]
    | succ n ih => rw [finSumInt, finSumInt, ih, neg_neg]; ring
  apply inj
  ext k
  change (laurentMul p q).coeff (-k) = (laurentMul (lBar p) (lBar q)).coeff k
  rw [multBound p q _ N h, aux, multBound _ _ _ N (fun i hi => h (-i) (by omega))]
  simp [lBar, sub_eq_add_neg, add_comm]

lemma bv (d) : lBar (vPow d) = vPow (-d) := by
  apply inj
  ext k
  change (if -k = d then (1 : ℤ) else 0) = if k = -d then 1 else 0
  simp [neg_eq_iff_eq_neg]

lemma barB (m n) : lBar (qBinom m n) = qBinom m n := by
  suffices ∀ i j, lBar (qBinom i j) = qBinom j i from
    (this m n).trans (inj (symmB n m))
  have o : lBar laurentOne = laurentOne := by simp [laurentOne, bv]
  have a (p q) : lBar (laurentAdd p q) = laurentAdd (lBar p) (lBar q) := rfl
  intro i
  induction i with
  | zero => intro j; cases j <;> simp [qBinom, o]
  | succ i ih =>
    intro j
    induction j with
    | zero => simp [qBinom, o]
    | succ j jh =>
      rw [qBinom, qBinom, a, bm, bm, bv, bv, neg_neg, ih, jh]
      apply inj
      rw [la, la, add_comm]

def C (x : UPlusInt) (n : ℕ) := L (x.coeff n)

lemma extU {x y} (h : ∀ n, C x n = C y n) : x = y := by
  have e : x.coeff = y.coeff := funext fun n => inj (h n)
  cases x
  cases y
  congr

@[simp] lemma ca (x y n) : C (uAdd x y) n = C x n + C y n := la _ _
@[simp] lemma cs (p x n) : C (uSmul p x) n = L p * C x n := lm _ _
@[simp] lemma cd (m n) : C (divPow m) n = if n = m then 1 else 0 := by
  simp [C, divPow, apply_ite L]

lemma fl (n f) : L (finSumLaurent n f) = ∑ i ∈ range (n+1), L (f i) := by
  induction n with
  | zero => simp [finSumLaurent]
  | succ n ih => rw [finSumLaurent, la, ih, sum_range_succ _ (n+1)]

lemma cm (x y k) : C (uMul x y) k =
    ∑ p ∈ antidiagonal k, B p.1 p.2 * (C x p.1 * C y p.2) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [C, uMul, fl, lm, B]

lemma assocU (x y z) : uMul (uMul x y) z = uMul x (uMul y z) := by
  apply extU
  intro k
  simp only [cm, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_nbij'
    (fun p => ⟨(p.2.1, p.2.2 + p.1.2), (p.2.2, p.1.2)⟩)
    (fun p => ⟨(p.1.1 + p.2.1, p.2.2), (p.1.1, p.2.1)⟩)
  · simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
    intro p hp
    exact ⟨by omega, trivial⟩
  · simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
    intro p hp
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨a,b⟩,⟨i,j⟩⟩ h
    simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp [h.2]
  · rintro ⟨⟨a,b⟩,⟨i,j⟩⟩ h
    simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp [h.2]
  · rintro ⟨⟨a,b⟩,⟨i,j⟩⟩ h
    simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    dsimp
    rw [← h.2, mul_assoc (B i j), ← mul_assoc, coc]
    ring

lemma commU (x y) : uMul x y = uMul y x := by
  apply extU
  intro k
  rw [cm, cm]
  apply sum_nbij' Prod.swap Prod.swap
  · simp [Finset.HasAntidiagonal.mem_antidiagonal, Nat.add_comm]
  · simp [Finset.HasAntidiagonal.mem_antidiagonal, Nat.add_comm]
  · simp
  · simp
  · intro p _
    dsimp
    rw [symmB, mul_comm (C x _)]

lemma singleU (m y k) : C (uMul (divPow m) y) k =
    if m ≤ k then B m (k-m) * C y (k-m) else 0 := by
  rw [cm, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [cd, ite_mul, mul_ite, Nat.lt_succ_iff]

lemma dp (m n) : uMul (divPow m) (divPow n) = uSmul (qBinom m n) (divPow (m+n)) := by
  apply extU
  intro k
  rw [singleU, cs, cd, cd]
  by_cases h : k = m+n
  · subst k
    simp [B]
  · split_ifs <;> first | omega | simp_all <;> omega

lemma powE (n) : genEPow n = uSmul (qFact n) (divPow n) := by
  induction n with
  | zero =>
    apply extU
    intro k
    rw [genEPow, cs, show L (qFact 0) = 1 from fz, one_mul]
    rfl
  | succ n ih =>
    have e : B 1 n = I (n+1) := by
      apply mul_right_cancel₀ (fnz n)
      have h := fact 1 n
      have h1 : F 1 = 1 := by rw [fsuc, isuc, iz, fz]; simp
      rw [h1, one_mul, Nat.add_comm, fsuc] at h
      exact h
    rw [genEPow, ih, genE]
    apply extU
    intro k
    rw [singleU, cs, cd, cs, cd]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.succ.injEq, Nat.succ_le_succ_iff, Nat.zero_le,
        if_true]
      change _ = F (n+1) * _
      rw [fsuc]
      split
      · subst k; rw [e, mul_assoc]
      · simp

lemma barD (n) : uBar (divPow n) = divPow n := by
  apply extU
  intro k
  have z : lBar laurentZero = laurentZero := rfl
  simp [C, uBar, divPow, apply_ite lBar, z, laurentOne, bv]

lemma barU (x y) : uBar (uMul x y) = uMul (uBar x) (uBar y) := by
  have h (k f) : lBar (finSumLaurent k f) = finSumLaurent k (fun i => lBar (f i)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [finSumLaurent, finSumLaurent]
      exact congrArg (fun p => laurentAdd p (lBar (f (k+1)))) ih
  apply extU
  intro k
  simp only [C, uBar, uMul, h, bm, barB]

lemma cell (m n w) (h : w ∈ schubertCells m n) :
    countFalse w = n ∧ cellDim w ≤ m*n := by
  induction m generalizing n w with
  | zero =>
    induction n generalizing w with
    | zero => simp [schubertCells] at h; subst w; simp [countFalse, cellDim]
    | succ n ih =>
      rw [schubertCells, List.mem_map] at h
      obtain ⟨u,hu,rfl⟩ := h
      simpa only [countFalse, cellDim, Nat.zero_mul, Nat.succ.injEq] using ih u hu
  | succ m ih =>
    induction n generalizing w with
    | zero =>
      rw [schubertCells, List.mem_map] at h
      obtain ⟨u,hu,rfl⟩ := h
      obtain ⟨a,b⟩ := ih 0 u hu
      simp [countFalse, cellDim, a, b, Nat.mul_zero] at *
      omega
    | succ n jh =>
      rw [schubertCells, List.mem_append, List.mem_map, List.mem_map] at h
      rcases h with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
      · obtain ⟨a,b⟩ := ih _ u hu
        rw [countFalse, cellDim, Nat.succ_mul]
        omega
      · obtain ⟨a,b⟩ := jh u hu
        rw [countFalse, cellDim, Nat.mul_succ]
        omega

def wt (m n : ℕ) (w : List Bool) : ℤ := 2 * (cellDim w : ℤ) - m*n

def S (l : List (List Bool)) (f : List Bool → ℤ) : R :=
  L (sumLaurentList (l.map fun w => vPow (f w)))

lemma app (l r f) : S (l ++ r) f = S l f + S r f := by
  induction l with
  | nil => simp [S, sumLaurentList]
  | cons w l ih =>
    simp only [S, List.cons_append, List.map_cons, sumLaurentList, la] at *
    rw [ih, add_assoc]

lemma pref (b : Bool) (m n : ℕ) (f : List Bool → ℤ) (d : ℤ)
    (h : ∀ w ∈ schubertCells m n, f (b :: w) = d + wt m n w) :
    S ((schubertCells m n).map (b :: ·)) f = V d * S (schubertCells m n) (wt m n) := by
  generalize schubertCells m n = l at *
  induction l with
  | nil => simp [S, sumLaurentList]
  | cons w l ih =>
    have e := h w (by simp)
    specialize ih (fun u hu => h u (by simp [hu]))
    simp only [S, List.map_cons, sumLaurentList, la, lv] at ih ⊢
    rw [ih, mul_add, vv, e]

lemma geo (m n) : grassmannPoincare m n = qBinom m n := by
  apply inj
  have g (i j) : L (grassmannPoincare i j) = S (schubertCells i j) (wt i j) := by
    simp [grassmannPoincare, S, wt]
  rw [g]
  change _ = B m n
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simp [schubertCells, S, wt, cellDim, sumLaurentList, bz]
    | succ n ih =>
      rw [schubertCells, pref false 0 n _ 0, ih, bz, bz, v0, one_mul]
      intro w _
      simp [wt, cellDim]
  | succ m ih =>
    induction n with
    | zero =>
      rw [schubertCells, pref true m 0 _ 0, ih, bzr, bzr, v0, one_mul]
      intro w hw
      simp [wt, cellDim, (cell m 0 w hw).1]
    | succ n jh =>
      rw [schubertCells, app, pref true m (n+1) _ (↑(n+1 : ℕ)),
        pref false (m+1) n _ (-↑(m+1 : ℕ)), ih, jh, bs]
      all_goals
        intro w hw
        simp [wt, cellDim, (cell _ _ w hw).1]
        <;> ring

lemma posB (m n k) : (qBinom m n).coeff k ≥ 0 := by
  have o (i) : laurentOne.coeff i ≥ 0 := by
    simp [laurentOne, vPow]
    split <;> simp
  induction m generalizing n k with
  | zero => rw [qBinom]; exact o _
  | succ m ih =>
    induction n generalizing k with
    | zero => simpa only [qBinom] using o k
    | succ n jh =>
      simp only [qBinom, laurentAdd, shift]
      exact add_nonneg (ih _ _) (jh _)

lemma coeffU {x y : UPlusInt} (h : ∀ i k, (x.coeff i).coeff k = (y.coeff i).coeff k) :
    x = y := by
  apply extU
  intro i
  ext k
  exact h i k

lemma uniqueD (n) (b : UPlusInt) (_ : InLattice b) (hb : uBar b = b)
    (hs : InSubLattice (uAdd b (uNeg (divPow n)))) : b = divPow n := by
  apply coeffU
  intro i k
  have aux (j : ℤ) (hj : j ≥ 0) : (b.coeff i).coeff j = ((divPow n).coeff i).coeff j := by
    have e := hs i j hj
    change (b.coeff i).coeff j + -((divPow n).coeff i).coeff j = 0 at e
    exact sub_eq_zero.mp e
  by_cases hk : k ≥ 0
  · exact aux k hk
  · have e := aux (-k) (by omega)
    change ((uBar b).coeff i).coeff k = ((uBar (divPow n)).coeff i).coeff k at e
    rwa [hb, barD] at e

end
end Quantum

open Quantum

theorem OMA.solution : type_of% @OMA.S_mo_154313.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, assocU, commU, ?_, ?_, dp, powE⟩,
    ⟨?_, fun _ _ => rfl, barU, ?_, barD⟩,
    ⟨fun n => ⟨?_, barD n, ?_, uniqueD n⟩, posB⟩,
    ⟨fun m n w h => (cell m n w h).2, ?_, geo, ?_⟩⟩
  · intro x y z
    apply extU
    intro k
    simp [add_assoc]
  · intro x y
    apply extU
    intro k
    simp [add_comm]
  · intro x
    apply coeffU
    intro i k
    exact zero_add _
  · intro x
    apply coeffU
    intro i k
    exact neg_add_cancel _
  · intro x
    apply extU
    intro k
    simp [uOne, singleU, bz]
  · intro x y z
    apply extU
    intro k
    simp only [ca, cm, mul_add, Finset.sum_add_distrib]
  · intro x
    apply coeffU
    intro i k
    simp [uBar, lBar]
  · intro c x
    apply extU
    intro i
    exact congrArg L (bm c (x.coeff i))
  · intro i k hk
    simp only [divPow]
    split
    · simp [laurentOne, vPow, ne_of_gt hk]
    · rfl
  · intro i k _
    exact add_neg_cancel _
  · intro m n
    rw [geo, barB]
  · refine ⟨fun x => ⟨x.mult, x.hasBound⟩, fun y => ⟨y.coeff, y.hasBound⟩,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_,
      fun _ => rfl, fun _ => rfl⟩
    intro x y
    apply extU
    intro k
    simp only [C, k0Induct, uMul, geo]
