import OMAStatements.S_mo_244262
import Mathlib.Tactic.LinearCombination

namespace OMA.Mo244262Helper

open OMA.S_mo_244262

private def geom {R : Type*} [CommRing R] (x y : R) : Nat → R
  | 0 => 0
  | m + 1 => y ^ m + x * geom x y m

private theorem schur_step {R : Type*} [CommRing R] (x y : R) (m : Nat) :
    schur2 (m + 1) 0 x y = y ^ (m + 1) + x * schur2 m 0 x y := by
  simp only [schur2, pow_zero, one_mul, Nat.sub_zero]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

private theorem schur_even {R : Type*} [CommRing R] (x y : R) (m : Nat) :
    schur2 (2 * m) 0 x y =
      geom (x ^ 2) (y ^ 2) (m + 1) + x * y * geom (x ^ 2) (y ^ 2) m := by
  induction m with
  | zero => simp [schur2, geom]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, schur_step, schur_step, ih]
    simp only [geom, ← pow_mul]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_succ, pow_succ]
    ring

private def alt {R : Type*} [CommRing R] (x y : R) (m : Nat) : R :=
  ∑ b : Fin (m + 1), (-1 : R) ^ b.val * schur2 (2 * m - b.val) b.val x y

private theorem alt_eq {R : Type*} [CommRing R] (x y : R) (m : Nat) :
    alt x y m = geom (x ^ 2) (y ^ 2) (m + 1) := by
  induction m with
  | zero => simp [alt, schur2, geom]
  | succ m ih =>
    have ht : (∑ b : Fin (m + 1), (-1 : R) ^ b.succ.val *
        schur2 (2 * (m + 1) - b.succ.val) b.succ.val x y) = -(x * y) * alt x y m := by
      rw [alt, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      let S (l : Nat) := ∑ j : Fin (l + 1), x ^ j.val * y ^ (l - j.val)
      change (-1 : R) ^ (b.val + 1) * ((x * y) ^ (b.val + 1) *
        S (2 * (m + 1) - (b.val + 1) - (b.val + 1))) =
        -(x * y) * ((-1 : R) ^ b.val * ((x * y) ^ b.val * S (2 * m - b.val - b.val)))
      rw [show 2 * (m + 1) - (b.val + 1) - (b.val + 1) = 2 * m - b.val - b.val by omega,
        pow_succ (-1 : R), pow_succ (x * y)]
      ring
    rw [alt, Fin.sum_univ_succ, ht]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero]
    rw [ih, schur_even]
    ring

private theorem elem_zero {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) :
    elemSymSq n z 0 = 1 := by cases n <;> rfl

private theorem elem_over {R : Type*} [CommRing R] :
    ∀ (n : Nat) (z : Fin n → R) (k : Nat), n < k → elemSymSq n z k = 0
  | 0, _, k + 1, _ => rfl
  | _, _, 0, h => by omega
  | n + 1, z, k + 1, h => by
    simp only [elemSymSq, elem_over n _ (k + 1) (by omega),
      elem_over n _ k (by omega), mul_zero, add_zero]

private def weighted {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (f : Nat → R) : R :=
  ∑ k : Fin (n + 1), sympChern n z k.val * f (n - k.val)

private theorem chern_step {R : Type*} [CommRing R] (n : Nat) (z : Fin (n + 1) → R) (k : Nat) :
    sympChern (n + 1) z (k + 1) =
      sympChern n (fun i => z i.castSucc) (k + 1) -
      z (Fin.last n) ^ 2 * sympChern n (fun i => z i.castSucc) k := by
  simp only [sympChern, elemSymSq, pow_succ (-1 : R)]
  ring

private theorem weighted_step {R : Type*} [CommRing R] (n : Nat) (z : Fin (n + 1) → R)
    (f : Nat → R) :
    weighted (n + 1) z f =
      weighted n (fun i => z i.castSucc) (fun d => f (d + 1)) -
        z (Fin.last n) ^ 2 * weighted n (fun i => z i.castSucc) f := by
  let w : Fin n → R := fun i => z i.castSucc
  have ht : (∑ k : Fin (n + 1), sympChern n w (k.val + 1) * f (n - k.val)) =
      ∑ k : Fin n, sympChern n w (k.val + 1) * f (n - k.val) := by
    rw [Fin.sum_univ_castSucc]
    simp [sympChern, elem_over n w (n + 1) (Nat.lt_succ_self n)]
  have he : (∑ k : Fin n, sympChern n w (k.val + 1) * f (n - k.val)) =
      ∑ k : Fin n, sympChern n w (k.val + 1) * f (n - (k.val + 1) + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [show n - (k.val + 1) + 1 = n - k.val by omega]
  have hc (m : Nat) (v : Fin m → R) : sympChern m v 0 = 1 := by
    simp [sympChern, elem_zero]
  simp only [weighted]
  conv => lhs; rw [Fin.sum_univ_succ]
  conv => rhs; lhs; rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
    chern_step, sub_mul, Finset.sum_sub_distrib, hc, one_mul]
  change f (n + 1) + ((∑ k : Fin (n + 1), sympChern n w (k.val + 1) * f (n - k.val)) -
    ∑ k : Fin (n + 1), (z (Fin.last n) ^ 2 * sympChern n w k.val) * f (n - k.val)) =
    f (n + 1) + (∑ k : Fin n, sympChern n w (k.val + 1) * f (n - (k.val + 1) + 1)) -
      z (Fin.last n) ^ 2 * ∑ k : Fin (n + 1), sympChern n w k.val * f (n - k.val)
  rw [ht, he]
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  ring

private def rootProd {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (x : R) : R :=
  ∏ i : Fin n, (z i ^ 2 - x)

private theorem rootProd_eq {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (x : R) :
    rootProd n z x = (-1 : R) ^ n * weighted n z (fun d => x ^ d) := by
  induction n with
  | zero => simp [rootProd, weighted, sympChern, elemSymSq]
  | succ n ih =>
    rw [rootProd, Fin.prod_univ_castSucc]
    change rootProd n (fun i => z i.castSucc) x * (z (Fin.last n) ^ 2 - x) = _
    rw [ih, weighted_step, pow_succ (-1 : R)]
    simp only [weighted, pow_succ' x, ← mul_left_comm x (sympChern n _ _), ← Finset.mul_sum]
    ring

private def diff {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (x y : R) : R :=
  -((-1 : R) ^ n) * weighted n z (geom x y)

private theorem diff_step {R : Type*} [CommRing R] (n : Nat) (z : Fin (n + 1) → R) (x y : R) :
    diff (n + 1) z x y = (z (Fin.last n) ^ 2 - x) * diff n (fun i => z i.castSucc) x y +
      rootProd n (fun i => z i.castSucc) y := by
  rw [diff, weighted_step, rootProd_eq]
  simp only [diff, weighted, geom, mul_add, Finset.sum_add_distrib,
    ← mul_left_comm x (sympChern n _ _), ← Finset.mul_sum, pow_succ (-1 : R)]
  ring

private theorem hp_eq {R : Type*} [CommRing R] (n : Nat) (hn : 1 ≤ n) (z : Fin n → R) (x y : R) :
    hpClass n z x y = diff n z (x ^ 2) (y ^ 2) := by
  have hs : (-1 : R) ^ (n - 1) = -((-1 : R) ^ n) := by
    cases n with
    | zero => omega
    | succ n => simp [pow_succ]
  rw [hpClass, diff, hs, weighted, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Nat.sub_self, geom, mul_zero, add_zero, Fin.val_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hk : n - 1 - k.val + 1 = n - k.val := by omega
  have h := alt_eq x y (n - 1 - k.val)
  unfold alt at h
  rw [hk] at h
  rw [h]

private theorem diff_mul {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (x y : R) :
    (x - y) * diff n z x y = -(rootProd n z x - rootProd n z y) := by
  induction n with
  | zero => simp [diff, weighted, geom, rootProd]
  | succ n ih =>
    rw [diff_step]
    simp only [rootProd, Fin.prod_univ_castSucc] at *
    linear_combination (z (Fin.last n) ^ 2 - x) * ih (fun i => z i.castSucc)

private theorem part1 {R : Type*} [CommRing R] (n : Nat) (hn : 1 ≤ n)
    (z : Fin n → R) (x y : R) :
    (x ^ 2 - y ^ 2) * hpClass n z x y =
      -((∏ s : Fin n, (z s ^ 2 - x ^ 2)) - (∏ s : Fin n, (z s ^ 2 - y ^ 2))) := by
  rw [hp_eq n hn]
  exact diff_mul n z (x ^ 2) (y ^ 2)

private theorem rootProd_zero {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (r : Fin n) :
    rootProd n z (z r ^ 2) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)

private theorem diff_at_root {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (r : Fin n) :
    diff n z (z r ^ 2) (z r ^ 2) =
      ∏ s : Fin n, if s = r then 1 else z s ^ 2 - z r ^ 2 := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) r
    · rw [diff_step, sub_self, zero_mul, zero_add, Fin.prod_univ_castSucc, if_pos rfl, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      simp [Fin.castSucc_ne_last]
    · rw [diff_step, rootProd_zero n (fun j => z j.castSucc) i, add_zero, ih,
        Fin.prod_univ_castSucc, if_neg (Ne.symm (Fin.castSucc_ne_last i)), mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      simp

private theorem part2 {R : Type*} [CommRing R] (n : Nat) (hn : 1 ≤ n)
    (z : Fin n → R) (r : Fin n) :
    hpClass n z (-z r) (z r) = ∏ s : Fin n, if s = r then 1 else z s ^ 2 - z r ^ 2 := by
  rw [hp_eq n hn, neg_sq, diff_at_root]

private theorem root_sq {R : Type*} [CommRing R] {n : Nat} (z : Fin n → R) (p : Fin n × Bool) :
    (-pairedRoot z p) ^ 2 = z p.1 ^ 2 := by
  rcases p with ⟨r, b⟩
  cases b <;> simp [pairedRoot]

private theorem part3 {K : Type*} [Field K] (n : Nat) (hn : 1 ≤ n) (z : Fin n → K)
    (p q : Fin n × Bool) (_ : p.1 ≠ q.1) (hz : z p.1 ^ 2 ≠ z q.1 ^ 2) :
    hpClass n z (-pairedRoot z p) (-pairedRoot z q) = 0 := by
  have h := part1 n hn z (-pairedRoot z p) (-pairedRoot z q)
  simp only [root_sq] at h
  change _ = -(rootProd n z (z p.1 ^ 2) - rootProd n z (z q.1 ^ 2)) at h
  rw [rootProd_zero, rootProd_zero, sub_self, neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz)

private theorem pair_den {K : Type*} [Field K] {n : Nat} (z : Fin n → K) (r : Fin n) :
    (∏ k : Fin n × Bool, if k = (r, false) ∨ k = (r, true) then 1
      else (pairedRoot z k - pairedRoot z (r, false)) *
        (pairedRoot z k - pairedRoot z (r, true))) =
      (∏ s : Fin n, if s = r then 1 else z s ^ 2 - z r ^ 2) ^ 2 := by
  rw [Fintype.prod_prod_type, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro s _
  rw [Fintype.prod_bool]
  by_cases h : s = r
  · subst s
    simp
  · simp [pairedRoot, h]
    ring

private theorem part4 {K : Type*} [Field K] (n : Nat) (hn : 1 ≤ n) (z : Fin n → K)
    (hz : ∀ r s : Fin n, r ≠ s → z r ^ 2 ≠ z s ^ 2) (f : K → K → K) :
    grassmannPushforward z (fun x y => hpClass n z x y * f x y) = hpPushforward z f := by
  let term (p q : Fin n × Bool) :=
    if pairLt p q then
      (hpClass n z (-pairedRoot z p) (-pairedRoot z q) * f (-pairedRoot z p) (-pairedRoot z q)) /
        ∏ k : Fin n × Bool, if k = p ∨ k = q then 1
          else (pairedRoot z k - pairedRoot z p) * (pairedRoot z k - pairedRoot z q)
    else 0
  change (∑ p : Fin n × Bool, ∑ q : Fin n × Bool, term p q) = _
  rw [Fintype.sum_prod_type, hpPushforward]
  apply Finset.sum_congr rfl
  intro r _
  have inner (b : Bool) : (∑ q : Fin n × Bool, term (r, b) q) =
      ∑ c : Bool, term (r, b) (r, c) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_single r
    · intro s _ hsr
      apply Finset.sum_eq_zero
      intro c _
      have h := part3 n hn z (r, b) (s, c) hsr.symm (hz r s hsr.symm)
      simp [term, h]
    · simp
  have hd : (∏ s : Fin n, if s = r then (1 : K) else z s ^ 2 - z r ^ 2) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    split_ifs with h
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (hz s r h)
  simp only [inner, Fintype.sum_bool]
  have htt : pairLt (r, true) (r, true) = false := by simp [pairLt]
  have htf : pairLt (r, true) (r, false) = false := by simp [pairLt]
  have hff : pairLt (r, false) (r, false) = false := by simp [pairLt]
  have hft : pairLt (r, false) (r, true) = true := by simp [pairLt]
  simp only [term, htt, htf, hff, hft, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  rw [pair_den]
  simp only [pairedRoot, Bool.false_eq_true, ↓reduceIte, neg_neg, part2 n hn]
  let d := ∏ s : Fin n, if s = r then (1 : K) else z s ^ 2 - z r ^ 2
  change (d * f (-z r) (z r)) / d ^ 2 = f (-z r) (z r) / d
  rw [pow_two d, mul_div_mul_left _ _ hd]

private theorem s20 {R : Type*} [CommRing R] (x y : R) :
    schur2 2 0 x y = x ^ 2 + x * y + y ^ 2 := by
  simp [schur2, Fin.sum_univ_three]
  ring

private theorem s11 {R : Type*} [CommRing R] (x y : R) : schur2 1 1 x y = x * y := by
  simp [schur2]

private theorem s10 {R : Type*} [CommRing R] (x y : R) : schur2 1 0 x y = x + y := by
  simp [schur2, Fin.sum_univ_two, add_comm]

private theorem s00 {R : Type*} [CommRing R] (x y : R) : schur2 0 0 x y = 1 := by
  simp [schur2]

private theorem part5 {R : Type*} [CommRing R] (z : Fin 2 → R) (x y : R) :
    hpClass 2 z x y = -schur2 2 0 x y + schur2 1 1 x y + 0 * schur2 1 0 x y -
      sympChern 2 z 1 * schur2 0 0 x y ∧
    sympChern 2 z 1 = -(z 0 ^ 2 + z 1 ^ 2) := by
  constructor
  · simp only [hpClass, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    change (-1 : R) ^ 1 * (sympChern 2 z 0 *
      (∑ b : Fin 2, (-1 : R) ^ b.val * schur2 (2 - b.val) b.val x y) +
      sympChern 2 z 1 * (∑ b : Fin 1, (-1 : R) ^ b.val * schur2 (0 - b.val) b.val x y)) = _
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one]
    change (-1 : R) ^ 1 * (sympChern 2 z 0 *
      ((-1 : R) ^ 0 * schur2 2 0 x y + (-1 : R) ^ 1 * schur2 1 1 x y) +
      sympChern 2 z 1 * ((-1 : R) ^ 0 * schur2 0 0 x y)) = _
    have h : sympChern 2 z 0 = 1 := by simp [sympChern, elem_zero]
    rw [h]
    ring
  · simp only [sympChern, elemSymSq, pow_one]
    change -1 * (0 + z 0 ^ 2 * 1 + z 1 ^ 2 * 1) = _
    ring

private theorem part6 {K : Type*} [Field K] (z : Fin 2 → K)
    (h2 : (2 : K) ≠ 0) (_ : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (hz : z 0 ^ 2 ≠ z 1 ^ 2)
    (a2 a11 a1 a0 : K)
    (h : ∀ p q : Fin 2 × Bool, pairLt p q = true →
      a2 * schur2 2 0 (-pairedRoot z p) (-pairedRoot z q) +
      a11 * schur2 1 1 (-pairedRoot z p) (-pairedRoot z q) +
      a1 * schur2 1 0 (-pairedRoot z p) (-pairedRoot z q) +
      a0 * schur2 0 0 (-pairedRoot z p) (-pairedRoot z q) =
      hpClass 2 z (-pairedRoot z p) (-pairedRoot z q)) :
    a2 = -1 ∧ a11 = 1 ∧ a1 = 0 ∧ a0 = -sympChern 2 z 1 := by
  have he (p q : Fin 2 × Bool) (hpq : pairLt p q = true) :
      (a2 + 1) * schur2 2 0 (-pairedRoot z p) (-pairedRoot z q) +
      (a11 - 1) * schur2 1 1 (-pairedRoot z p) (-pairedRoot z q) +
      a1 * schur2 1 0 (-pairedRoot z p) (-pairedRoot z q) +
      (a0 + sympChern 2 z 1) * schur2 0 0 (-pairedRoot z p) (-pairedRoot z q) = 0 := by
    have hh := h p q hpq
    rw [(part5 z _ _).1] at hh
    linear_combination hh
  have e1 := he (0, false) (0, true) (by decide)
  have e2 := he (1, false) (1, true) (by decide)
  have e3 := he (0, false) (1, false) (by decide)
  have e4 := he (0, false) (1, true) (by decide)
  simp [pairedRoot, s20, s11, s10, s00] at e1 e2 e3 e4
  have hsq : z 0 ^ 2 - z 1 ^ 2 ≠ 0 := sub_ne_zero.mpr hz
  have hdiff : ((a2 + 1) - (a11 - 1)) * (z 0 ^ 2 - z 1 ^ 2) = 0 := by
    linear_combination e1 - e2
  have hab : a2 + 1 = a11 - 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsq)
  have hd : a0 + sympChern 2 z 1 = 0 := by
    linear_combination e1 - z 0 ^ 2 * hab
  have hsum : z 0 + z 1 ≠ 0 := by
    intro h0
    apply hsq
    linear_combination (z 0 - z 1) * h0
  have hsub : z 1 - z 0 ≠ 0 := by
    intro h0
    apply hsq
    linear_combination -(z 0 + z 1) * h0
  have h3 : (z 0 + z 1) * ((a2 + 1) * (z 0 + z 1) - a1) = 0 := by
    linear_combination e3 + (z 0 * z 1) * hab - hd
  have h4 : (z 1 - z 0) * ((a2 + 1) * (z 1 - z 0) + a1) = 0 := by
    linear_combination e4 - (z 0 * z 1) * hab - hd
  have h3' := (mul_eq_zero.mp h3).resolve_left hsum
  have h4' := (mul_eq_zero.mp h4).resolve_left hsub
  have hzero : (2 * z 1) * (a2 + 1) = 0 := by linear_combination h3' + h4'
  have ha := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero h2 hz1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination ha
  · linear_combination ha - hab
  · linear_combination (z 0 + z 1) * ha - h3'
  · linear_combination hd

end OMA.Mo244262Helper

open OMA.Mo244262Helper in
theorem OMA.solution : type_of% @OMA.S_mo_244262.main :=
  ⟨fun _ _ => part1, fun _ _ => part2, fun _ _ => part3,
    fun _ _ => part4, fun _ => part5, fun _ => part6⟩
