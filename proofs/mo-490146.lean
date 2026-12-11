import OMAStatements.S_mo_490146
import Mathlib

namespace OMA.Mo490146Helper
open OMA.S_mo_490146
open scoped BigOperators

private theorem sumQ {n : ℕ} (f : Fin n → ℚ) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_castSucc, ih]

private theorem sumZ {n : ℕ} (f : Fin n → ℤ) : sumFinInt f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, Fin.sum_univ_castSucc, ih]

private theorem twice_upper {n : ℕ} (F : Fin n → Fin n → ℚ)
    (hs : ∀ a b, F b a = F a b) :
    2 * (∑ a, ∑ b, if a.val < b.val then F a b else 0) =
      (∑ a, ∑ b, F a b) - ∑ a, F a a := by
  let G (a b : Fin n) := if a.val < b.val then F a b else 0
  have hp (a b : Fin n) :
      G a b + G b a = F a b - if a = b then F a a else 0 := by
    rcases lt_trichotomy a b with h | h | h
    · have hne : a ≠ b := ne_of_lt h
      simp [G, h, hne, not_lt_of_ge h.le]
    · subst b
      simp [G]
    · have hne : a ≠ b := ne_of_gt h
      simp [G, h, hne, hs a b, not_lt_of_ge h.le]
  change 2 * (∑ a, ∑ b, G a b) = _
  calc
    _ = (∑ a, ∑ b, G a b) + (∑ a, ∑ b, G b a) := by
      rw [Finset.sum_comm (f := fun a b => G b a), two_mul]
    _ = _ := by
      simp_rw [← Finset.sum_add_distrib, hp, Finset.sum_sub_distrib]
      simp

private def delta {n : ℕ} (i j : Fin n) : ℚ := if i = j then 1 else 0

private theorem delta_sym {n : ℕ} (i j : Fin n) : delta i j = delta j i := by
  simp [delta, eq_comm]

private theorem delta_sum {n : ℕ} (f : Fin n → ℚ) (j : Fin n) :
    (∑ i, f i * delta i j) = f j := by
  simp [delta, mul_ite]

private theorem delta_sum' {n : ℕ} (f : Fin n → ℚ) (j : Fin n) :
    (∑ i, delta j i * f i) = f j := by
  simpa only [delta_sym j, mul_comm (delta _ _)] using delta_sum f j

private theorem skew_eq {n : ℕ} (a b i j : Fin n) :
    skewBasis a b i j = delta i a * delta j b - delta i b * delta j a := by
  have h (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then (1 : ℚ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  simp only [skewBasis, delta, h]

private theorem skew_skew {n : ℕ} (a b : Fin n) : IsSkew (skewBasis a b) := by
  intro i j
  simp only [skew_eq]
  ring

private theorem skew_diag {n : ℕ} {X : Mat n} (hx : IsSkew X) (i : Fin n) :
    X i i = 0 := by
  linarith [hx i i]

private theorem mul_basis_right {n : ℕ} (X : Mat n) (a b i j : Fin n) :
    matMul X (skewBasis a b) i j = X i a * delta j b - X i b * delta j a := by
  simp [matMul, sumQ, skew_eq, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_mul, delta_sum]

private theorem mul_basis_left {n : ℕ} (X : Mat n) (a b i j : Fin n) :
    matMul (skewBasis a b) X i j = delta i a * X b j - delta i b * X a j := by
  simp [matMul, sumQ, skew_eq, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have h (l : Fin n) : (∑ k, delta k l * X k j) = X l j := by
    simpa only [delta_sym l] using delta_sum' (fun k => X k j) l
  rw [h a, h b]

private theorem bracket_basis {n : ℕ} (Y : Mat n) (a b i j : Fin n) :
    matBracket Y (skewBasis a b) i j =
      Y i a * delta j b - Y i b * delta j a - delta i a * Y b j + delta i b * Y a j := by
  simp only [matBracket, matSub, mul_basis_right, mul_basis_left]
  ring

private theorem trace_pair {n : ℕ} (X : Mat n) {Y : Mat n} (hy : IsSkew Y) :
    matTrace (matMul X Y) = -(∑ a, ∑ b, X a b * Y a b) := by
  simp only [matTrace, matMul, sumQ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [hy b a, mul_neg]

private theorem diag_muls {n : ℕ} {X Y : Mat n}
    (hx : IsSkew X) (hy : IsSkew Y) (a : Fin n) :
    matMul Y X a a = matMul X Y a a := by
  simp only [matMul, sumQ]
  exact Finset.sum_congr rfl fun k _ => by rw [hx k a, hy k a]; ring

private theorem double_bracket {n : ℕ} {X Y : Mat n}
    (hx : IsSkew X) (hy : IsSkew Y) {a b : Fin n} (hab : a ≠ b) :
    matBracket X (matBracket Y (skewBasis a b)) a b =
      matMul X Y a a + matMul X Y b b + 2 * (X a b * Y a b) := by
  change matMul X (matBracket Y (skewBasis a b)) a b -
    matMul (matBracket Y (skewBasis a b)) X a b = _
  rw [← diag_muls hx hy b]
  simp only [matMul, sumQ, bracket_basis, delta, if_neg hab, if_neg hab.symm,
    mul_zero, sub_zero, skew_diag hy, zero_mul, zero_sub, add_zero,
    mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [ite_mul, mul_ite, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem killing {n : ℕ} (X Y : Mat n) (hx : IsSkew X) (hy : IsSkew Y) :
    S_mo_490146.killingForm X Y = ((n : ℚ) - 2) * matTrace (matMul X Y) ∧
    killingMetric X Y = 2 * ((n : ℚ) - 2) * traceMetric X Y := by
  let D (a : Fin n) := matMul X Y a a
  let F (a b : Fin n) := D a + D b + 2 * (X a b * Y a b)
  have he : S_mo_490146.killingForm X Y = ∑ a, ∑ b, if a.val < b.val then F a b else 0 := by
    simp only [S_mo_490146.killingForm, sumQ]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      split_ifs with h
      · exact double_bracket hx hy (fun he => (ne_of_lt h) (congrArg Fin.val he))
      · rfl
  have hs (a b : Fin n) : F b a = F a b := by
    dsimp [F]
    rw [hx b a, hy b a]
    ring
  have hd : (∑ a, F a a) = 2 * matTrace (matMul X Y) := by
    simp [F, skew_diag hx, ← two_mul, ← Finset.mul_sum, matTrace, sumQ, D]
  have ht : (∑ a, D a) = matTrace (matMul X Y) := (sumQ _).symm
  have hall : (∑ a, ∑ b, F a b) =
      2 * (n : ℚ) * matTrace (matMul X Y) - 2 * matTrace (matMul X Y) := by
    simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ht]
    rw [trace_pair X hy]
    ring
  have h := twice_upper F hs
  rw [← he, hall, hd] at h
  have h' : S_mo_490146.killingForm X Y = ((n : ℚ) - 2) * matTrace (matMul X Y) := by
    linarith
  refine ⟨h', ?_⟩
  rw [killingMetric, h', traceMetric]
  ring

private theorem basis_metric {n : ℕ} (a b c d : Fin n)
    (hab : a.val < b.val) (hcd : c.val < d.val) :
    IsSkew (skewBasis a b) ∧
      traceMetric (skewBasis a b) (skewBasis c d) = if a = c ∧ b = d then 1 else 0 := by
  refine ⟨skew_skew a b, ?_⟩
  have hn : ¬ (c = b ∧ d = a) := by
    rintro ⟨rfl, rfl⟩
    omega
  simp only [traceMetric, matTrace, sumQ, mul_basis_right, Finset.sum_sub_distrib]
  rw [delta_sum, delta_sum, skew_skew a b d c]
  simp only [skewBasis, if_neg hn, sub_zero]
  by_cases h : a = c ∧ b = d
  · have hc : c = a ∧ d = b := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h, if_pos hc]
    norm_num
  · have hc : ¬ (c = a ∧ d = b) := fun hc => h ⟨hc.1.symm, hc.2.symm⟩
    rw [if_neg h, if_neg hc]
    norm_num

private theorem basis_square {n : ℕ} (a b i j : Fin n) (hab : a ≠ b) :
    matMul (skewBasis a b) (skewBasis a b) i j =
      -(delta i a * delta j a + delta i b * delta j b) := by
  simp only [mul_basis_right, skew_eq, show delta a a = 1 by simp [delta],
    show delta b b = 1 by simp [delta], show delta a b = 0 by simp [delta, hab],
    show delta b a = 0 by simp [delta, hab.symm], mul_zero, mul_one, sub_zero, zero_sub]
  ring

private theorem casimir_op (n : ℕ) :
    casimirOpTr n = matSmul ((n : ℚ) - 1) (matId n) ∧
    casimirOpKilling n = matSmul (((n : ℚ) - 1) / (2 * ((n : ℚ) - 2))) (matId n) := by
  have htr : casimirOpTr n = matSmul ((n : ℚ) - 1) (matId n) := by
    funext i j
    let V (a : Fin n) := delta i a * delta j a
    have hV : (∑ a, V a) = delta i j := by
      exact (delta_sum' (fun a => delta j a) i).trans (delta_sym j i)
    have he : casimirOpTr n i j =
        ∑ a, ∑ b, if a.val < b.val then V a + V b else 0 := by
      simp only [casimirOpTr, sumQ, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        split_ifs with h
        · rw [basis_square a b i j (fun he => (ne_of_lt h) (congrArg Fin.val he)), neg_neg]
        · exact neg_zero
    have h := twice_upper (fun a b => V a + V b) (fun a b => add_comm (V b) (V a))
    rw [← he] at h
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hV] at h
    change casimirOpTr n i j = ((n : ℚ) - 1) * delta i j
    linarith
  refine ⟨htr, ?_⟩
  rw [casimirOpKilling, htr]
  funext i j
  simp only [matSmul, div_eq_mul_inv]
  ring

private theorem std_data (n : ℕ) (hn : 3 ≤ n) :
    IsDominantSO n (stdWeight n) ∧ stdWeight n ≠ (fun _ => 0) ∧
    casimirTr n (fun _ => 0) = 0 ∧ casimirTr n (stdWeight n) = (n : ℤ) - 1 := by
  let z : Fin (n / 2) := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    unfold stdWeight
    split_ifs <;> omega
  · intro _ i
    unfold stdWeight
    split_ifs <;> omega
  · intro h
    have hz' := congrFun h z
    simp [stdWeight, hz] at hz'
  · simp [casimirTr, sumZ]
  · have he (i : Fin (n / 2)) : i.val = 0 ↔ i = z :=
      ⟨fun h => Fin.ext h, fun h => h ▸ hz⟩
    simp [casimirTr, sumZ, stdWeight, he, ite_mul, hz]
    ring

private theorem weight_bound (n : ℕ) (hn : 3 ≤ n) (lam : Fin (n / 2) → ℤ)
    (hl : IsDominantSO n lam) (hnz : lam ≠ (fun _ => 0)) :
    (n : ℤ) - 1 ≤ casimirTr n lam ∧
      (casimirTr n lam = (n : ℤ) - 1 ↔ lam = stdWeight n) := by
  let z : Fin (n / 2) := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  let C (i : Fin (n / 2)) : ℤ := (n : ℤ) - 2 * ((i.val : ℤ) + 1)
  let F (i : Fin (n / 2)) : ℤ := lam i * (lam i + C i)
  have hc (i : Fin (n / 2)) : 0 ≤ C i := by
    have := i.isLt
    dsimp [C]
    omega
  have hnon (i : Fin (n / 2)) (hi : ¬ (i.val + 1 = n / 2 ∧ n % 2 = 0)) :
      0 ≤ lam i := by
    by_cases hn' : n % 2 = 1
    · exact hl.2 hn' i
    · let j : Fin (n / 2) := ⟨n / 2 - 1, by omega⟩
      have hj : j.val = n / 2 - 1 := rfl
      have hij : i.val < j.val := by
        have := i.isLt
        omega
      have hb := hl.1 i j hij
      rw [if_pos (show j.val + 1 = n / 2 ∧ n % 2 = 0 by omega)] at hb
      omega
  have hf (i : Fin (n / 2)) : 0 ≤ F i ∧ (F i = 0 ↔ lam i = 0) := by
    by_cases hi : i.val + 1 = n / 2 ∧ n % 2 = 0
    · have hci : C i = 0 := by
        rcases hi with ⟨hi, hp⟩
        dsimp [C]
        omega
      simp only [F, hci, add_zero, mul_eq_zero, or_self]
      exact ⟨mul_self_nonneg _, trivial⟩
    · have hli := hnon i hi
      have hci := hc i
      refine ⟨mul_nonneg hli (by omega), ?_⟩
      simp only [F, mul_eq_zero]
      omega
  have hzpos : 1 ≤ lam z := by
    have hznon := hnon z (by omega)
    by_contra! h
    have hz0 : lam z = 0 := by omega
    apply hnz
    funext i
    by_cases he : i = z
    · simpa only [he] using hz0
    · have hi : z.val < i.val := by
        have hv : i.val ≠ z.val := fun hv => he (Fin.ext hv)
        omega
      have hb := hl.1 z i hi
      split_ifs at hb with hh
      · omega
      · have := hnon i hh
        omega
  have hfactor :
      F z - ((n : ℤ) - 1) = (lam z - 1) * (lam z + (n : ℤ) - 1) := by
    simp [F, C, hz]
    ring
  have hfirst : (n : ℤ) - 1 ≤ F z := by
    have h := mul_nonneg (show 0 ≤ lam z - 1 by omega)
      (show 0 ≤ lam z + (n : ℤ) - 1 by omega)
    omega
  let S := (Finset.univ : Finset (Fin (n / 2))).erase z
  have hsum : casimirTr n lam = (∑ i ∈ S, F i) + F z := by
    calc
      casimirTr n lam = ∑ i, F i := by
        simp only [casimirTr, sumZ]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [F, C]
        ring
      _ = _ := (Finset.sum_erase_add _ F (Finset.mem_univ z)).symm
  have hs : 0 ≤ ∑ i ∈ S, F i := Finset.sum_nonneg fun i _ => (hf i).1
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    have hs0 : (∑ i ∈ S, F i) = 0 := by omega
    have hp : (lam z - 1) * (lam z + (n : ℤ) - 1) = 0 := by omega
    have hz1 : lam z = 1 := by
      rcases mul_eq_zero.mp hp with h | h <;> omega
    funext i
    by_cases hi : i = z
    · simp [hi, stdWeight, hz, hz1]
    · have hm : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hf j).1)).1 hs0 i hm
      have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [stdWeight, hv, (hf i).2.mp h0]
  · rintro rfl
    exact (std_data n hn).2.2.2

private theorem weights (n : ℕ) (hn : 3 ≤ n) :
    IsDominantSO n (stdWeight n) ∧
    stdWeight n ≠ (fun _ => 0) ∧
    casimirTr n (fun _ => 0) = 0 ∧
    casimirTr n (stdWeight n) = (n : ℤ) - 1 ∧
    casimirKilling n (stdWeight n) = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ∧
    (∀ lam : Fin (n / 2) → ℤ, IsDominantSO n lam → lam ≠ (fun _ => 0) →
      ((n : ℤ) - 1 ≤ casimirTr n lam ∧
       ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ≤ casimirKilling n lam) ∧
      (casimirTr n lam = (n : ℤ) - 1 ↔ lam = stdWeight n) ∧
      (casimirKilling n lam = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ lam = stdWeight n)) := by
  obtain ⟨hd, hne, hzero, hstd⟩ := std_data n hn
  have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 2 * ((n : ℚ) - 2) := by linarith
  refine ⟨hd, hne, hzero, hstd, ?_, ?_⟩
  · simp [casimirKilling, hstd]
  · intro lam hl hl0
    obtain ⟨hb, he⟩ := weight_bound n hn lam hl hl0
    refine ⟨⟨hb, ?_⟩, he, ?_⟩
    · apply (div_le_div_iff_of_pos_right hp).2
      exact_mod_cast hb
    · rw [casimirKilling, div_left_inj' hp.ne', ← he]
      exact_mod_cast Iff.rfl

private theorem three (k : ℕ) :
    IsDominantSO 3 (fun _ => (k : ℤ)) ∧
    casimirTr 3 (fun _ => (k : ℤ)) = (k : ℤ) * ((k : ℤ) + 1) ∧
    casimirKilling 3 (fun _ => (k : ℤ)) = ((k : ℚ) * ((k : ℚ) + 1)) / 2 := by
  have h : casimirTr 3 (fun _ => (k : ℤ)) = (k : ℤ) * ((k : ℤ) + 1) := by
    change sumFinInt (n := 1) _ = _
    simp [sumFinInt]
    ring_nf
    simp
  refine ⟨⟨?_, ?_⟩, h, ?_⟩
  · intro i j hij
    have := j.isLt
    omega
  · intro _ i
    positivity
  · norm_num [casimirKilling, h]

private theorem spin_sum (r : ℕ) (x : ℚ) :
    (∑ i : Fin r, (1 / 2 : ℚ) * (1 / 2 + x - 2 * ((i.val : ℚ) + 1))) =
      (r : ℚ) * (2 * x - 2 * (r : ℚ) - 1) / 4 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih, Fin.val_last, Nat.cast_succ]
    ring

private theorem spin (n : ℕ) (hn : 3 ≤ n) :
    casimirTrRat n (spinWeight n) = ((n : ℚ) * ((n : ℚ) - 1)) / 8 ∧
    casimirKillingRat n (spinWeight n) =
      ((n : ℚ) * ((n : ℚ) - 1)) / (16 * ((n : ℚ) - 2)) ∧
    (casimirTrRat n (spinWeight n) < (n : ℚ) - 1 ↔ n < 8) ∧
    (casimirTrRat n (spinWeight n) = (n : ℚ) - 1 ↔ n = 8) ∧
    (casimirTrRat n (spinWeight n) > (n : ℚ) - 1 ↔ 8 < n) ∧
    (casimirKillingRat n (spinWeight n) < ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ n < 8) ∧
    (casimirKillingRat n (spinWeight n) = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ n = 8) ∧
    (casimirKillingRat n (spinWeight n) > ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ 8 < n) := by
  have ht : casimirTrRat n (spinWeight n) = ((n : ℚ) * ((n : ℚ) - 1)) / 8 := by
    rw [casimirTrRat, sumQ]
    simp only [spinWeight, spin_sum]
    generalize hr : n / 2 = r
    have h : n = 2 * r ∨ n = 2 * r + 1 := by omega
    rcases h with h | h
    · have hq : (n : ℚ) = 2 * (r : ℚ) := by exact_mod_cast h
      rw [hq]
      ring
    · have hq : (n : ℚ) = 2 * (r : ℚ) + 1 := by exact_mod_cast h
      rw [hq]
      ring
  have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2 * ((n : ℚ) - 2) := by linarith
  have hp : 0 < ((n : ℚ) - 1) / 8 := by linarith
  have hsub : casimirTrRat n (spinWeight n) - ((n : ℚ) - 1) =
      ((n : ℚ) - 8) * (((n : ℚ) - 1) / 8) := by
    rw [ht]
    ring
  have hlt : casimirTrRat n (spinWeight n) < (n : ℚ) - 1 ↔ n < 8 := by
    rw [← sub_neg, hsub, mul_neg_iff]
    simp only [hp, and_true, hp.not_gt, and_false, false_or, sub_neg]
    exact_mod_cast Iff.rfl
  have heq : casimirTrRat n (spinWeight n) = (n : ℚ) - 1 ↔ n = 8 := by
    rw [← sub_eq_zero, hsub, mul_eq_zero]
    simp only [hp.ne', or_false, sub_eq_zero]
    exact_mod_cast Iff.rfl
  have hgt : casimirTrRat n (spinWeight n) > (n : ℚ) - 1 ↔ 8 < n := by
    rw [gt_iff_lt, ← sub_pos, hsub, mul_pos_iff_of_pos_right hp, sub_pos]
    exact_mod_cast Iff.rfl
  refine ⟨ht, ?_, hlt, heq, hgt, ?_, ?_, ?_⟩
  · rw [casimirKillingRat, ht, div_div]
    ring
  · simpa only [casimirKillingRat, div_lt_div_iff_of_pos_right hd] using hlt
  · simpa only [casimirKillingRat, div_left_inj' hd.ne'] using heq
  · simpa only [casimirKillingRat, gt_iff_lt, div_lt_div_iff_of_pos_right hd] using hgt

end OMA.Mo490146Helper

open OMA.Mo490146Helper

theorem OMA.solution : type_of% @OMA.S_mo_490146.main := by
  exact ⟨fun _ => killing, fun _ => basis_metric, fun n _ => casimir_op n, weights, three, spin⟩
