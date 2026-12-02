import OMAStatements.S_mo_187854

namespace OMA.S_mo_187854

open Polynomial

private abbrev Shift := ℕ × ℕ
private abbrev Shifts := List Shift

private def maxShift (xs : Shifts) : ℕ :=
  xs.foldr (fun p m => max (max p.1 p.2) m) 0

private theorem maxShift_le {xs : Shifts} {n : ℕ} :
    maxShift xs ≤ n ↔ ∀ p ∈ xs, p.1 ≤ n ∧ p.2 ≤ n := by
  induction xs with
  | nil => simp [maxShift]
  | cons p xs ih =>
    change max (max p.1 p.2) (maxShift xs) ≤ n ↔ _
    rw [max_le_iff, max_le_iff, ih]
    simp

private theorem coord_le {xs : Shifts} {p : Shift} (hp : p ∈ xs) :
    p.1 ≤ maxShift xs ∧ p.2 ≤ maxShift xs :=
  maxShift_le.mp le_rfl p hp

private theorem bounds_iff {xs : Shifts} {s r : ℕ} :
    boundsShifts xs s r ↔ maxShift xs ≤ s ∧ maxShift xs ≤ r := by
  rw [maxShift_le, maxShift_le]
  exact ⟨fun h => ⟨fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩, fun p hp => (h p hp).2.2⟩,
    fun ⟨hs, hr⟩ p hp => ⟨(hs p hp).1, (hs p hp).2, (hr p hp).1, (hr p hp).2⟩⟩

private noncomputable def rowPoly (xs : Shifts) (s : ℕ) : ℤ[X] :=
  (xs.map fun p => X ^ p.2 * (1 + X) ^ (s - p.1)).sum

private theorem rowPoly_coeff {xs : Shifts} {s r : ℕ} (hr : maxShift xs ≤ r) :
    (rowPoly xs s).coeff r = (binomialSum xs s r : ℤ) := by
  induction xs with
  | nil => simp [rowPoly, binomialSum]
  | cons p xs ih =>
    have h := maxShift_le.mp hr
    have hg : p.2 ≤ r := (h p (by simp)).2
    have ht : maxShift xs ≤ r := maxShift_le.mpr (fun q hq => h q (by simp [hq]))
    change (X ^ p.2 * (1 + X) ^ (s - p.1) + rowPoly xs s).coeff r =
      ((Nat.choose (s - p.1) (r - p.2) + binomialSum xs s r : ℕ) : ℤ)
    rw [coeff_add, coeff_X_pow_mul', if_pos hg, coeff_one_add_X_pow, ih ht, Nat.cast_add]

private theorem rowPoly_raise {xs : Shifts} {A s : ℕ}
    (hA : maxShift xs ≤ A) (hs : A ≤ s) :
    rowPoly xs s = rowPoly xs A * (1 + X) ^ (s - A) := by
  induction xs with
  | nil => simp [rowPoly]
  | cons p xs ih =>
    have h := maxShift_le.mp hA
    have hp : p.1 ≤ A := (h p (by simp)).1
    have ht : maxShift xs ≤ A := maxShift_le.mpr (fun q hq => h q (by simp [hq]))
    change _ + rowPoly xs s = (_ + rowPoly xs A) * _
    dsimp only
    rw [add_mul, ih ht, mul_assoc, ← pow_add]
    rw [show A - p.1 + (s - A) = s - p.1 by omega]

private theorem binomialSum_zero {xs : Shifts} {A s r : ℕ}
    (hA : maxShift xs ≤ A) (hr : s + A < r) : binomialSum xs s r = 0 := by
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  have := (coord_le hp).2
  exact Nat.choose_eq_zero_of_lt (by omega)

private def commonShift (xs ys : Shifts) : ℕ := max (maxShift xs) (maxShift ys)

private def rowSample (xs : Shifts) (A : ℕ) : List ℕ :=
  (List.range (A + A + 1)).map fun k => binomialSum xs (A + A) (A + k)

private def sampleEq (xs ys : Shifts) : Prop :=
  rowSample xs (commonShift xs ys) = rowSample ys (commonShift xs ys)

private instance (xs ys : Shifts) : Decidable (sampleEq xs ys) :=
  inferInstanceAs (Decidable (_ = _))

/-- The coefficients from degree A onward in row 2A determine the common
denominator numerator, since multiplication by (1 + X)^A raises degree by A. -/
private theorem sampleEq_iff_poly (xs ys : Shifts) :
    sampleEq xs ys ↔ rowPoly xs (commonShift xs ys) = rowPoly ys (commonShift xs ys) := by
  let A := commonShift xs ys
  have hx : maxShift xs ≤ A := le_max_left _ _
  have hy : maxShift ys ≤ A := le_max_right _ _
  change rowSample xs A = rowSample ys A ↔ rowPoly xs A = rowPoly ys A
  constructor
  · intro h
    have hc (r : ℕ) (hr : A ≤ r) :
        (rowPoly xs (A + A)).coeff r = (rowPoly ys (A + A)).coeff r := by
      rw [rowPoly_coeff (hx.trans hr), rowPoly_coeff (hy.trans hr)]
      by_cases hlarge : A + A + A < r
      · rw [binomialSum_zero hx hlarge, binomialSum_zero hy hlarge]
      · have hk := List.map_inj_left.mp h (r - A) (List.mem_range.mpr (by omega))
        simpa [show A + (r - A) = r by omega] using hk
    by_contra hne
    let d := rowPoly xs A - rowPoly ys A
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hone : (1 + X : ℤ[X]) = X + C 1 := by simp [add_comm]
    have hpow : ((1 + X) ^ A : ℤ[X]) ≠ 0 := pow_ne_zero _ (by rw [hone]; exact X_add_C_ne_zero 1)
    let q := d * (1 + X) ^ A
    have hq : q ≠ 0 := mul_ne_zero hd hpow
    have hdeg : A ≤ q.natDegree := by
      rw [show q.natDegree = d.natDegree + ((1 + X) ^ A : ℤ[X]).natDegree
        from natDegree_mul hd hpow]
      rw [hone, natDegree_pow, natDegree_X_add_C, mul_one]
      omega
    have hzero : q.coeff q.natDegree = 0 := by
      have hrs : A ≤ A + A := Nat.le_add_right ..
      have hrow : rowPoly xs (A + A) - rowPoly ys (A + A) = q := by
        rw [rowPoly_raise hx hrs, rowPoly_raise hy hrs, ← sub_mul]
        simp [q, d]
      calc
        q.coeff q.natDegree =
            (rowPoly xs (A + A) - rowPoly ys (A + A)).coeff q.natDegree :=
          congrArg (fun p : ℤ[X] => p.coeff q.natDegree) hrow.symm
        _ = 0 := by rw [coeff_sub, hc _ hdeg, sub_self]
    rw [coeff_natDegree] at hzero
    exact (leadingCoeff_ne_zero.mpr hq) hzero
  · intro h
    apply List.map_inj_left.mpr
    intro k _
    have hr : A ≤ A + k := Nat.le_add_right ..
    have hs : A ≤ A + A := Nat.le_add_right ..
    have hc := congrArg (fun p : ℤ[X] => p.coeff (A + k))
      (show rowPoly xs (A + A) = rowPoly ys (A + A) by
        rw [rowPoly_raise hx hs, rowPoly_raise hy hs, h])
    rw [rowPoly_coeff (hx.trans hr), rowPoly_coeff (hy.trans hr)] at hc
    exact Int.ofNat.inj hc

private theorem sampleEq_iff_equivalent (xs ys : Shifts) :
    sampleEq xs ys ↔ equivalent xs ys := by
  let A := commonShift xs ys
  have hx : maxShift xs ≤ A := le_max_left _ _
  have hy : maxShift ys ≤ A := le_max_right _ _
  constructor
  · intro h s r hxs hys
    have hpoly := (sampleEq_iff_poly xs ys).mp h
    have hs : A ≤ s := max_le (bounds_iff.mp hxs).1 (bounds_iff.mp hys).1
    have he : rowPoly xs s = rowPoly ys s := by
      rw [rowPoly_raise hx hs, rowPoly_raise hy hs, hpoly]
    have hc := congrArg (fun p : ℤ[X] => p.coeff r) he
    rw [rowPoly_coeff (bounds_iff.mp hxs).2, rowPoly_coeff (bounds_iff.mp hys).2] at hc
    exact Int.ofNat.inj hc
  · intro h
    change rowSample xs A = rowSample ys A
    apply List.map_inj_left.mpr
    intro k _
    apply h
    · exact bounds_iff.mpr ⟨by omega, by omega⟩
    · exact bounds_iff.mpr ⟨by omega, by omega⟩

private def dyadicSum (T : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun a => 2 ^ (T - a)).sum

private theorem rowPoly_eval_one (xs : Shifts) (T : ℕ) :
    (rowPoly xs T).eval 1 = (dyadicSum T (xs.map Prod.fst) : ℤ) := by
  induction xs with
  | nil => simp [rowPoly, dyadicSum]
  | cons p xs ih =>
    change (X ^ p.2 * (1 + X) ^ (T - p.1) + rowPoly xs T).eval 1 =
      ((2 ^ (T - p.1) + dyadicSum T (xs.map Prod.fst) : ℕ) : ℤ)
    simp [ih, show (1 : ℤ) + 1 = 2 by norm_num]

private theorem dyadic_dvd (T A : ℕ) (l : List ℕ) (ha : ∀ a ∈ l, a ≤ A) :
    2 ^ (T - A) ∣ dyadicSum T l := by
  apply List.dvd_sum
  intro b hb
  obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hb
  exact pow_dvd_pow 2 (Nat.sub_le_sub_left (ha a ha') T)

/-- A positive sum divisible by 2^(T-A) cannot consist solely of powers
with exponent below T-A-L if there are at most L terms. Remove a term
with smallest shift, and repeat with the new common denominator. -/
private theorem dyadic_bound (T L A : ℕ) (l : List ℕ) (hA : A ≤ T)
    (hL : l.length ≤ L) (hT : ∀ a ∈ l, a ≤ T)
    (hd : 2 ^ (T - A) ∣ dyadicSum T l) :
    ∀ a ∈ l, a ≤ A + l.length * L := by
  by_cases hn : l = []
  · simp [hn]
  obtain ⟨a, ha⟩ : ∃ a, l.min? = some a := by
    cases hm : l.min? with
    | none => exact (hn (List.min?_eq_none_iff.mp hm)).elim
    | some a => exact ⟨a, rfl⟩
  have hamem := List.min?_mem ha
  have hmin : ∀ b ∈ l, a ≤ b := (List.le_min?_iff ha).mp le_rfl
  have hpos : 0 < dyadicSum T l :=
    (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le
      (List.le_sum_of_mem (List.mem_map.mpr ⟨a, hamem, rfl⟩))
  have hale : a ≤ A + L := by
    by_contra! h
    have hsum : dyadicSum T l ≤ l.length * 2 ^ (T - a) := by
      unfold dyadicSum
      simpa [nsmul_eq_mul] using
        (List.sum_le_card_nsmul (l.map fun b => (2 : ℕ) ^ (T - b)) (2 ^ (T - a)) (by
          intro c hc
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
          exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hmin b hb) T)))
    have hexp : L + (T - a) ≤ T - A := by have := hT a hamem; omega
    have hlt : dyadicSum T l < 2 ^ (T - A) := calc
      dyadicSum T l ≤ l.length * 2 ^ (T - a) := hsum
      _ < 2 ^ L * 2 ^ (T - a) :=
        Nat.mul_lt_mul_of_pos_right (hL.trans_lt Nat.lt_two_pow_self) (by positivity)
      _ = 2 ^ (L + (T - a)) := (pow_add ..).symm
      _ ≤ 2 ^ (T - A) := Nat.pow_le_pow_right (by decide) hexp
    exact (not_lt_of_ge (Nat.le_of_dvd hpos hd)) hlt
  let l' := l.erase a
  have hperm : l.Perm (a :: l') := List.perm_cons_erase hamem
  have hlen : l.length = l'.length + 1 := hperm.length_eq
  have hsum : dyadicSum T l = 2 ^ (T - a) + dyadicSum T l' :=
    (hperm.map fun b => (2 : ℕ) ^ (T - b)).sum_eq
  have hdiv : 2 ^ (T - max A a) ∣ dyadicSum T l' := by
    have h₁ := (pow_dvd_pow (2 : ℕ) (Nat.sub_le_sub_left (le_max_left A a) T)).trans hd
    have h₂ : 2 ^ (T - max A a) ∣ 2 ^ (T - a) :=
      pow_dvd_pow 2 (Nat.sub_le_sub_left (le_max_right A a) T)
    rw [hsum] at h₁
    simpa using Nat.dvd_sub h₁ h₂
  have hrec := dyadic_bound T L (max A a) l'
    (max_le hA (hT a hamem)) (by omega) (fun b hb => hT b (List.mem_of_mem_erase hb)) hdiv
  have hmax : max A a ≤ A + L := max_le (by omega) hale
  intro b hb
  rcases List.mem_cons.mp (hperm.mem_iff.mp hb) with rfl | hb'
  · rw [hlen, Nat.add_mul]
    omega
  · have := hrec b hb'
    rw [hlen, Nat.add_mul]
    omega
termination_by l.length
decreasing_by exact show l'.length < l.length by omega

private def searchBound (xs : Shifts) : ℕ :=
  maxShift xs + maxShift xs + xs.length * xs.length

private theorem first_coord_bound {xs ys : Shifts} (he : equivalent xs ys)
    (hlen : ys.length ≤ xs.length) {p : Shift} (hp : p ∈ ys) :
    p.1 ≤ maxShift xs + xs.length * xs.length := by
  let T := commonShift xs ys
  have heval := congrArg (fun q : ℤ[X] => q.eval 1)
    ((sampleEq_iff_poly xs ys).mp ((sampleEq_iff_equivalent xs ys).mpr he))
  change (rowPoly xs T).eval 1 = (rowPoly ys T).eval 1 at heval
  rw [rowPoly_eval_one, rowPoly_eval_one] at heval
  have hd : 2 ^ (T - maxShift xs) ∣ dyadicSum T (ys.map Prod.fst) := by
    rw [← Int.ofNat.inj heval]
    apply dyadic_dvd
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact (coord_le hq).1
  have hT : ∀ a ∈ ys.map Prod.fst, a ≤ T := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact (coord_le hq).1.trans (le_max_right _ _)
  have h := dyadic_bound T xs.length (maxShift xs) (ys.map Prod.fst)
    (le_max_left _ _) (by simpa using hlen) hT hd p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  simpa only [List.length_map] using h.trans (by
    simp only [List.length_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)

private theorem second_coord_bound {xs ys : Shifts} (he : equivalent xs ys)
    {p : Shift} (hp : p ∈ ys) : p.2 ≤ p.1 + maxShift xs := by
  by_contra! h
  let s := commonShift xs ys
  let r := s - p.1 + p.2
  have hx : maxShift xs ≤ s := le_max_left _ _
  have hy : maxShift ys ≤ s := le_max_right _ _
  have hp₁ := (coord_le hp).1.trans hy
  have hr : s + maxShift xs < r := by dsimp [r]; omega
  have hzero := binomialSum_zero (s := s) (A := maxShift xs) le_rfl hr
  have heq := he s r (bounds_iff.mpr ⟨hx, by omega⟩) (bounds_iff.mpr ⟨hy, by omega⟩)
  have hle : 1 ≤ binomialSum ys s r := by
    apply List.le_sum_of_mem
    apply List.mem_map.mpr
    exact ⟨p, hp, by simp [r]⟩
  omega

private theorem coords_bounded {xs ys : Shifts} (he : equivalent xs ys)
    (hlen : ys.length ≤ xs.length) {p : Shift} (hp : p ∈ ys) :
    p.1 ≤ searchBound xs ∧ p.2 ≤ searchBound xs := by
  have h₁ := first_coord_bound he hlen hp
  have h₂ := second_coord_bound he hp
  unfold searchBound
  omega

private def alphabet (B : ℕ) : Shifts :=
  (List.range (B + 1)).flatMap fun a => (List.range (B + 1)).map fun b => (a, b)

private theorem mem_alphabet {B : ℕ} {p : Shift} (h₁ : p.1 ≤ B) (h₂ : p.2 ≤ B) :
    p ∈ alphabet B := by
  apply List.mem_flatMap.mpr
  refine ⟨p.1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  exact ⟨p.2, List.mem_range.mpr (by omega), rfl⟩

private def listsOfLength (letters : Shifts) : ℕ → List Shifts
  | 0 => [[]]
  | n + 1 => letters.flatMap fun p => (listsOfLength letters n).map (List.cons p)

private theorem mem_listsOfLength {letters ys : Shifts}
    (h : ∀ p ∈ ys, p ∈ letters) : ys ∈ listsOfLength letters ys.length := by
  induction ys with
  | nil => simp [listsOfLength]
  | cons p ys ih =>
    apply List.mem_flatMap.mpr
    exact ⟨p, h p (by simp), List.mem_map.mpr
      ⟨ys, ih (fun q hq => h q (by simp [hq])), rfl⟩⟩

private def candidates (xs : Shifts) : List Shifts :=
  (List.range (xs.length + 1)).flatMap (listsOfLength (alphabet (searchBound xs)))

private theorem mem_candidates {xs ys : Shifts} (he : equivalent xs ys)
    (hlen : ys.length ≤ xs.length) : ys ∈ candidates xs := by
  apply List.mem_flatMap.mpr
  refine ⟨ys.length, List.mem_range.mpr (by omega), mem_listsOfLength ?_⟩
  intro p hp
  exact mem_alphabet (coords_bounded he hlen hp).1 (coords_bounded he hlen hp).2

private def improve (xs best ys : Shifts) : Shifts :=
  if ys.length < best.length ∧ sampleEq xs ys then ys else best

private theorem improve_spec {xs best ys : Shifts} (hbest : equivalent xs best) :
    equivalent xs (improve xs best ys) ∧ (improve xs best ys).length ≤ best.length ∧
      (equivalent xs ys → (improve xs best ys).length ≤ ys.length) := by
  unfold improve
  split_ifs with h
  · exact ⟨(sampleEq_iff_equivalent xs ys).mp h.2, h.1.le, fun _ => le_rfl⟩
  · refine ⟨hbest, le_rfl, fun he => ?_⟩
    exact le_of_not_gt (fun hl => h ⟨hl, (sampleEq_iff_equivalent xs ys).mpr he⟩)

private theorem fold_spec (xs : Shifts) (cs : List Shifts) (best : Shifts)
    (hb : equivalent xs best) :
    let out := cs.foldl (improve xs) best
    equivalent xs out ∧ out.length ≤ best.length ∧
      ∀ ys ∈ cs, equivalent xs ys → out.length ≤ ys.length := by
  induction cs generalizing best with
  | nil => simp [hb]
  | cons y cs ih =>
    have h := improve_spec (ys := y) hb
    have hr := ih (improve xs best y) h.1
    dsimp only [List.foldl_cons] at hr ⊢
    refine ⟨hr.1, hr.2.1.trans h.2.1, fun ys hys he => ?_⟩
    rcases List.mem_cons.mp hys with rfl | hm
    · exact hr.2.1.trans (h.2.2 he)
    · exact hr.2.2 ys hm he

private def shortest (xs : Shifts) : Shifts :=
  (candidates xs).foldl (improve xs) xs

private theorem shortest_spec (xs : Shifts) :
    equivalent xs (shortest xs) ∧ ∀ ys, equivalent xs ys → (shortest xs).length ≤ ys.length := by
  have h := fold_spec xs (candidates xs) xs (fun _ _ _ _ => rfl)
  refine ⟨h.1, fun ys he => ?_⟩
  by_cases hl : ys.length ≤ xs.length
  · exact h.2.2 ys (mem_candidates he hl) he
  · exact h.2.1.trans (by omega)

open Primrec

private theorem prim_maxShift : Primrec maxShift :=
  list_foldr .id (const 0)
    ((nat_max.comp (nat_max.comp (fst.comp fst) (snd.comp fst)) snd).comp snd).to₂

private theorem prim_factorial : Primrec Nat.factorial := by
  refine (nat_rec₁ 1 (nat_mul.comp₂ (succ.comp₂ Primrec₂.left) Primrec₂.right)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ, ← ih]

private theorem prim_choose : Primrec₂ Nat.choose := by
  have hdiv : Primrec (fun p : ℕ × ℕ => p.1.factorial /
      (p.2.factorial * (p.1 - p.2).factorial)) :=
    nat_div.comp (prim_factorial.comp fst)
      (nat_mul.comp (prim_factorial.comp snd) (prim_factorial.comp (nat_sub.comp fst snd)))
  refine (Primrec.ite (nat_le.comp snd fst) hdiv (const 0)).to₂.of_eq ?_
  intro n k
  by_cases hk : k ≤ n
  · exact (if_pos hk).trans (Nat.choose_eq_factorial_div_factorial hk).symm
  · exact (if_neg hk).trans (Nat.choose_eq_zero_of_lt (by omega)).symm

private theorem prim_sum : Primrec (List.sum : List ℕ → ℕ) :=
  list_foldr .id (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂

private theorem prim_binomialSum :
    Primrec₂ (fun (sr : ℕ × ℕ) xs => binomialSum xs sr.1 sr.2) := by
  change Primrec (fun p : (ℕ × ℕ) × Shifts => binomialSum p.2 p.1.1 p.1.2)
  exact prim_sum.comp (list_map snd
    (prim_choose.comp
      (nat_sub.comp (fst.comp (fst.comp fst)) (fst.comp snd))
      (nat_sub.comp (snd.comp (fst.comp fst)) (snd.comp snd))).to₂)

private theorem prim_rowSample : Primrec₂ rowSample := by
  change Primrec (fun p : Shifts × ℕ => rowSample p.1 p.2)
  exact list_map (list_range.comp (succ.comp (nat_add.comp snd snd)))
    (prim_binomialSum.comp
      (pair (nat_add.comp (snd.comp fst) (snd.comp fst)) (nat_add.comp (snd.comp fst) snd))
      (fst.comp fst)).to₂

private theorem prim_commonShift : Primrec₂ commonShift :=
  nat_max.comp₂ (prim_maxShift.comp₂ Primrec₂.left) (prim_maxShift.comp₂ Primrec₂.right)

private theorem prim_sampleEq : PrimrecRel sampleEq :=
  Primrec.eq.comp₂ (prim_rowSample.comp₂ Primrec₂.left prim_commonShift)
    (prim_rowSample.comp₂ Primrec₂.right prim_commonShift)

private theorem prim_searchBound : Primrec searchBound :=
  nat_add.comp (nat_add.comp prim_maxShift prim_maxShift)
    (nat_mul.comp list_length list_length)

private theorem prim_alphabet : Primrec alphabet :=
  list_flatMap (list_range.comp succ)
    (list_map (list_range.comp (succ.comp fst)) (pair (snd.comp fst) snd).to₂).to₂

private theorem prim_listsOfLength : Primrec₂ listsOfLength := by
  have hstep : Primrec₂ (fun (letters : Shifts) (p : ℕ × List Shifts) =>
      letters.flatMap (fun a => p.2.map (List.cons a))) :=
    (list_flatMap fst (list_map (snd.comp (snd.comp fst))
      (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  refine (nat_rec' snd (const [[]]) (hstep.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)).to₂.of_eq ?_
  intro letters n
  induction n with
  | zero => rfl
  | succ n ih => simp only [listsOfLength, ← ih]

private theorem prim_candidates : Primrec candidates :=
  list_flatMap (list_range.comp (succ.comp list_length))
    (prim_listsOfLength.comp₂ ((prim_alphabet.comp prim_searchBound).comp₂ Primrec₂.left) Primrec₂.right)

private theorem prim_improve :
    Primrec₂ (fun (xs : Shifts) (p : Shifts × Shifts) => improve xs p.1 p.2) := by
  change Primrec (fun p : Shifts × (Shifts × Shifts) => improve p.1 p.2.1 p.2.2)
  exact Primrec.ite
    ((nat_lt.comp (list_length.comp (snd.comp snd)) (list_length.comp (fst.comp snd))).and
      (prim_sampleEq.comp fst (snd.comp snd))) (snd.comp snd) (fst.comp snd)

private theorem prim_shortest : Primrec shortest :=
  list_foldl prim_candidates .id prim_improve

end OMA.S_mo_187854

theorem OMA.solution : type_of% @OMA.S_mo_187854.main :=
  ⟨OMA.S_mo_187854.shortest, OMA.S_mo_187854.prim_shortest.to_comp,
    OMA.S_mo_187854.shortest_spec⟩
