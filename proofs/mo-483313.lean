import OMAStatements.S_mo_483313
import Mathlib

namespace OMA.P_mo_483313

open OMA.S_mo_483313

lemma polyMul_length_le (p q : List ℕ) (hq : q ≠ []) :
    (polyMul p q).length = if p.isEmpty then 0 else p.length + q.length - 1 := by
  induction p with
  | nil => simp [polyMul]
  | cons a as ih =>
    have hqp : 1 ≤ q.length := List.length_pos_of_ne_nil hq
    cases as with
    | nil =>
      simp [polyMul]; omega
    | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih
      conv_lhs => rw [polyMul]
      simp only [List.length_zipWith, List.length_append, List.length_map, List.length_replicate,
        List.length_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      omega

lemma zipWith_add_getD (u v : List ℕ) (k : ℕ) :
    (List.zipWith (· + ·) (u ++ List.replicate (v.length - u.length) 0)
      (v ++ List.replicate (u.length - v.length) 0)).getD k 0 = u.getD k 0 + v.getD k 0 := by
  have hlu : (u ++ List.replicate (v.length - u.length) 0).length = max u.length v.length := by
    simp; omega
  have hlv : (v ++ List.replicate (u.length - v.length) 0).length = max u.length v.length := by
    simp; omega
  have hget : ∀ (w : List ℕ) (m i : ℕ), (w ++ List.replicate m 0).getD i 0 = w.getD i 0 := by
    intro w m i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases h : i < w.length
    · simp [h]
    · simp only [h, ↓reduceIte, List.getElem?_replicate, List.getElem?_eq_none (by omega : w.length ≤ i)]
      split_ifs <;> rfl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hk : k < max u.length v.length
  · have h1 : (u ++ List.replicate (v.length - u.length) 0)[k]? =
        some ((u ++ List.replicate (v.length - u.length) 0).getD k 0) := by
      rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    have h2 : (v ++ List.replicate (u.length - v.length) 0)[k]? =
        some ((v ++ List.replicate (u.length - v.length) 0).getD k 0) := by
      rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    rw [h1, h2]
    simpa [List.getD_eq_getElem?_getD] using
      congrArg₂ (· + ·) (hget u (v.length - u.length) k) (hget v (u.length - v.length) k)
  · have h1 : (u ++ List.replicate (v.length - u.length) 0)[k]? = none :=
      List.getElem?_eq_none (by omega)
    have h2 : (v ++ List.replicate (u.length - v.length) 0)[k]? = none :=
      List.getElem?_eq_none (by omega)
    have hu : u[k]? = none := List.getElem?_eq_none (by omega)
    have hv : v[k]? = none := List.getElem?_eq_none (by omega)
    simp [h1, h2, hu, hv]

lemma coeff_polyMul (p q : List ℕ) (k : ℕ) :
    coeff (polyMul p q) k = ∑ i ∈ Finset.range (k + 1), coeff p i * coeff q (k - i) := by
  induction p generalizing k with
  | nil => simp [polyMul, coeff]
  | cons a as ih =>
    simp only [polyMul, coeff, zipWith_add_getD]
    have hmap : (q.map (a * ·)).getD k 0 = a * q.getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases q[k]? <;> simp
    rw [hmap, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, Nat.sub_zero, add_comm (a * q.getD k 0)]
    congr 1
    cases k with
    | zero => simp
    | succ m =>
      simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact ih m

lemma coeff_truncFactor (d m k : ℕ) :
    coeff (truncFactor d m) k = if k ≤ m * d ∧ k % d = 0 then 1 else 0 := by
  simp only [coeff, truncFactor, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h1 : k < m * d + 1
  · simp only [h1, ↓reduceDIte, Option.getD_some]
    congr 1; exact propext ⟨fun h => ⟨Nat.le_of_lt_succ h1, h⟩, fun h => h.2⟩
  · simp only [h1, ↓reduceDIte, Option.getD_none]
    have : ¬(k ≤ m * d ∧ k % d = 0) := fun h => h1 (by omega)
    simp [this]

lemma coeff_extFactor (d k : ℕ) (hd : 0 < d) :
    coeff (extFactor d) k = if k = 0 ∨ k = d then 1 else 0 := by
  rw [extFactor, coeff_truncFactor]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hdd : k = d
    · subst hdd; simp
    · have hnot : ¬(k ≤ 1 * d ∧ k % d = 0) := by
        rintro ⟨hle, hmod⟩
        have hlt : k < d := by omega
        rw [Nat.mod_eq_of_lt hlt] at hmod
        exact h0 hmod
      have hnot' : ¬(k ≤ d ∧ k % d = 0) := by simpa [one_mul] using hnot
      simp [h0, hdd, hnot']

lemma coeff_mul_ext (d : ℕ) (hd : 0 < d) (q : List ℕ) (k : ℕ) :
    coeff (polyMul (extFactor d) q) k = coeff q k + if d ≤ k then coeff q (k - d) else 0 := by
  rw [coeff_polyMul]
  have he : ∀ i : ℕ, coeff (extFactor d) i * coeff q (k - i) =
      if i = 0 ∨ i = d then coeff q (k - i) else 0 := by
    intro i; rw [coeff_extFactor d i hd]; split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  by_cases hdk : d ≤ k
  · have hset : (Finset.range (k + 1)).filter (fun i => i = 0 ∨ i = d) = {0, d} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_pair (by omega), if_pos hdk, Nat.sub_zero]
  · have hset : (Finset.range (k + 1)).filter (fun i => i = 0 ∨ i = d) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_singleton, if_neg hdk, Nat.sub_zero, add_zero]

lemma coeff_mul_trunc3 (q : List ℕ) (k : ℕ) :
    coeff (polyMul (truncFactor 3 3) q) k =
      coeff q k + (if 3 ≤ k then coeff q (k - 3) else 0) +
      (if 6 ≤ k then coeff q (k - 6) else 0) + (if 9 ≤ k then coeff q (k - 9) else 0) := by
  rw [coeff_polyMul]
  have he : ∀ i : ℕ, coeff (truncFactor 3 3) i * coeff q (k - i) =
      (if i = 0 then coeff q (k - i) else 0) + (if i = 3 then coeff q (k - i) else 0) +
      (if i = 6 then coeff q (k - i) else 0) + (if i = 9 then coeff q (k - i) else 0) := by
    intro i; rw [coeff_truncFactor]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h3 : i = 3
      · subst h3; simp
      · by_cases h6 : i = 6
        · subst h6; simp
        · by_cases h9 : i = 9
          · subst h9; simp
          · have : ¬(i ≤ 3 * 3 ∧ i % 3 = 0) := by omega
            simp [h0, h3, h6, h9, this]
  simp_rw [he, Finset.sum_add_distrib]
  have hs : ∀ m : ℕ, (∑ i ∈ Finset.range (k + 1), if i = m then coeff q (k - i) else 0) =
      if m ≤ k then coeff q (k - m) else 0 := by
    intro m; rw [Finset.sum_ite_eq']
    split_ifs with h1 h2
    · rfl
    · exfalso; rw [Finset.mem_range] at h1; omega
    · exfalso; exact h1 (Finset.mem_range.mpr (by omega))
    · rfl
  rw [hs 0, hs 3, hs 6, hs 9]
  simp

lemma coeff_mul_trunc8 (q : List ℕ) (k : ℕ) :
    coeff (polyMul (truncFactor 8 2) q) k =
      coeff q k + (if 8 ≤ k then coeff q (k - 8) else 0) +
      (if 16 ≤ k then coeff q (k - 16) else 0) := by
  rw [coeff_polyMul]
  have he : ∀ i : ℕ, coeff (truncFactor 8 2) i * coeff q (k - i) =
      (if i = 0 then coeff q (k - i) else 0) + (if i = 8 then coeff q (k - i) else 0) +
      (if i = 16 then coeff q (k - i) else 0) := by
    intro i; rw [coeff_truncFactor]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h8 : i = 8
      · subst h8; simp
      · by_cases h16 : i = 16
        · subst h16; simp
        · have : ¬(i ≤ 2 * 8 ∧ i % 8 = 0) := by omega
          simp [h0, h8, h16, this]
  simp_rw [he, Finset.sum_add_distrib]
  have hs : ∀ m : ℕ, (∑ i ∈ Finset.range (k + 1), if i = m then coeff q (k - i) else 0) =
      if m ≤ k then coeff q (k - m) else 0 := by
    intro m; rw [Finset.sum_ite_eq']
    split_ifs with h1 h2
    · rfl
    · exfalso; rw [Finset.mem_range] at h1; omega
    · exfalso; exact h1 (Finset.mem_range.mpr (by omega))
    · rfl
  rw [hs 0, hs 8, hs 16]
  simp

def bQ (k : ℕ) : ℕ :=
  (if k = 0 ∨ k = 3 then 1 else 0) + (if k = 11 ∨ k = 14 then 1 else 0)

def qBase (k : ℕ) : ℕ :=
  (if k = 0 ∨ k = 23 then 1 else 0)

def qF (k : ℕ) : ℕ :=
  let f1 (j : ℕ) := (if j = 0 ∨ j = 23 then 1 else 0)
  let f2 (j : ℕ) := f1 j + if 15 ≤ j then f1 (j - 15) else 0
  let f3 (j : ℕ) := f2 j + if 11 ≤ j then f2 (j - 11) else 0
  f3 k + if 3 ≤ k then f3 (k - 3) else 0

def f2F (k : ℕ) : ℕ :=
  let f1 (j : ℕ) := (if j = 0 ∨ j = 23 then 1 else 0)
  let f2 (j : ℕ) := f1 j + if 15 ≤ j then f1 (j - 15) else 0
  let f3 (j : ℕ) := f2 j + if 5 ≤ j then f2 (j - 5) else 0
  f3 k + (if 3 ≤ k then f3 (k - 3) else 0) +
    (if 6 ≤ k then f3 (k - 6) else 0) + (if 9 ≤ k then f3 (k - 9) else 0)

def f3F (k : ℕ) : ℕ :=
  let f1 (j : ℕ) := (if j = 0 ∨ j = 15 then 1 else 0)
  let f2 (j : ℕ) := f1 j + if 11 ≤ j then f1 (j - 11) else 0
  let f3 (j : ℕ) := f2 j + if 7 ≤ j then f2 (j - 7) else 0
  let f4 (j : ℕ) := f3 j + if 3 ≤ j then f3 (j - 3) else 0
  f4 k + (if 8 ≤ k then f4 (k - 8) else 0) + (if 16 ≤ k then f4 (k - 16) else 0)

lemma coeff_poincQ (k : ℕ) : coeff poincQ k = qF k := by
  simp only [poincQ, qF]
  simp only [coeff_mul_ext 3 (by omega), coeff_mul_ext 11 (by omega), coeff_mul_ext 15 (by omega),
    coeff_extFactor 23 _ (by omega)]

lemma coeff_poincF2 (k : ℕ) : coeff poincF2 k = f2F k := by
  simp only [poincF2, f2F]
  rw [coeff_mul_trunc3]
  simp only [coeff_mul_ext 5 (by omega), coeff_mul_ext 15 (by omega), coeff_extFactor 23 _ (by omega)]

lemma coeff_poincF3 (k : ℕ) : coeff poincF3 k = f3F k := by
  simp only [poincF3, poincSpin9F3, f3F]
  rw [coeff_mul_trunc8]
  simp only [coeff_mul_ext 3 (by omega), coeff_mul_ext 7 (by omega),
    coeff_mul_ext 11 (by omega), coeff_extFactor 15 _ (by omega)]

lemma len_poincQ : poincQ.length = 53 := by
  have h1 : (extFactor 23).length = 24 := by simp [extFactor, truncFactor]
  have h2 : (extFactor 15).length = 16 := by simp [extFactor, truncFactor]
  have h3 : (extFactor 11).length = 12 := by simp [extFactor, truncFactor]
  have h4 : (extFactor 3).length = 4 := by simp [extFactor, truncFactor]
  have hne : ∀ d, extFactor d ≠ [] := fun d => by intro h; simp [extFactor, truncFactor] at h
  have he : ∀ d, (extFactor d).isEmpty = false := fun d => by simp [extFactor, truncFactor]
  have h15_23 : (polyMul (extFactor 15) (extFactor 23)).length = 39 := by
    rw [polyMul_length_le _ _ (hne 23), he, if_neg Bool.false_ne_true, h2, h1]
  have h11 : (polyMul (extFactor 11) (polyMul (extFactor 15) (extFactor 23))).length = 50 := by
    rw [polyMul_length_le _ _ (by intro h; simp [h] at h15_23), he, if_neg Bool.false_ne_true, h3, h15_23]
  simp only [poincQ]
  rw [polyMul_length_le _ _ (by intro h; simp [h] at h11), he, if_neg Bool.false_ne_true, h4, h11]

lemma len_poincF2 : poincF2.length = 53 := by
  have h1 : (extFactor 23).length = 24 := by simp [extFactor, truncFactor]
  have h2 : (extFactor 15).length = 16 := by simp [extFactor, truncFactor]
  have h3 : (extFactor 5).length = 6 := by simp [extFactor, truncFactor]
  have h4 : (truncFactor 3 3).length = 10 := by simp [truncFactor]
  have hne : ∀ d, extFactor d ≠ [] := fun d => by intro h; simp [extFactor, truncFactor] at h
  have he : ∀ d, (extFactor d).isEmpty = false := fun d => by simp [extFactor, truncFactor]
  have h15_23 : (polyMul (extFactor 15) (extFactor 23)).length = 39 := by
    rw [polyMul_length_le _ _ (hne 23), he, if_neg Bool.false_ne_true, h2, h1]
  have h5 : (polyMul (extFactor 5) (polyMul (extFactor 15) (extFactor 23))).length = 44 := by
    rw [polyMul_length_le _ _ (by intro h; simp [h] at h15_23), he, if_neg Bool.false_ne_true, h3, h15_23]
  simp only [poincF2]
  rw [polyMul_length_le _ _ (by intro h; simp [h] at h5), show (truncFactor 3 3).isEmpty = false by simp [truncFactor],
    if_neg Bool.false_ne_true, h4, h5]

lemma len_spin9 : poincSpin9F3.length = 37 := by
  have h1 : (extFactor 15).length = 16 := by simp [extFactor, truncFactor]
  have h2 : (extFactor 11).length = 12 := by simp [extFactor, truncFactor]
  have h3 : (extFactor 7).length = 8 := by simp [extFactor, truncFactor]
  have h4 : (extFactor 3).length = 4 := by simp [extFactor, truncFactor]
  have hne : ∀ d, extFactor d ≠ [] := fun d => by intro h; simp [extFactor, truncFactor] at h
  have he : ∀ d, (extFactor d).isEmpty = false := fun d => by simp [extFactor, truncFactor]
  have h11_15 : (polyMul (extFactor 11) (extFactor 15)).length = 27 := by
    rw [polyMul_length_le _ _ (hne 15), he, if_neg Bool.false_ne_true, h2, h1]
  have h7 : (polyMul (extFactor 7) (polyMul (extFactor 11) (extFactor 15))).length = 34 := by
    rw [polyMul_length_le _ _ (by intro h; simp [h] at h11_15), he, if_neg Bool.false_ne_true, h3, h11_15]
  simp only [poincSpin9F3]
  rw [polyMul_length_le _ _ (by intro h; simp [h] at h7), he, if_neg Bool.false_ne_true, h4, h7]

lemma len_poincF3 : poincF3.length = 53 := by
  have h4 : (truncFactor 8 2).length = 17 := by simp [truncFactor]
  simp only [poincF3]
  rw [polyMul_length_le _ _ (by intro h; have hl := len_spin9; simp [h] at hl)]
  simp [h4, len_spin9, truncFactor]

lemma list_sum_eq_finset (p : List ℕ) : p.sum = ∑ k : Fin p.length, coeff p k.val := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      coeff, List.getD_cons_zero, List.getD_cons_succ, ih]

lemma poincQ_sum : ∑ k : Fin 53, qF k.val = 16 := by decide
lemma poincF2_sum : ∑ k : Fin 53, f2F k.val = 32 := by decide
lemma poincF3_sum : ∑ k : Fin 53, f3F k.val = 48 := by decide
lemma poincQ_chi : ∑ k : Fin 53, (-1 : ℤ) ^ k.val * (qF k.val : ℤ) = 0 := by decide
lemma poincF2_chi : ∑ k : Fin 53, (-1 : ℤ) ^ k.val * (f2F k.val : ℤ) = 0 := by decide
lemma poincF3_chi : ∑ k : Fin 53, (-1 : ℤ) ^ k.val * (f3F k.val : ℤ) = 0 := by decide
lemma pd_all : ∀ k : Fin 53, qF k.val = qF (52 - k.val) ∧ f2F k.val = f2F (52 - k.val) ∧ f3F k.val = f3F (52 - k.val) := by decide
lemma uct_all : ∀ k : Fin 53, qF k.val ≤ f2F k.val ∧ qF k.val ≤ f3F k.val := by decide
lemma max_sum_eq : ∑ k : Fin 53, max (f2F k.val) (f3F k.val) = 58 := by decide
lemma f2_gt_f3_card : (Finset.univ.filter fun k : Fin 53 => f3F k.val < f2F k.val).card = 10 := by decide

lemma polyMul_sum (p q : List ℕ) : (polyMul p q).sum = p.sum * q.sum := by
  induction p with
  | nil => simp [polyMul]
  | cons a as ih =>
    simp only [polyMul, List.sum_cons, add_mul, ih]
    have hzip : ∀ u v : List ℕ,
        (List.zipWith (· + ·) (u ++ List.replicate (v.length - u.length) 0)
          (v ++ List.replicate (u.length - v.length) 0)).sum = u.sum + v.sum := by
      intro u v
      have hlen1 : (u ++ List.replicate (v.length - u.length) 0).length = max u.length v.length := by simp; omega
      have hlen2 : (v ++ List.replicate (u.length - v.length) 0).length = max u.length v.length := by simp; omega
      have hsum_zip : ∀ x y : List ℕ, x.length = y.length →
          (List.zipWith (· + ·) x y).sum = x.sum + y.sum := by
        intro x y hxy
        induction x generalizing y with
        | nil => cases y <;> simp_all
        | cons x0 xs ihx =>
          cases y with
          | nil => simp at hxy
          | cons y0 ys =>
            simp only [List.zipWith_cons_cons, List.sum_cons]
            rw [ihx ys (by simpa using hxy)]; omega
      rw [hsum_zip _ _ (by omega)]
      simp [List.sum_append, List.sum_replicate]
    rw [hzip, List.sum_cons, zero_add, List.sum_map_mul_left, List.map_id', ih]

end OMA.P_mo_483313

open OMA.P_mo_483313 OMA.S_mo_483313 in
theorem OMA.solution : type_of% @OMA.S_mo_483313.main := by
  refine ⟨⟨len_poincQ, len_poincF2, len_poincF3⟩,
    ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [list_sum_eq_finset]
    have hre : ∀ (l : List ℕ) (n : ℕ) (hl : l.length = n),
        (∑ k : Fin l.length, coeff l k.val) = ∑ k : Fin n, coeff l k.val := fun l n hl => by
      subst hl; rfl
    rw [hre poincQ 53 len_poincQ]; simp_rw [coeff_poincQ]; exact poincQ_sum
  · rw [list_sum_eq_finset]
    have hre : ∀ (l : List ℕ) (n : ℕ) (hl : l.length = n),
        (∑ k : Fin l.length, coeff l k.val) = ∑ k : Fin n, coeff l k.val := fun l n hl => by
      subst hl; rfl
    rw [hre poincF2 53 len_poincF2]; simp_rw [coeff_poincF2]; exact poincF2_sum
  · rw [list_sum_eq_finset]
    have hre : ∀ (l : List ℕ) (n : ℕ) (hl : l.length = n),
        (∑ k : Fin l.length, coeff l k.val) = ∑ k : Fin n, coeff l k.val := fun l n hl => by
      subst hl; rfl
    rw [hre poincF3 53 len_poincF3]; simp_rw [coeff_poincF3]; exact poincF3_sum
  · rw [eulerChar, len_poincQ, ← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_poincQ]; exact poincQ_chi
  · rw [eulerChar, len_poincF2, ← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_poincF2]; exact poincF2_chi
  · rw [eulerChar, len_poincF3, ← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_poincF3]; exact poincF3_chi
  · intro k; simp_rw [coeff_poincQ, coeff_poincF2, coeff_poincF3]; exact pd_all k
  · intro k; simp_rw [coeff_poincQ, coeff_poincF2, coeff_poincF3]; exact uct_all k
  · intro c hc
    calc (58 : ℕ) = ∑ k : Fin 53, max (f2F k.val) (f3F k.val) := max_sum_eq.symm
      _ ≤ ∑ k : Fin 53, c k := Finset.sum_le_sum fun k _ => by
          rw [← coeff_poincF2, ← coeff_poincF3]; exact max_le (hc k).1 (hc k).2
  · simp_rw [coeff_poincF2, coeff_poincF3]; exact max_sum_eq
  · simp_rw [coeff_poincF2, coeff_poincF3]; exact f2_gt_f3_card
  · refine ⟨by decide, by decide, by omega, len_spin9, ?_⟩
    have hext : ∀ d, 0 < d → (extFactor d).sum = 2 := fun d hd => by
      rw [list_sum_eq_finset]
      have hl : (extFactor d).length = d + 1 := by simp [extFactor, truncFactor]
      have hre : ∀ (l : List ℕ) (n : ℕ) (hle : l.length = n),
          (∑ k : Fin l.length, coeff l k.val) = ∑ k : Fin n, coeff l k.val := fun l n hle => by
        subst hle; rfl
      rw [hre (extFactor d) (d + 1) hl]
      simp_rw [coeff_extFactor d _ hd]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have hset : (Finset.univ.filter fun x : Fin (d + 1) => x.val = 0 ∨ x.val = d) =
          {⟨0, Nat.succ_pos d⟩, ⟨d, Nat.lt_succ_self d⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
      rw [hset, Finset.card_pair (by intro h; have hv : (0 : ℕ) = d := congrArg Fin.val h; omega)]
    simp only [poincSpin9F3, polyMul_sum, hext 3 (by omega), hext 7 (by omega),
      hext 11 (by omega), hext 15 (by omega)]
