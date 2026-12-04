import OMAStatements.S_oeis_a265732
open OMA.S_oeis_a265732

private def oaCut (m x : ℕ) : Bool := decide (x ≤ m)

private lemma oa_bounds {b e m : ℕ} (hb : 2 ≤ b) (he : 2 ≤ e)
    (h : b ^ e ≤ m) : b ≤ Nat.sqrt m ∧ e ≤ Nat.log 2 m := by
  constructor
  · apply Nat.le_sqrt.mpr
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by omega) he).trans h
  · exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hb e).trans h)

private lemma oa_range_split {r R : ℕ} (h : r ≤ R) :
    List.range' 2 (R - 1) =
      List.range' 2 (r - 1) ++ List.range' (2 + (r - 1)) ((R - 1) - (r - 1)) := by
  have hh : r - 1 + (R - 1 - (r - 1)) = R - 1 := by omega
  simpa only [one_mul, hh] using
    (List.range'_append (s := 2) (m := r - 1) (n := (R - 1) - (r - 1))
      (step := 1)).symm

private lemma oa_filter_twice {m M : ℕ} (h : m ≤ M) (l : List ℕ) :
    (l.filter (oaCut M)).filter (oaCut m) = l.filter (oaCut m) := by
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hx : x ≤ m
  · simp [oaCut, hx, hx.trans h]
  · simp [oaCut, hx]

private lemma oa_bases {m M e : ℕ} (h : m ≤ M) (he : 2 ≤ e) :
    ((((List.range' 2 (Nat.sqrt M - 1)).map fun b => b ^ e).filter (oaCut M)).filter
        (oaCut m)) =
      ((List.range' 2 (Nat.sqrt m - 1)).map fun b => b ^ e).filter (oaCut m) := by
  rw [oa_filter_twice h, oa_range_split (Nat.sqrt_le_sqrt h), List.map_append,
    List.filter_append]
  suffices hh : ((List.range' (2 + (Nat.sqrt m - 1))
      ((Nat.sqrt M - 1) - (Nat.sqrt m - 1))).map fun b => b ^ e).filter (oaCut m) = [] by
    rw [hh, List.append_nil]
  apply List.filter_eq_nil_iff.mpr
  intro x hx hxm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  have hb' := (List.mem_range'_1.mp hb).1
  have hpow : b ^ e ≤ m := of_decide_eq_true hxm
  have hbound := (oa_bounds (by omega) he hpow).1
  omega

private lemma oa_powers_filter {m M : ℕ} (h : m ≤ M) :
    (powerValuesUpTo M).filter (oaCut m) = powerValuesUpTo m := by
  unfold powerValuesUpTo
  rw [List.filter_append, List.filter_flatMap]
  change ((if 1 ≤ M then [1] else []).filter (oaCut m)) ++
      (List.range' 2 (Nat.log 2 M - 1)).flatMap
        (fun e => ((((List.range' 2 (Nat.sqrt M - 1)).map fun b => b ^ e).filter
          (oaCut M)).filter (oaCut m))) =
    (if 1 ≤ m then [1] else []) ++
      (List.range' 2 (Nat.log 2 m - 1)).flatMap
        (fun e => ((List.range' 2 (Nat.sqrt m - 1)).map fun b => b ^ e).filter (oaCut m))
  have hone : (if 1 ≤ M then [1] else []).filter (oaCut m) =
      (if 1 ≤ m then [1] else []) := by
    by_cases hm : 1 ≤ m
    · simp [oaCut, hm, hm.trans h]
    · by_cases hM : 1 ≤ M <;> simp [oaCut, hm, hM]
  rw [hone, oa_range_split (Nat.log_mono_right h : Nat.log 2 m ≤ Nat.log 2 M),
    List.flatMap_append]
  congr 1
  have hdrop : (List.range' (2 + (Nat.log 2 m - 1))
      ((Nat.log 2 M - 1) - (Nat.log 2 m - 1))).flatMap
      (fun e => ((((List.range' 2 (Nat.sqrt M - 1)).map fun b => b ^ e).filter
          (oaCut M)).filter (oaCut m))) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro e he
    rw [oa_filter_twice h]
    apply List.filter_eq_nil_iff.mpr
    intro x hx hxm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hb' := (List.mem_range'_1.mp hb).1
    have he' := (List.mem_range'_1.mp he).1
    have hpow : b ^ e ≤ m := of_decide_eq_true hxm
    have hbound := (oa_bounds hb' (by omega) hpow).2
    omega
  rw [hdrop, List.append_nil]
  apply List.flatMap_congr
  intro e he
  exact oa_bases h (List.mem_range'_1.mp he).1

private def oaRow (w : ℕ → ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  l.flatMap fun y => List.replicate (w (x + y)) (x + y)

private def oaPairs (w : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  l.tails.flatMap fun t =>
    match t with
    | [] => []
    | x :: _ => oaRow w x t

private lemma oa_pairs_cons (w : ℕ → ℕ) (x : ℕ) (l : List ℕ) :
    oaPairs w (x :: l) = oaRow w x (x :: l) ++ oaPairs w l := by
  simp only [oaPairs, List.tails_cons, List.flatMap_cons]

private lemma oa_row_filter (m : ℕ) (w v : ℕ → ℕ)
    (hw : ∀ z ≤ m, w z = v z) (hv : ∀ z, ¬ z ≤ m → v z = 0) (x : ℕ) (l : List ℕ) :
    (oaRow w x l).filter (oaCut m) =
      if x ≤ m then oaRow v x (l.filter (oaCut m)) else [] := by
  induction l with
  | nil => simp [oaRow]
  | cons y l ih =>
    simp only [oaRow, List.flatMap_cons, List.filter_append, List.filter_replicate]
    change (if oaCut m (x + y) = true then List.replicate (w (x + y)) (x + y) else []) ++
      (oaRow w x l).filter (oaCut m) = _
    rw [ih]
    by_cases hx : x ≤ m
    · by_cases hy : y ≤ m
      · rw [List.filter_cons_of_pos (show oaCut m y = true from decide_eq_true hy)]
        by_cases hxy : x + y ≤ m
        · simp [hx, oaCut, hxy, oaRow, hw _ hxy]
        · simp [hx, oaCut, hxy, oaRow, hv _ hxy]
      · rw [List.filter_cons_of_neg (show ¬ oaCut m y = true by simpa [oaCut] using hy)]
        have hxy : ¬ x + y ≤ m := by omega
        simp [hx, oaCut, hxy, oaRow]
    · have hxy : ¬ x + y ≤ m := by omega
      simp [hx, oaCut, hxy]

private lemma oa_pairs_filter (m : ℕ) (w v : ℕ → ℕ)
    (hw : ∀ z ≤ m, w z = v z) (hv : ∀ z, ¬ z ≤ m → v z = 0) (l : List ℕ) :
    (oaPairs w l).filter (oaCut m) = oaPairs v (l.filter (oaCut m)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [oa_pairs_cons, List.filter_append, ih, oa_row_filter m w v hw hv]
    by_cases hx : x ≤ m
    · rw [List.filter_cons_of_pos (show oaCut m x = true from decide_eq_true hx),
        oa_pairs_cons]
      simp only [hx, if_true]
    · rw [List.filter_cons_of_neg (show ¬ oaCut m x = true by simpa [oaCut] using hx)]
      simp [hx]

private lemma oa_sorted (l : List ℕ) : l.mergeSort.Pairwise (· ≤ ·) := by
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by
        intro a b c
        simp only [decide_eq_true_eq]
        exact Nat.le_trans)
      (by
        intro a b
        rcases Nat.le_total a b with h | h <;> simp [h]) l)

private lemma oa_terms_filter {m M : ℕ} (h : m ≤ M) :
    (termsUpTo M).filter (oaCut m) = termsUpTo m := by
  change ((oaPairs (fun z => (powerValuesUpTo M).count z) (powerValuesUpTo M)).mergeSort).filter
    (oaCut m) = (oaPairs (fun z => (powerValuesUpTo m).count z) (powerValuesUpTo m)).mergeSort
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · intro a b _ _ hab hba
    exact Nat.le_antisymm hab hba
  · exact (oa_sorted _).filter _
  · exact oa_sorted _
  · apply List.Perm.trans _ (List.mergeSort_perm _ _).symm
    have hp := (List.mergeSort_perm (oaPairs (fun z => (powerValuesUpTo M).count z)
      (powerValuesUpTo M)) (fun a b => decide (a ≤ b))).filter (oaCut m)
    refine hp.trans (List.Perm.of_eq ?_)
    have hf := oa_powers_filter h
    have hw : ∀ z ≤ m, (powerValuesUpTo M).count z = (powerValuesUpTo m).count z := by
      intro z hz
      rw [← hf]
      exact (List.count_filter (p := oaCut m) (decide_eq_true hz)).symm
    have hv : ∀ z, ¬ z ≤ m → (powerValuesUpTo m).count z = 0 := by
      intro z hz
      apply Nat.eq_zero_of_not_pos
      intro hc
      have hm := List.count_pos_iff.mp hc
      rw [← hf] at hm
      exact hz (of_decide_eq_true (List.mem_filter.mp hm).2)
    rw [oa_pairs_filter m _ _ hw hv, hf]

private lemma oa_get_filter (m : ℕ) (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (i : ℕ) :
    (l.filter (oaCut m))[i]? = (l[i]?).filter (oaCut m) := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x l ih =>
    obtain ⟨hxl, hl⟩ := List.pairwise_cons.mp hs
    by_cases hx : x ≤ m
    · rw [List.filter_cons_of_pos (show oaCut m x = true from decide_eq_true hx)]
      cases i with
      | zero => simp [Option.filter_some, oaCut, hx]
      | succ i => simpa only [List.getElem?_cons_succ] using ih hl i
    · have hn : ∀ z ∈ x :: l, ¬ z ≤ m := by
        intro z hz hzm
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx hzm
        · exact hx ((hxl z hz).trans hzm)
      have hnil : (x :: l).filter (oaCut m) = [] :=
        List.filter_eq_nil_iff.mpr fun z hz hzm => hn z hz (of_decide_eq_true hzm)
      rw [hnil]
      cases hget : (x :: l)[i]? with
      | none => simp
      | some z =>
        have hz : z ∈ x :: l := List.mem_iff_getElem?.mpr ⟨i, hget⟩
        simp [Option.filter_some, oaCut, hn z hz]

private lemma oa_terms_get {m M : ℕ} (h : m ≤ M) (i : ℕ) :
    (termsUpTo m)[i]? = ((termsUpTo M)[i]?).filter (oaCut m) := by
  rw [← oa_terms_filter h]
  apply oa_get_filter
  exact oa_sorted _

private lemma oa_pow_mem {b e m : ℕ} (hb : 2 ≤ b) (he : 2 ≤ e)
    (h : b ^ e ≤ m) : b ^ e ∈ powerValuesUpTo m := by
  obtain ⟨hbs, hel⟩ := oa_bounds hb he h
  unfold powerValuesUpTo
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨e, List.mem_range'_1.mpr ⟨he, by omega⟩, ?_⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨b, List.mem_range'_1.mpr ⟨hb, by omega⟩, rfl⟩, decide_eq_true h⟩

private lemma oa_double_mem {m x : ℕ} (hx : x ∈ powerValuesUpTo m)
    (hy : x + x ∈ powerValuesUpTo m) : x + x ∈ termsUpTo m := by
  change x + x ∈ (oaPairs (fun z => (powerValuesUpTo m).count z) (powerValuesUpTo m)).mergeSort
  apply (List.mergeSort_perm _ _).mem_iff.mpr
  obtain ⟨s, t, ht⟩ := List.mem_iff_append.mp hx
  apply List.mem_flatMap.mpr
  refine ⟨x :: t, (List.mem_tails _ _).mpr ?_, ?_⟩
  · rw [ht]
    exact List.suffix_append s (x :: t)
  · apply List.mem_flatMap.mpr
    exact ⟨x, by simp, List.mem_replicate.mpr ⟨Nat.ne_of_gt (List.count_pos_iff.mpr hy), rfl⟩⟩

private lemma oa_exists_index (i : ℕ) : ∃ M a : ℕ, (termsUpTo M)[i]? = some a := by
  let M := (2 : ℕ) ^ (i + 3)
  let f : ℕ → ℕ := fun j => 2 ^ (j + 3)
  have hsub : (Finset.range (i + 1)).image f ⊆ (termsUpTo M).toFinset := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hji := Finset.mem_range.mp hj
    have hh : f j ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
    have hd : (2 : ℕ) ^ (j + 2) + 2 ^ (j + 2) = f j := by
      calc
        (2 : ℕ) ^ (j + 2) + 2 ^ (j + 2) = 2 ^ (j + 2) * 2 := (Nat.mul_two _).symm
        _ = f j := (pow_succ 2 (j + 2)).symm
    have hhalf : (2 : ℕ) ^ (j + 2) ≤ M := by omega
    apply List.mem_toFinset.mpr
    rw [← hd]
    apply oa_double_mem (oa_pow_mem (by decide) (by omega) hhalf)
    rw [hd]
    exact oa_pow_mem (b := 2) (e := j + 3) (by decide) (by omega) hh
  have hc := Finset.card_le_card hsub
  have hf : Function.Injective f := by
    intro j k hjk
    have h' := (Nat.pow_right_injective (a := 2) (by decide)) hjk
    omega
  rw [Finset.card_image_of_injective _ hf, Finset.card_range] at hc
  have hi : i < (termsUpTo M).length := by
    have := List.toFinset_card_le (l := termsUpTo M)
    omega
  exact ⟨M, _, List.getElem?_eq_getElem hi⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a265732.main := by
  classical
  choose M a ha using oa_exists_index
  refine ⟨fun n => a (n - 1), ?_⟩
  intro n m _
  let i := n - 1
  change (termsUpTo m)[i]? = if a i ≤ m then some (a i) else none
  rcases Nat.le_total m (M i) with h | h
  · rw [oa_terms_get h, ha i]
    simp [oaCut, Option.filter_some]
  · have hc := oa_terms_get h i
    rw [ha i] at hc
    cases hb : (termsUpTo m)[i]? with
    | none => simp [hb] at hc
    | some b =>
      rw [hb] at hc
      by_cases hbM : b ≤ M i
      · have heq : a i = b := by simpa [oaCut, Option.filter_some, hbM] using hc
        simp [heq, hbM.trans h]
      · simp [oaCut, Option.filter_some, hbM] at hc
