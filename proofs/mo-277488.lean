import OMAStatements.S_mo_277488

open OMA.S_mo_277488

private def orderCode {n : ℕ} (p : Permutation n) (xy : Fin (n + 1) × Fin (n + 1)) : Bool :=
  decide (xy.1 < xy.2 ∧ p.symm xy.1 < p.symm xy.2)

private def orderDist {n : ℕ} (p q : Permutation n) : ℕ :=
  hammingDist (orderCode p) (orderCode q)

private lemma swap_order {n : ℕ} (i : Fin n) (x y : Fin (n + 1))
    (h₁ : ¬ (x = i.castSucc ∧ y = i.succ)) (h₂ : ¬ (x = i.succ ∧ y = i.castSucc)) :
    adjacentSwap i x < adjacentSwap i y ↔ x < y := by
  simp only [adjacentSwap, Equiv.swap_apply_def]
  split_ifs <;>
    simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma symm_mul_swap {n : ℕ} (p : Permutation n) (i : Fin n) (x : Fin (n + 1)) :
    (p * adjacentSwap i).symm x = adjacentSwap i (p.symm x) := rfl

private def swapPair {n : ℕ} (p : Permutation n) (i : Fin n) :
    Fin (n + 1) × Fin (n + 1) :=
  if p i.castSucc < p i.succ then (p i.castSucc, p i.succ) else (p i.succ, p i.castSucc)

-- An adjacent transposition changes the relative order of just the two exchanged letters.
private lemma orderCode_swap {n : ℕ} (p : Permutation n) (i : Fin n)
    (xy : Fin (n + 1) × Fin (n + 1)) :
    orderCode (p * adjacentSwap i) xy =
      if xy = swapPair p i then !orderCode p xy else orderCode p xy := by
  have hi : i.castSucc < i.succ := by exact Nat.lt_succ_self _
  have hn : p i.castSucc ≠ p i.succ := fun h => hi.ne (p.injective h)
  rcases xy with ⟨x, y⟩
  have hp (z : Fin (n + 1)) (j : Fin (n + 1)) : p.symm z = j ↔ z = p j := by
    constructor
    · intro h
      rw [← h, p.apply_symm_apply]
    · rintro rfl
      exact p.symm_apply_apply j
  by_cases hxy : x < y
  · rcases lt_or_gt_of_ne hn with h | h
    · by_cases he : (x,y) = (p i.castSucc, p i.succ)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        simp only [orderCode, symm_mul_swap]
        simp [swapPair, h, adjacentSwap, hi, hi.le]
      · have h₁ : ¬ (p.symm x = i.castSucc ∧ p.symm y = i.succ) := by
          simpa only [hp, Prod.mk.injEq] using he
        have h₂ : ¬ (p.symm x = i.succ ∧ p.symm y = i.castSucc) := by
          simp only [hp]
          rintro ⟨rfl, rfl⟩
          exact h.not_gt hxy
        simp [swapPair, h, he, orderCode, symm_mul_swap, swap_order i _ _ h₁ h₂]
    · by_cases he : (x,y) = (p i.succ, p i.castSucc)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        simp only [orderCode, symm_mul_swap]
        simp [swapPair, h.not_gt, h, adjacentSwap, hi, hi.le]
      · have h₁ : ¬ (p.symm x = i.castSucc ∧ p.symm y = i.succ) := by
          simp only [hp]
          rintro ⟨rfl, rfl⟩
          exact h.not_gt hxy
        have h₂ : ¬ (p.symm x = i.succ ∧ p.symm y = i.castSucc) := by
          simpa only [hp, Prod.mk.injEq] using he
        simp [swapPair, h.not_gt, he, orderCode, symm_mul_swap, swap_order i _ _ h₁ h₂]
  · have hs : (swapPair p i).1 < (swapPair p i).2 := by
      unfold swapPair
      split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (le_of_not_gt h) hn.symm
    have he : (x,y) ≠ swapPair p i := by
      intro he
      rw [← he] at hs
      exact hxy hs
    simp [orderCode, hxy, he]

private lemma orderDist_swap {n : ℕ} (p : Permutation n) (i : Fin n) :
    orderDist p (p * adjacentSwap i) = 1 := by
  have hs : Finset.univ.filter (fun xy => orderCode p xy ≠ orderCode (p * adjacentSwap i) xy) =
      {swapPair p i} := by
    ext xy
    by_cases h : xy = swapPair p i <;> simp [orderCode_swap, h]
  simp [orderDist, hammingDist, hs]

private lemma orderDist_adj {n : ℕ} {p q : Permutation n} (h : (graph n).Adj p q) :
    orderDist p q = 1 := by
  obtain ⟨_, i, rfl | rfl⟩ := h
  · exact orderDist_swap _ _
  · exact (hammingDist_comm _ _).trans (orderDist_swap _ _)

private lemma orderDist_le_walk {n : ℕ} {p q : Permutation n} (w : (graph n).Walk p q) :
    orderDist p q ≤ w.length := by
  induction w with
  | nil => simp [orderDist]
  | @cons p r q h w ih =>
    calc
      orderDist p q ≤ orderDist p r + orderDist r q := hammingDist_triangle _ _ _
      _ ≤ (SimpleGraph.Walk.cons h w).length := by
        rw [orderDist_adj h, SimpleGraph.Walk.length_cons, Nat.add_comm]
        exact Nat.add_le_add_right ih 1

private lemma adj_mul_swap {n : ℕ} (p : Permutation n) (i : Fin n) :
    (graph n).Adj p (p * adjacentSwap i) := by
  refine ⟨?_, i, Or.inl rfl⟩
  intro h
  have he := DFunLike.congr_fun h i.castSucc
  simp only [Equiv.Perm.mul_apply, adjacentSwap, Equiv.swap_apply_left] at he
  exact Fin.castSucc_lt_succ.ne (p.injective he)

private lemma swapPair_disagrees {n : ℕ} (p q : Permutation n) (i : Fin n)
    (h : q.symm (p i.succ) < q.symm (p i.castSucc)) :
    orderCode p (swapPair p i) ≠ orderCode q (swapPair p i) := by
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  rcases lt_or_gt_of_ne (fun he => hi.ne (p.injective he)) with hl | hr
  · simp [swapPair, hl, orderCode, hi, h.not_gt]
  · simp [swapPair, hr, hr.not_gt, orderCode, hi.not_gt, h]

private lemma orderDist_decreases {n : ℕ} (p q : Permutation n) (i : Fin n)
    (h : q.symm (p i.succ) < q.symm (p i.castSucc)) :
    orderDist p q = orderDist (p * adjacentSwap i) q + 1 := by
  let xy := swapPair p i
  have hx : orderCode p xy ≠ orderCode q xy := swapPair_disagrees p q i h
  have hy : orderCode (p * adjacentSwap i) xy = orderCode q xy := by
    rw [orderCode_swap, if_pos rfl]
    cases hp : orderCode p xy <;> cases hq : orderCode q xy <;> simp_all
  let S := Finset.univ.filter fun z => orderCode (p * adjacentSwap i) z ≠ orderCode q z
  have hs : xy ∉ S := by simp [S, hy]
  have he : Finset.univ.filter (fun z => orderCode p z ≠ orderCode q z) = insert xy S := by
    ext z
    by_cases hz : z = xy
    · subst z
      simp [hx]
    · have hcode : orderCode (p * adjacentSwap i) z = orderCode p z := by
        rw [orderCode_swap, if_neg hz]
      simp [S, hz, hcode]
  exact (congrArg Finset.card he).trans (Finset.card_insert_of_notMem hs)

-- Sorting the current list of letters in target order gives a walk of exactly the Hamming length.
private lemma exists_walk_orderDist {n : ℕ} (p q : Permutation n) :
    ∃ w : (graph n).Walk p q, w.length = orderDist p q := by
  classical
  generalize hd : orderDist p q = d
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hp : p = q
    · subst p
      exact ⟨.nil, by simpa [orderDist] using hd⟩
    · have hm : ¬ StrictMono (fun x => q.symm (p x)) := by
        intro hs
        apply hp
        apply Equiv.ext
        intro x
        apply q.symm.injective
        simpa using le_antisymm (hs.apply_le (x := x)) (hs.le_apply (x := x))
      rw [Fin.strictMono_iff_lt_succ] at hm
      push Not at hm
      obtain ⟨i, hi⟩ := hm
      have hlt : q.symm (p i.succ) < q.symm (p i.castSucc) :=
        lt_of_le_of_ne hi (fun he => Fin.castSucc_lt_succ.ne (p.injective (q.symm.injective he)).symm)
      have hd' := orderDist_decreases p q i hlt
      obtain ⟨w, hw⟩ := ih (orderDist (p * adjacentSwap i) q) (by omega) (p * adjacentSwap i) rfl
      exact ⟨.cons (adj_mul_swap p i) w, by simp only [SimpleGraph.Walk.length_cons, hw]; omega⟩

private lemma dist_eq_orderDist {n : ℕ} (p q : Permutation n) :
    (graph n).dist p q = orderDist p q := by
  obtain ⟨w, hw⟩ := exists_walk_orderDist p q
  obtain ⟨v, hv⟩ := w.reachable.exists_walk_length_eq_dist
  exact le_antisymm (hw ▸ SimpleGraph.dist_le w) (hv ▸ orderDist_le_walk v)

private def blockMap {n : ℕ} (cut : Fin (n + 1)) (l r : Bool) (x : Fin (n + 1)) :
    Fin (n + 1) :=
  if hx : x < cut then
    if l then ⟨cut.val - 1 - x.val, by omega⟩ else x
  else
    if r then ⟨n + cut.val - x.val, by
      have : cut.val ≤ x.val := le_of_not_gt hx
      omega⟩ else x

private lemma blockMap_involutive {n : ℕ} (cut : Fin (n + 1)) (l r : Bool) :
    Function.Involutive (blockMap cut l r) := by
  intro x
  by_cases hx : x < cut
  · have hleft : cut.val - 1 - x.val < cut.val := by
      have : x.val < cut.val := hx
      omega
    cases l <;>
      simp [blockMap, hx, Fin.lt_def, hleft, Fin.ext_iff]
    omega
  · have hcx : cut.val ≤ x.val := le_of_not_gt hx
    have hright : ¬ n + cut.val - x.val < cut.val := by omega
    cases r <;>
      simp [blockMap, hx, Fin.lt_def, hright, Fin.ext_iff]
    omega

private def blockPerm {n : ℕ} (cut : Fin (n + 1)) (l r : Bool) : Permutation n :=
  (blockMap_involutive cut l r).toPerm _

private lemma orderCode_block {n : ℕ} (cut : Fin (n + 1)) (l r : Bool)
    (x y : Fin (n + 1)) :
    orderCode (blockPerm cut l r) (x,y) =
      if x < y then !(if y < cut then l else if cut ≤ x then r else false) else false := by
  change decide (x < y ∧ blockMap cut l r x < blockMap cut l r y) = _
  by_cases hxy : x < y
  · rw [if_pos hxy]
    by_cases hy : y < cut
    · have hx := hxy.trans hy
      cases l <;> simp [blockMap, hx, hy, hxy, Fin.lt_def]
      omega
    · by_cases hx : x < cut
      · cases l <;> cases r <;>
          simp [blockMap, hx, hy, hxy, not_le.mpr hx, Fin.lt_def] <;> omega
      · cases r <;>
          simp [blockMap, hx, hy, hxy, le_of_not_gt hx, Fin.lt_def]
        omega
  · simp [hxy]

open Finset in
private lemma orderDist_block {n : ℕ} (cut : Fin (n + 1)) (l r l' r' : Bool) :
    orderDist (blockPerm cut l r) (blockPerm cut l' r') =
      (if l ≠ l' then cut.val.choose 2 else 0) +
      (if r ≠ r' then (n + 1 - cut.val).choose 2 else 0) := by
  let L := ((Iio cut) ×ˢ (Iio cut)).filter (fun xy => xy.1 < xy.2)
  let R := ((Ici cut) ×ˢ (Ici cut)).filter (fun xy => xy.1 < xy.2)
  have hcL : L.card = cut.val.choose 2 := by
    simp [L, card_product_filter_lt, Fin.card_Iio]
  have hcR : R.card = (n + 1 - cut.val).choose 2 := by
    simp [R, card_product_filter_lt, Fin.card_Ici]
  have he :
      univ.filter (fun xy => orderCode (blockPerm cut l r) xy ≠ orderCode (blockPerm cut l' r') xy) =
        (if l ≠ l' then L else ∅) ∪ (if r ≠ r' then R else ∅) := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_univ, true_and, orderCode_block, mem_union]
    by_cases hxy : x < y
    · by_cases hy : y < cut
      · have hx := hxy.trans hy
        split_ifs <;> simp_all [L, R, not_le.mpr hx]
      · by_cases hx : cut ≤ x
        · have hy' := hx.trans hxy.le
          split_ifs <;> simp_all [L, R, not_lt.mpr hx]
        · split_ifs <;> simp_all [L, R]
    · split_ifs <;> simp_all [L, R]
  have hLR : Disjoint L R := by
    apply disjoint_left.2
    intro xy hL hR
    simp only [L, R, mem_filter, mem_product, mem_Iio, mem_Ici] at hL hR
    exact (not_lt_of_ge hR.1.1) hL.1.1
  have hd : Disjoint (if l ≠ l' then L else ∅) (if r ≠ r' then R else ∅) := by
    split_ifs <;> simp [hLR]
  unfold orderDist hammingDist
  rw [he, card_union_of_disjoint hd]
  split_ifs <;> simp [hcL, hcR]

private def walkPath {n : ℕ} {p q : Permutation n} (w : (graph n).Walk p q)
    (i : Fin (w.length + 1)) : Permutation n := w.getVert i.val

private lemma walkPath_geodesic {n : ℕ} {p q : Permutation n} (w : (graph n).Walk p q)
    (h : w.length = (graph n).dist p q) : IsGeodesic (walkPath w) := by
  refine ⟨fun i => w.adj_getVert_succ i.isLt, ?_⟩
  simpa [walkPath] using h.symm

theorem OMA.solution : type_of% @OMA.S_mo_277488.main := by
  intro n hn
  let cut : Fin (n + 1) := ⟨(n + 1) / 2, by omega⟩
  let a := cut.val.choose 2
  let b := (n + 1 - cut.val).choose 2
  have hab : a ≤ b := Nat.choose_le_choose 2 (by dsimp [cut]; omega)
  let A := blockPerm cut false false
  let B := blockPerm cut true false
  let C := blockPerm cut true true
  let D := blockPerm cut false true
  have hAB : (graph n).dist A B = a := by
    simp [dist_eq_orderDist, orderDist_block, A, B, a]
  have hBC : (graph n).dist B C = b := by
    simp [dist_eq_orderDist, orderDist_block, B, C, b]
  have hAC : (graph n).dist A C = a + b := by
    simp [dist_eq_orderDist, orderDist_block, A, C, a, b]
  have hAD : (graph n).dist A D = b := by
    simp [dist_eq_orderDist, orderDist_block, A, D, b]
  have hDC : (graph n).dist D C = a := by
    simp [dist_eq_orderDist, orderDist_block, D, C, a]
  have hDB : (graph n).dist D B = a + b := by
    simp [dist_eq_orderDist, orderDist_block, D, B, a, b]

  -- The two orders of reversing the blocks give shortest walks from A to C.
  have conn : (graph n).Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨fun p q => ⟨(exists_walk_orderDist p q).choose⟩, ⟨A⟩⟩
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist A B
  obtain ⟨q, hq⟩ := conn.exists_walk_length_eq_dist B C
  obtain ⟨u, hu⟩ := conn.exists_walk_length_eq_dist A D
  obtain ⟨v, hv⟩ := conn.exists_walk_length_eq_dist D C
  let w := u.append v
  have hw : w.length = (graph n).dist A C := by
    rw [SimpleGraph.Walk.length_append, hu, hv, hAD, hDC, hAC, Nat.add_comm]

  refine ⟨p.length, q.length, w.length, walkPath p, walkPath q, walkPath w,
    walkPath_geodesic p hp, walkPath_geodesic q hq, walkPath_geodesic w hw,
    by simp [walkPath], by simp [walkPath], by simp [walkPath], ?_⟩
  let k : Fin (w.length + 1) := ⟨u.length, by simp [w, SimpleGraph.Walk.length_append]⟩
  have hk : walkPath w k = D := by
    simp [walkPath, w, k, SimpleGraph.Walk.getVert_append]
  refine ⟨k, ?_, ?_⟩
  · intro i
    rw [hk]
    have h := conn.dist_triangle (u := D) (v := walkPath p i) (w := B)
    have htail : (graph n).dist (walkPath p i) B ≤ p.length := calc
      _ ≤ (p.drop i.val).length := SimpleGraph.dist_le _
      _ ≤ _ := by rw [SimpleGraph.Walk.drop_length]; exact Nat.sub_le _ _
    rw [hDB] at h
    rw [hAB] at hp
    change a ≤ _
    omega
  · intro j
    rw [hk]
    have h := conn.dist_triangle (u := D) (v := walkPath q j) (w := B)
    rw [SimpleGraph.dist_comm (u := walkPath q j) (v := B), hDB] at h
    have hhead : (graph n).dist B (walkPath q j) ≤ q.length := calc
      _ ≤ (q.take j.val).length := SimpleGraph.dist_le _
      _ ≤ _ := by rw [SimpleGraph.Walk.take_length]; exact min_le_right _ _
    rw [hBC] at hq
    change a ≤ _
    omega
