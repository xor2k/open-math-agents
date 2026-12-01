import OMAStatements.S_mo_90540

namespace OMA.S_mo_90540_Proof

open OMA.S_mo_90540

-- Adapted from `bumpRow_some_lt` in proofs/oeis-a262030.lean.
private lemma rowIns_bump_lt {r : List ℕ} {x y : ℕ} (h : (rowIns r x).2 = some y) :
    x < y := by
  induction r with
  | nil => simp [rowIns] at h
  | cons a r ih =>
    by_cases hxa : x < a
    · simp [rowIns, hxa] at h
      simpa [h] using hxa
    · exact ih (by simpa [rowIns, hxa] using h)

-- Adapted from `bumpRow_none_eq` in proofs/oeis-a262030.lean.
private lemma rowIns_append {r : List ℕ} {x : ℕ} (h : (rowIns r x).2 = none) :
    (rowIns r x).1 = r ++ [x] := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    by_cases hxa : x < a
    · simp [rowIns, hxa] at h
    · simpa [rowIns, hxa] using ih (by simpa [rowIns, hxa] using h)

-- Adapted from `bumpRow_nonempty` in proofs/oeis-a262030.lean.
private lemma rowIns_nonempty (r : List ℕ) (x : ℕ) : (rowIns r x).1 ≠ [] := by
  cases r with
  | nil => simp [rowIns]
  | cons a r => unfold rowIns; split_ifs <;> simp

-- Adapted from `mem_bumpRow_subset` in proofs/oeis-a262030.lean.
private lemma mem_rowIns {r : List ℕ} {x z : ℕ} (hz : z ∈ (rowIns r x).1) :
    z = x ∨ z ∈ r := by
  induction r with
  | nil => simpa [rowIns] using hz
  | cons a r ih =>
    by_cases hxa : x < a
    · have h : z = x ∨ z ∈ r := by simpa [rowIns, hxa] using hz
      exact h.imp_right (List.mem_cons_of_mem a)
    · simp only [rowIns, if_neg hxa, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr (List.mem_cons_self ..)
      · exact (ih hz).imp_right (List.mem_cons_of_mem a)

-- Adapted from `bumpRow_pairwise` in proofs/oeis-a262030.lean.
private lemma rowIns_sorted {r : List ℕ} (hr : r.Pairwise (· ≤ ·)) (x : ℕ) :
    (rowIns r x).1.Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [rowIns]
  | cons a r ih =>
    rw [List.pairwise_cons] at hr
    simp only [rowIns]
    split_ifs with hxa
    · exact List.pairwise_cons.mpr ⟨fun z hz => (le_of_lt hxa).trans (hr.1 z hz), hr.2⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hr.2⟩
      rcases mem_rowIns hz with rfl | hz
      · exact le_of_not_gt hxa
      · exact hr.1 z hz

/-- The lower row fits under the upper row and is strictly larger in each common column. -/
private def rowDom (upper lower : List ℕ) : Prop :=
  match lower, upper with
  | [], _ => True
  | _ :: _, [] => False
  | b :: bs, a :: as => a < b ∧ rowDom as bs

-- Adapted from `RowDom_bumpRow_left` in proofs/oeis-a262030.lean.
private lemma rowDom_insert_upper (x : ℕ) : ∀ {r s : List ℕ},
    rowDom r s → rowDom (rowIns r x).1 s
  | _, [], _ => by simp [rowDom]
  | [], _ :: _, h => False.elim h
  | a :: r, b :: s, ⟨hab, h⟩ => by
    simp only [rowIns]
    split_ifs with hxa
    · exact ⟨hxa.trans hab, h⟩
    · exact ⟨hab, rowDom_insert_upper x h⟩

-- Adapted from `RowDom_bumpRow_both` in proofs/oeis-a262030.lean.
private lemma rowDom_insert_both {x y : ℕ} : ∀ {r s : List ℕ}, rowDom r s →
    (rowIns r x).2 = some y → rowDom (rowIns r x).1 (rowIns s y).1
  | [], _, _, hb => by simp [rowIns] at hb
  | a :: r, s, h, hb => by
    simp only [rowIns] at hb ⊢
    by_cases hxa : x < a
    · simp only [if_pos hxa, Option.some.injEq] at hb
      subst y
      simp only [if_pos hxa]
      cases s with
      | nil => exact ⟨hxa, by simp [rowDom]⟩
      | cons b s =>
        obtain ⟨hab, hrs⟩ := h
        simp only [rowIns, if_pos hab]
        exact ⟨hxa, hrs⟩
    · simp only [if_neg hxa] at hb ⊢
      have hay := (le_of_not_gt hxa).trans_lt (rowIns_bump_lt hb)
      cases s with
      | nil => exact ⟨hay, by simp [rowDom]⟩
      | cons b s =>
        obtain ⟨hab, hrs⟩ := h
        simp only [rowIns]
        split_ifs with hyb
        · exact ⟨hay, rowDom_insert_upper x hrs⟩
        · exact ⟨hab, rowDom_insert_both hrs hb⟩

private def valid : List (List ℕ) → Prop
  | [] => True
  | r :: rs => r ≠ [] ∧ r.Pairwise (· ≤ ·) ∧ rowDom r (rs.headD []) ∧ valid rs

-- Adapted from `rowInsert_head_eq` in proofs/oeis-a262030.lean.
private lemma tabIns_head (rs : List (List ℕ)) (x : ℕ) :
    (tabIns rs x).headD [] = (rowIns (rs.headD []) x).1 := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    cases h : (rowIns r x).2 <;> simp [tabIns, h]

-- Adapted from `rowInsert_isSSYT` in proofs/oeis-a262030.lean.
private lemma valid_tabIns {rs : List (List ℕ)} (h : valid rs) (x : ℕ) :
    valid (tabIns rs x) := by
  induction rs generalizing x with
  | nil => simp [tabIns, valid, rowDom]
  | cons r rs ih =>
    obtain ⟨_, hr, hd, hrs⟩ := h
    cases hb : (rowIns r x).2 with
    | none =>
      simpa only [tabIns, hb, valid] using
        ⟨rowIns_nonempty r x, rowIns_sorted hr x, rowDom_insert_upper x hd, hrs⟩
    | some y =>
      simp only [tabIns, hb, valid, tabIns_head]
      exact ⟨rowIns_nonempty r x, rowIns_sorted hr x, rowDom_insert_both hd hb, ih hrs y⟩

private def hasDec (w : List ℕ) (n : ℕ) : Prop :=
  ∃ s : List ℕ, s.Sublist w ∧ s.Pairwise (· > ·) ∧ s.length = n

/-- The two words have the same decreasing-subsequence lengths in every context. -/
private def SameDec (u v : List ℕ) : Prop :=
  ∀ p q n, hasDec (p ++ u ++ q) n ↔ hasDec (p ++ v ++ q) n

private lemma SameDec.refl (w : List ℕ) : SameDec w w := fun _ _ _ => Iff.rfl

private lemma SameDec.symm {u v : List ℕ} (h : SameDec u v) : SameDec v u :=
  fun p q n => (h p q n).symm

private lemma SameDec.trans {u v w : List ℕ} (h : SameDec u v) (h' : SameDec v w) :
    SameDec u w := fun p q n => (h p q n).trans (h' p q n)

-- Adapted from `wordKnuthEq_append_left` in proofs/mo-73624.lean.
private lemma SameDec.append_left {u v : List ℕ} (h : SameDec u v) (r : List ℕ) :
    SameDec (r ++ u) (r ++ v) := by
  intro p q n
  simpa only [List.append_assoc] using h (p ++ r) q n

-- Adapted from `wordKnuthEq_append_right` in proofs/mo-73624.lean.
private lemma SameDec.append_right {u v : List ℕ} (h : SameDec u v) (r : List ℕ) :
    SameDec (u ++ r) (v ++ r) := by
  intro p q n
  simpa only [List.append_assoc] using h p (r ++ q) n

private lemma dec_transfer {u v : List ℕ}
    (h : ∀ (p t q : List ℕ), t.Sublist u → (p ++ t ++ q).Pairwise (· > ·) →
      ∃ t' : List ℕ, t'.Sublist v ∧ (p ++ t' ++ q).Pairwise (· > ·) ∧ t'.length = t.length)
    (p q : List ℕ) (n : ℕ) : hasDec (p ++ u ++ q) n → hasDec (p ++ v ++ q) n := by
  rintro ⟨s, hs, hd, hlen⟩
  obtain ⟨lt, r, rfl, hlt, hr⟩ := List.sublist_append_iff.mp hs
  obtain ⟨l, t, rfl, hl, ht⟩ := List.sublist_append_iff.mp hlt
  obtain ⟨t', ht', hd', hlen'⟩ := h l t r ht hd
  exact ⟨l ++ t' ++ r, (hl.append ht').append hr, hd', by simpa [hlen'] using hlen⟩

private lemma sublist_triple {t : List ℕ} {a b c : ℕ} :
    t.Sublist [a, b, c] ↔ t = [] ∨ t = [a] ∨ t = [b] ∨ t = [a, b] ∨
      t = [c] ∨ t = [a, c] ∨ t = [b, c] ∨ t = [a, b, c] := by
  rw [← List.mem_sublists]
  change t ∈ [[], [a], [b], [a, b], [c], [a, c], [b, c], [a, b, c]] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]

private lemma dec_middle_pair {p q : List ℕ} {a b : ℕ} :
    (p ++ [a, b] ++ q).Pairwise (· > ·) ↔
      (p ++ q).Pairwise (· > ·) ∧ (∀ z ∈ p, a < z) ∧ b < a ∧ (∀ z ∈ q, z < b) := by
  constructor
  · intro h
    obtain ⟨hpt, hq, htq⟩ := List.pairwise_append.mp h
    obtain ⟨hp, ht, hpt⟩ := List.pairwise_append.mp hpt
    refine ⟨List.pairwise_append.mpr ⟨hp, hq, ?_⟩, ?_, ?_, ?_⟩
    · exact fun z hz w hw => htq z (List.mem_append.mpr (.inl hz)) w hw
    · exact fun z hz => hpt z hz a (by simp)
    · exact (List.pairwise_cons.mp ht).1 b (by simp)
    · exact fun z hz => htq b (List.mem_append.mpr (.inr (by simp))) z hz
  · rintro ⟨hpq, hpa, hba, hbq⟩
    obtain ⟨hp, hq, hpq⟩ := List.pairwise_append.mp hpq
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hp, ?_, ?_⟩, hq, ?_⟩
    · simpa [List.pairwise_cons] using hba
    · intro z hz w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hpa z hz
      · exact hba.trans (hpa z hz)
    · intro z hz w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | rfl | rfl
      · exact hpq z hz w hw
      · exact (hbq w hw).trans hba
      · exact hbq w hw

/-- In the first Knuth relation, a selected pair `c, a` may be replaced by `c, b`. -/
private lemma knuth_left {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
    SameDec [a, c, b] [c, a, b] := by
  intro p q n
  constructor <;> apply dec_transfer <;> intro l t r ht hs
  all_goals
    have hd := (List.pairwise_append.mp (List.pairwise_append.mp hs).1).2.1
    rcases sublist_triple.mp ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | refine ⟨_, ?_, hs, rfl⟩
        simp [sublist_triple]
        done
      | simp [List.pairwise_cons] at hd
        omega
      | skip
  obtain ⟨hlr, hl, _, hr⟩ := dec_middle_pair.mp hs
  exact ⟨[c, b], by simp,
    dec_middle_pair.mpr ⟨hlr, hl, hbc, fun z hz => (hr z hz).trans_le hab⟩, rfl⟩

/-- In the second Knuth relation, a selected pair `c, a` may be replaced by `b, a`. -/
private lemma knuth_right {a b c : ℕ} (hab : a < b) (hbc : b ≤ c) :
    SameDec [b, a, c] [b, c, a] := by
  intro p q n
  constructor <;> apply dec_transfer <;> intro l t r ht hs
  all_goals
    have hd := (List.pairwise_append.mp (List.pairwise_append.mp hs).1).2.1
    rcases sublist_triple.mp ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | refine ⟨_, ?_, hs, rfl⟩
        simp [sublist_triple]
        done
      | simp [List.pairwise_cons] at hd
        omega
      | skip
  obtain ⟨hlr, hl, _, hr⟩ := dec_middle_pair.mp hs
  exact ⟨[b, a], by simp,
    dec_middle_pair.mpr ⟨hlr, fun z hz => hbc.trans_lt (hl z hz), hab, hr⟩, rfl⟩
-- Adapted from `bubble_left` in proofs/mo-73624.lean.
private lemma move_left {a x : ℕ} {r : List ℕ}
    (hr : (a :: r).Pairwise (· ≤ ·)) (hxa : x < a) :
    SameDec ((a :: r) ++ [x]) (a :: x :: r) := by
  induction r generalizing a with
  | nil => exact SameDec.refl _
  | cons b r ih =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hr
    have hab := ha b (by simp)
    have h₁ := (ih hb (hxa.trans_le hab)).append_left [a]
    have h₂ := (knuth_right hxa hab).symm.append_right r
    exact h₁.trans h₂

private lemma rowIns_head_le (r : List ℕ) (x : ℕ) : (rowIns r x).1.headD 0 ≤ x := by
  cases r with
  | nil => simp [rowIns]
  | cons a r =>
    by_cases hxa : x < a
    · simp [rowIns, hxa]
    · simpa [rowIns, hxa] using le_of_not_gt hxa

-- Adapted from `insertRow_knuth` in proofs/mo-73624.lean.
private lemma rowIns_dec {r : List ℕ} {x y : ℕ} (hr : r.Pairwise (· ≤ ·))
    (hb : (rowIns r x).2 = some y) : SameDec (r ++ [x]) (y :: (rowIns r x).1) := by
  induction r with
  | nil => simp [rowIns] at hb
  | cons a r ih =>
    by_cases hxa : x < a
    · simp only [rowIns, if_pos hxa, Option.some.injEq] at hb ⊢
      subst y
      exact move_left hr hxa
    · simp only [rowIns, if_neg hxa] at hb ⊢
      obtain ⟨ha, hr⟩ := List.pairwise_cons.mp hr
      obtain ⟨z, zs, hzs⟩ := List.exists_cons_of_ne_nil (rowIns_nonempty r x)
      have haz : a ≤ z := by
        have hz : z ∈ (rowIns r x).1 := by simp [hzs]
        rcases mem_rowIns hz with rfl | hz
        · exact le_of_not_gt hxa
        · exact ha z hz
      have hzx : z ≤ x := by simpa [hzs] using rowIns_head_le r x
      have hzy := hzx.trans_lt (rowIns_bump_lt hb)
      have h₁ := (ih hr hb).append_left [a]
      rw [hzs] at h₁ ⊢
      exact h₁.trans ((knuth_left haz hzy).append_right zs)

/-- Read the rows from bottom to top, each from left to right. -/
private def readWord : List (List ℕ) → List ℕ
  | [] => []
  | r :: rs => readWord rs ++ r

-- Adapted from `insertTab_knuth` in proofs/mo-73624.lean.
private lemma tabIns_dec {T : List (List ℕ)} (h : valid T) (x : ℕ) :
    SameDec (readWord T ++ [x]) (readWord (tabIns T x)) := by
  induction T generalizing x with
  | nil => exact SameDec.refl _
  | cons r rs ih =>
    obtain ⟨_, hr, _, hrs⟩ := h
    cases hb : (rowIns r x).2 with
    | none =>
      simp only [tabIns, hb, readWord, rowIns_append hb, List.append_assoc]
      exact SameDec.refl _
    | some y =>
      simp only [tabIns, hb, readWord]
      have h₁ := (rowIns_dec hr hb).append_left (readWord rs)
      have h₂ := (ih hrs y).append_right (rowIns r x).1
      refine SameDec.trans ?_ h₂
      simpa only [List.append_assoc, List.singleton_append] using h₁

-- Adapted from `P_foldl_props` in proofs/mo-73624.lean.
private lemma foldl_valid_dec (w : List ℕ) {T : List (List ℕ)} (h : valid T) :
    valid (w.foldl tabIns T) ∧ SameDec (readWord T ++ w) (readWord (w.foldl tabIns T)) := by
  induction w generalizing T with
  | nil => exact ⟨h, by simpa using SameDec.refl (readWord T)⟩
  | cons x xs ih =>
    obtain ⟨hv, hd⟩ := ih (valid_tabIns h x)
    refine ⟨hv, SameDec.trans ?_ hd⟩
    simpa only [List.append_assoc, List.singleton_append] using (tabIns_dec h x).append_right xs

private def firstColumn (T : List (List ℕ)) : List ℕ := T.map (·.headD 0)

private lemma firstColumn_chain {T : List (List ℕ)} (h : valid T) :
    (firstColumn T).IsChain (· < ·) := by
  induction T with
  | nil => simp [firstColumn]
  | cons r T ih =>
    obtain ⟨hr, _, hd, hT⟩ := h
    cases T with
    | nil => simp [firstColumn]
    | cons s T =>
      change (r.headD 0 :: s.headD 0 :: firstColumn T).IsChain (· < ·)
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih hT⟩
      cases r with
      | nil => exact False.elim (hr rfl)
      | cons a r =>
        cases s with
        | nil => exact False.elim (hT.1 rfl)
        | cons b s => exact hd.1

private lemma firstColumn_sublist {T : List (List ℕ)} (h : valid T) :
    (firstColumn T).reverse.Sublist (readWord T) := by
  induction T with
  | nil => simp [firstColumn, readWord]
  | cons r T ih =>
    obtain ⟨hr, _, _, hT⟩ := h
    have hm : r.headD 0 ∈ r := by
      cases r with
      | nil => exact False.elim (hr rfl)
      | cons a r => simp
    simpa only [firstColumn, List.map_cons, List.reverse_cons, readWord] using
      (ih hT).append (List.singleton_sublist.mpr hm)

private lemma dec_readWord_exists {T : List (List ℕ)} (h : valid T) :
    hasDec (readWord T) T.length :=
  ⟨(firstColumn T).reverse, firstColumn_sublist h,
    (List.isChain_iff_pairwise.mp (firstColumn_chain h)).reverse,
    by simp [firstColumn]⟩

private lemma dec_row_le {r s : List ℕ} (hr : r.Pairwise (· ≤ ·))
    (hs : s.Sublist r) (hd : s.Pairwise (· > ·)) : s.length ≤ 1 := by
  have hw := List.Pairwise.sublist hs hr
  match s with
  | [] | [_] => simp
  | a :: b :: _ =>
    have hab := (List.pairwise_cons.mp hw).1 b (by simp)
    have hba := (List.pairwise_cons.mp hd).1 b (by simp)
    exact False.elim ((not_lt_of_ge hab) hba)

private lemma dec_readWord_le {T : List (List ℕ)} (h : valid T) {s : List ℕ}
    (hs : s.Sublist (readWord T)) (hd : s.Pairwise (· > ·)) : s.length ≤ T.length := by
  induction T generalizing s with
  | nil => simp [readWord] at hs; simp [hs]
  | cons r T ih =>
    obtain ⟨_, hr, _, hT⟩ := h
    obtain ⟨p, q, rfl, hp, hq⟩ := List.sublist_append_iff.mp hs
    obtain ⟨hpd, hqd, _⟩ := List.pairwise_append.mp hd
    simpa using Nat.add_le_add (ih hT hp hpd) (dec_row_le hr hq hqd)

private theorem schensted (w : List ℕ) :
    (∃ s : List ℕ, s.Sublist w ∧ s.Pairwise (· > ·) ∧ s.length = (rsk w).length) ∧
    (∀ s : List ℕ, s.Sublist w → s.Pairwise (· > ·) → s.length ≤ (rsk w).length) := by
  obtain ⟨hv, hdec⟩ := foldl_valid_dec w (T := []) trivial
  change valid (rsk w) at hv
  have heq (n : ℕ) : hasDec w n ↔ hasDec (readWord (rsk w)) n := by
    simpa [readWord, rsk] using hdec [] [] n
  refine ⟨(heq _).mpr (dec_readWord_exists hv), ?_⟩
  intro s hs hd
  obtain ⟨s', hs', hd', hlen⟩ := (heq s.length).mp ⟨s, hs, hd, rfl⟩
  rw [← hlen]
  exact dec_readWord_le hv hs' hd'

end OMA.S_mo_90540_Proof

theorem OMA.solution : type_of% @OMA.S_mo_90540.main :=
  OMA.S_mo_90540_Proof.schensted
