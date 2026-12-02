import OMAStatements.S_arxiv_2509_24252

open OMA.S_arxiv_2509_24252

namespace DescentOrderProof

private theorem sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) :=
  List.pairwise_insertionSort _ _

private theorem count_sortDesc (l : List ℕ) (k : ℕ) :
    (sortDesc l).count k = l.count k :=
  (List.perm_insertionSort _ _).count_eq k

-- adapted from `sort_eq_word` in proofs/oeis-a165027.lean.
private theorem sortDesc_eq_of_counts {a b : List ℕ}
    (h : ∀ k, a.count k = b.count k) : sortDesc a = sortDesc b := by
  apply List.Perm.eq_of_pairwise' (sortDesc_pairwise a) (sortDesc_pairwise b)
  exact List.perm_iff_count.mpr (fun k => by simpa only [count_sortDesc] using h k)

/-- At the largest entry with different multiplicities, the second word has more copies. -/
private def CountLt (a b : ℕ → ℕ) : Prop :=
  ∃ k, a k < b k ∧ ∀ j, k < j → a j = b j

private theorem count_eq_zero_of_head_lt {x j : ℕ} {l : List ℕ}
    (hs : (x :: l).Pairwise (· ≥ ·)) (hj : x < j) : (x :: l).count j = 0 := by
  apply List.count_eq_zero.mpr
  simp only [List.mem_cons, not_or]
  exact ⟨ne_of_gt hj, fun hm => (not_le_of_gt hj) ((List.pairwise_cons.mp hs).1 j hm)⟩

private theorem lex_countLt {a b : List ℕ} (ha : a.Pairwise (· ≥ ·))
    (hb : b.Pairwise (· ≥ ·)) (h : List.Lex (· < ·) a b) :
    CountLt a.count b.count := by
  induction h with
  | @nil y ys =>
      refine ⟨y, List.count_pos_iff.mpr (by simp), ?_⟩
      intro j hj
      simpa using (count_eq_zero_of_head_lt hb hj).symm
  | @cons a b x h ih =>
      obtain ⟨k, hk, heq⟩ := ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
      refine ⟨k, ?_, ?_⟩
      · simpa only [List.count_cons, Nat.add_lt_add_iff_right] using hk
      · intro j hj
        simp only [List.count_cons, heq j hj]
  | @rel x a y b hxy =>
      refine ⟨y, ?_, ?_⟩
      · simpa only [count_eq_zero_of_head_lt ha hxy] using
          (List.count_pos_iff.mpr (by simp) : 0 < (y :: b).count y)
      · intro j hj
        simp only [count_eq_zero_of_head_lt ha (hxy.trans hj), count_eq_zero_of_head_lt hb hj]

private theorem countLt_asymm {a b : ℕ → ℕ} (hab : CountLt a b) : ¬ CountLt b a := by
  rintro ⟨j, hj, hj'⟩
  obtain ⟨k, hk, hk'⟩ := hab
  rcases lt_trichotomy k j with h | rfl | h
  · exact hj.ne (hk' j h).symm
  · exact (not_lt_of_gt hk) hj
  · exact hk.ne (hj' k h).symm

private theorem sortDesc_lt_iff {a b : List ℕ} :
    sortDesc a < sortDesc b ↔ CountLt a.count b.count := by
  have forward {u v : List ℕ} (h : sortDesc u < sortDesc v) : CountLt u.count v.count := by
    obtain ⟨k, hk, heq⟩ := lex_countLt (sortDesc_pairwise u) (sortDesc_pairwise v) h
    exact ⟨k, by simpa only [count_sortDesc] using hk,
      fun j hj => by simpa only [count_sortDesc] using heq j hj⟩
  refine ⟨forward, fun h => ?_⟩
  rcases lt_trichotomy (sortDesc a) (sortDesc b) with hlt | heq | hgt
  · exact hlt
  · obtain ⟨k, hk, _⟩ := h
    exfalso
    apply hk.ne
    change a.count k = b.count k
    rw [← count_sortDesc a k, ← count_sortDesc b k, heq]
  · exact False.elim (countLt_asymm h (forward hgt))

private theorem countLt_add_same {a b : ℕ → ℕ} (h : CountLt a b) (c : ℕ → ℕ) :
    CountLt (fun k => a k + c k) (fun k => b k + c k) := by
  obtain ⟨k, hk, heq⟩ := h
  exact ⟨k, Nat.add_lt_add_right hk _, fun j hj => by simp only [heq j hj]⟩

private theorem countLt_add {a b c d : ℕ → ℕ} (hab : CountLt a b) (hcd : CountLt c d) :
    CountLt (fun k => a k + c k) (fun k => b k + d k) := by
  obtain ⟨k, hk, hk'⟩ := hab
  obtain ⟨j, hj, hj'⟩ := hcd
  rcases lt_trichotomy k j with h | rfl | h
  · refine ⟨j, ?_, fun i hi => ?_⟩
    · simpa only [hk' j h] using Nat.add_lt_add_left hj (b j)
    · simp only [hk' i (h.trans hi), hj' i hi]
  · exact ⟨k, Nat.add_lt_add hk hj, fun i hi => by simp only [hk' i hi, hj' i hi]⟩
  · refine ⟨k, ?_, fun i hi => ?_⟩
    · simpa only [hj' k h] using Nat.add_lt_add_right hk (d k)
    · simp only [hk' i hi, hj' i (h.trans hi)]

private theorem decide_mem_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (i : ι) : decide (i ∈ Aᶜ) = !decide (i ∈ A) := by
  simp

private theorem count_restr_add {n : ℕ} (f : Fin n → ℕ) (A : Finset (Fin n)) (k : ℕ) :
    (List.ofFn f).count k = (restr f A).count k + (restr f Aᶜ).count k := by
  have h := (List.filter_append_perm (fun i => decide (i ∈ A)) (List.finRange n)).map f
  simpa only [List.map_append, List.count_append, List.ofFn_eq_map, restr, decide_mem_compl]
    using (h.count_eq k).symm

-- adapted from `cons_le_cons_iff'` in proofs/oeis-a227554.lean.
private theorem cons_le_cons_iff {x y : ℕ} {a b : List ℕ} :
    x :: a ≤ y :: b ↔ x < y ∨ (x = y ∧ a ≤ b) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  constructor
  · rintro (h | h)
    · have h' : List.Lex (· < ·) (x :: a) (y :: b) := h
      cases h' with
      | cons h => exact Or.inr ⟨rfl, Or.inl h⟩
      | rel h => exact Or.inl h
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp h
      exact Or.inr ⟨rfl, Or.inr rfl⟩
  · rintro (h | ⟨rfl, h | rfl⟩)
    · exact Or.inl (List.Lex.rel h)
    · exact Or.inl (List.Lex.cons h)
    · exact Or.inr rfl

/-- The first differing entry belongs to one of the two restrictions. -/
private theorem map_le_of_filter_le {ι : Type*} (p : ι → Bool) (f g : ι → ℕ)
    (indices : List ι)
    (hp : (indices.filter p).map f ≤ (indices.filter p).map g)
    (hn : (indices.filter (fun i => !p i)).map f ≤ (indices.filter (fun i => !p i)).map g) :
    indices.map f ≤ indices.map g := by
  induction indices with
  | nil => exact le_rfl
  | cons i tail ih =>
      rw [List.map_cons, List.map_cons, cons_le_cons_iff]
      cases hi : p i
      · simp only [List.filter_cons, hi, Bool.false_eq_true, if_false, Bool.not_false, if_true,
          List.map_cons] at hp hn
        rcases cons_le_cons_iff.mp hn with h | ⟨heq, htail⟩
        · exact Or.inl h
        · exact Or.inr ⟨heq, ih hp htail⟩
      · simp only [List.filter_cons, hi, Bool.not_true, Bool.false_eq_true, if_false, if_true,
          List.map_cons] at hp hn
        rcases cons_le_cons_iff.mp hp with h | ⟨heq, htail⟩
        · exact Or.inl h
        · exact Or.inr ⟨heq, ih htail hn⟩

end DescentOrderProof

open DescentOrderProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252.main := by
  intro n A α β ha hc
  have full_countLt :
      CountLt (fun k => (restr α A).count k + (restr α Aᶜ).count k)
        (fun k => (restr β A).count k + (restr β Aᶜ).count k) →
      sortDesc (List.ofFn α) < sortDesc (List.ofFn β) := by
    intro h
    apply sortDesc_lt_iff.mpr
    simpa only [count_restr_add α A, count_restr_add β A] using h
  have count_eq {a b : List ℕ} (h : sortDesc a = sortDesc b) (k : ℕ) :
      a.count k = b.count k := by
    rw [← count_sortDesc a k, ← count_sortDesc b k, h]
  rcases ha with ha | ⟨ha, hlexA⟩ <;> rcases hc with hc | ⟨hc, hlexC⟩
  · exact Or.inl (full_countLt (countLt_add (sortDesc_lt_iff.mp ha) (sortDesc_lt_iff.mp hc)))
  · apply Or.inl (full_countLt _)
    simpa only [count_eq hc] using countLt_add_same (sortDesc_lt_iff.mp ha) (restr β Aᶜ).count
  · apply Or.inl (full_countLt _)
    simpa only [count_eq ha, Nat.add_comm] using countLt_add_same (sortDesc_lt_iff.mp hc) (restr β A).count
  · refine Or.inr ⟨sortDesc_eq_of_counts ?_, le_iff_lt_or_eq.mp ?_⟩
    · intro k
      rw [count_restr_add α A, count_restr_add β A, count_eq ha k, count_eq hc k]
    · rw [List.ofFn_eq_map, List.ofFn_eq_map]
      apply map_le_of_filter_le (fun i => decide (i ∈ A))
      · exact le_iff_lt_or_eq.mpr hlexA
      · simpa only [restr, decide_mem_compl] using le_iff_lt_or_eq.mpr hlexC
