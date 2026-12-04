import OMAStatements.S_mo_212683
open OMA.S_mo_212683

namespace PosetPatterns

variable {P : Type} [Fintype P]

abbrev Pos (P : Type) [Fintype P] := Fin (Fintype.card P)
abbrev Word (P : Type) [Fintype P] := Pos P ≃ P

lemma pickMin (p : Pos P → Prop) (h : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  classical
  let s := Finset.univ.filter p
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by simp [s, hi]⟩
  refine ⟨s.min' hs, ?_, ?_⟩
  · simpa [s] using s.min'_mem hs
  · intro j hj
    exact Finset.min'_le s j (by simp [s, hj])

noncomputable def sw (w : Word P) (j k : Pos P) : Word P := by
  classical
  exact (Equiv.swap j k).trans w

@[simp] lemma sw_left (w : Word P) (j k : Pos P) : sw w j k j = w k := by
  classical
  simp [sw]

@[simp] lemma sw_right (w : Word P) (j k : Pos P) : sw w j k k = w j := by
  classical
  simp [sw]

lemma sw_other (w : Word P) {j k i : Pos P} (hj : i ≠ j) (hk : i ≠ k) :
    sw w j k i = w i := by
  classical
  simp [sw, Equiv.swap_apply_of_ne_of_ne hj hk]

lemma sw_twice (w : Word P) (j k : Pos P) : sw (sw w j k) j k = w := by
  ext i
  by_cases hj : i = j
  · subst i
    simp
  by_cases hk : i = k
  · subst i
    simp
  rw [sw_other _ hj hk, sw_other _ hj hk]

variable [PartialOrder P]

def A (w : Word P) (j k : Pos P) : Prop :=
  ∃ i, i < j ∧ j < k ∧ w i < w j ∧ w k < w j ∧ ¬ w i ≤ w k ∧ ¬ w k ≤ w i

def B (w : Word P) (j k : Pos P) : Prop :=
  ∃ i, i < j ∧ j < k ∧ w i < w k ∧ w j < w k ∧ ¬ w i ≤ w j ∧ ¬ w j ≤ w i

lemma hasA (w : Word P) : ContainsA w ↔ ∃ j k, A w j k := by
  unfold ContainsA A
  aesop

lemma hasB (w : Word P) : ContainsB w ↔ ∃ j k, B w j k := by
  unfold ContainsB B
  aesop

def First (w : Word P) (j k : Pos P) : Prop :=
  B w j k ∧ (∀ h l, B w h l → k ≤ l) ∧ (∀ h, B w h k → j ≤ h)

def Last (w : Word P) (j k : Pos P) : Prop :=
  A w j k ∧ (∀ h l, A w h l → l ≤ k) ∧ (∀ h, A w h k → h ≤ j)

def Good (w : Word P) : Prop :=
  ∀ j k h l, A w j k → B w h l → k ≤ l

lemma first_exists (w : Word P) (h : ContainsB w) : ∃ j k, First w j k := by
  obtain ⟨k, hk, hmin⟩ := pickMin (fun k => ∃ j, B w j k) (by
    obtain ⟨j, k, h⟩ := (hasB w).mp h
    exact ⟨k, j, h⟩)
  obtain ⟨j, hj, hjmin⟩ := pickMin (fun j => B w j k) hk
  exact ⟨j, k, hj, fun h l hl => hmin l ⟨h, hl⟩, hjmin⟩

lemma b_pair (w : Word P) {u v l : Pos P} (hul : u < l) (hvl : v < l)
    (hu : w u < w l) (hv : w v < w l) (huv : ¬ w u ≤ w v) (hvu : ¬ w v ≤ w u) :
    ∃ h, B w h l := by
  rcases lt_trichotomy u v with h | rfl | h
  · exact ⟨v, u, h, hvl, hu, hv, huv, hvu⟩
  · exact (huv le_rfl).elim
  · exact ⟨u, v, h, hul, hv, hu, hvu, huv⟩

-- The [linked proof](https://www.samuelfhopkins.com/docs/poset_pattern_avoidance.pdf)
-- uses the first B occurrence for the forward swap and the last A occurrence
-- to identify the swapped positions in the resulting word.
set_option maxHeartbeats 1500000 in
lemma swap_properties (w : Word P) {j k : Pos P} (h : First w j k)
    (hg : Good w) : Good (sw w j k) ∧ Last (sw w j k) j k := by
  obtain ⟨⟨i, hij, hjk, hik, hjy, hin, hni⟩, hmin, hjmin⟩ := h
  have unchanged := fun {a : Pos P} (aj : a ≠ j) (ak : a ≠ k) =>
    sw_other w aj ak
  have hi : sw w j k i = w i := unchanged (ne_of_lt hij) (ne_of_lt (hij.trans hjk))
  have noEarly : ∀ q r, B (sw w j k) q r → k ≤ r := by
    intro q r hb
    by_contra! hr
    obtain ⟨p, hpq, hqr, hp, hq, hn, hn'⟩ := hb
    have ep := ne_of_lt (hpq.trans (hqr.trans hr))
    have eq := ne_of_lt (hqr.trans hr)
    rcases lt_trichotomy r j with hrj | rfl | hrj
    · simp only [unchanged (ne_of_lt (hpq.trans (hqr.trans hrj))) ep,
        unchanged (ne_of_lt (hqr.trans hrj)) eq,
        unchanged (ne_of_lt hrj) (ne_of_lt hr)] at hp hq hn hn'
      exact (not_le_of_gt hr) (hmin q r ⟨p, hpq, hqr, hp, hq, hn, hn'⟩)
    · simp only [unchanged (ne_of_lt (hpq.trans hqr)) ep,
        unchanged (ne_of_lt hqr) eq, sw_left] at hp hq hn hn'
      exact (not_le_of_gt hqr) (hjmin q ⟨p, hpq, hqr.trans hjk, hp, hq, hn, hn'⟩)
    · have er := unchanged (ne_of_gt hrj) (ne_of_lt hr)
      rw [er] at hp hq
      have hy : w k < w r := by
        by_cases pj : p = j
        · simpa [pj] using hp
        by_cases qj : q = j
        · simpa [qj] using hq
        simp only [unchanged pj ep, unchanged qj eq] at hp hq hn hn'
        exact ((not_le_of_gt hr) (hmin q r ⟨p, hpq, hqr, hp, hq, hn, hn'⟩)).elim
      exact (not_le_of_gt hr)
        (hmin j r ⟨i, hij, hrj, hik.trans hy, hjy.trans hy, hin, hni⟩)
  have noLate : ∀ q r, A (sw w j k) q r → r ≤ k := by
    intro q r ha
    by_contra! hr
    obtain ⟨p, hpq, hqr, hp, hq, hn, hn'⟩ := ha
    have er := unchanged (ne_of_gt (hjk.trans hr)) (ne_of_gt hr)
    rw [er] at hq hn hn'
    have orig : ∃ m, A w m r := by
      by_cases qj : q = j
      · subst q
        rw [unchanged (ne_of_lt hpq) (ne_of_lt (hpq.trans hjk)), sw_left] at hp
        rw [sw_left] at hq
        rw [unchanged (ne_of_lt hpq) (ne_of_lt (hpq.trans hjk))] at hn hn'
        exact ⟨k, p, hpq.trans hjk, hr, hp, hq, hn, hn'⟩
      by_cases qk : q = k
      · subst q
        have pj : p ≠ j := by
          intro e
          subst p
          simp only [sw_left, sw_right] at hp
          exact (lt_asymm hp hjy)
        rw [unchanged pj (ne_of_lt hpq), sw_right] at hp
        rw [sw_right] at hq
        rw [unchanged pj (ne_of_lt hpq)] at hn hn'
        exact ⟨k, p, hpq, hr, hp.trans hjy, hq.trans hjy, hn, hn'⟩
      rw [unchanged qj qk] at hp hq
      by_cases pj : p = j
      · subst p
        rw [sw_left] at hp hn hn'
        have hkq : k < q := by
          rcases lt_or_gt_of_ne qk with hqk | hkq
          · exact ((not_le_of_gt hqk)
              (hmin j q ⟨i, hij, hpq, hik.trans hp, hjy.trans hp, hin, hni⟩)).elim
          · exact hkq
        exact ⟨q, k, hkq, hqr, hp, hq, hn, hn'⟩
      by_cases pk : p = k
      · subst p
        rw [sw_right] at hp hn hn'
        exact ⟨q, j, hjk.trans hpq, hqr, hp, hq, hn, hn'⟩
      rw [unchanged pj pk] at hp hn hn'
      exact ⟨q, p, hpq, hqr, hp, hq, hn, hn'⟩
    obtain ⟨m, hm⟩ := orig
    exact (not_le_of_gt hr) (hg m r j k hm ⟨i, hij, hjk, hik, hjy, hin, hni⟩)
  refine ⟨fun q r h l ha hb => (noLate q r ha).trans (noEarly h l hb), ?_⟩
  refine ⟨⟨i, hij, hjk, ?_⟩, noLate, ?_⟩
  · simpa only [hi, sw_left, sw_right] using And.intro hik (And.intro hjy (And.intro hin hni))
  · intro q ha
    by_contra! hjq
    obtain ⟨p, hpq, hqk, hp, hx, hn, hn'⟩ := ha
    have eq := unchanged (ne_of_gt hjq) (ne_of_lt hqk)
    rw [eq, sw_right] at hx
    by_cases pj : p = j
    · subst p
      rw [sw_left, eq] at hp
      exact (not_le_of_gt hqk)
        (hmin j q ⟨i, hij, hjq, hik.trans hp, hjy.trans hp, hin, hni⟩)
    rw [unchanged pj (ne_of_lt (hpq.trans hqk)), eq] at hp
    rw [unchanged pj (ne_of_lt (hpq.trans hqk)), sw_right] at hn hn'
    obtain ⟨m, hm⟩ := b_pair w hpq hjq hp hx hn hn'
    exact (not_le_of_gt hqk) (hmin m q hm)

noncomputable def rank (x : P) : ℕ := by
  classical
  exact (Finset.univ.filter fun y => y < x).card

lemma rank_lt {x y : P} (h : x < y) : rank x < rank y := by
  classical
  unfold rank
  apply Finset.card_lt_card
  have hs : (Finset.univ.filter fun z => z < x) ⊆
      (Finset.univ.filter fun z => z < y) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans h
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hs, ?_⟩
  intro e
  have hx : x ∈ (Finset.univ.filter fun z => z < y) := by simp [h]
  rw [← e] at hx
  simp at hx

noncomputable def cost (w : Word P) : ℕ :=
  ∑ i : Pos P, i.val * rank (w i)

lemma cost_lt (w : Word P) {j k : Pos P} (hjk : j < k) (hxy : w j < w k) :
    cost (sw w j k) < cost w := by
  classical
  let s := (Finset.univ.erase j).erase k
  have decomp (f : Pos P → ℕ) :
      ∑ i, f i = (∑ i ∈ s, f i) + f k + f j := by
    have hj : j ∈ (Finset.univ : Finset (Pos P)) := Finset.mem_univ _
    have hk : k ∈ (Finset.univ.erase j : Finset (Pos P)) := by
      simp [ne_of_gt hjk]
    rw [Finset.sum_erase_add _ _ hk, Finset.sum_erase_add _ _ hj]
  unfold cost
  rw [decomp, decomp (fun i => i.val * rank (w i)), sw_left, sw_right]
  have hs : (∑ i ∈ s, i.val * rank (sw w j k i)) =
      ∑ i ∈ s, i.val * rank (w i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_erase.mp hi
    rw [sw_other w (Finset.mem_erase.mp h.2).1 h.1]
  rw [hs]
  have hjk' : j.val < k.val := hjk
  have hxy' := rank_lt hxy
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk'.le
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hxy'.le
  have hd' : 0 < d := by omega
  have he' : 0 < e := by omega
  rw [hd, he]
  nlinarith [Nat.mul_pos hd' he']

def Step (w v : Word P) : Prop :=
  ∃ j k, First w j k ∧ Good w ∧ v = sw w j k

lemma step_back {w v : Word P} (h : Step w v) :
    ∃ j k, Last v j k ∧ w = sw v j k := by
  obtain ⟨j, k, hf, hg, rfl⟩ := h
  exact ⟨j, k, (swap_properties w hf hg).2, (sw_twice w j k).symm⟩

lemma step_contains {w v : Word P} (h : Step w v) : ContainsA v := by
  obtain ⟨j, k, ha, _⟩ := step_back h
  exact (hasA v).mpr ⟨j, k, ha.1⟩

lemma step_unique {u w v : Word P} (h : Step u v) (h' : Step w v) : u = w := by
  obtain ⟨j, k, ⟨ha, hk, hj⟩, rfl⟩ := step_back h
  obtain ⟨m, n, ⟨hb, hn, hm⟩, rfl⟩ := step_back h'
  have e : k = n := le_antisymm (hn j k ha) (hk m n hb)
  subst n
  have e : j = m := le_antisymm (hm j ha) (hj m hb)
  subst m
  rfl

lemma terminal_aux (n : ℕ) :
    ∀ w : Word P, cost w = n → Good w →
      ∃ v, Relation.ReflTransGen Step w v ∧ ¬ ContainsB v := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro w hn hg
  by_cases hb : ContainsB w
  · obtain ⟨j, k, hf⟩ := first_exists w hb
    have hlt : cost (sw w j k) < n := by
      obtain ⟨i, hij, hjk, hik, hjy, hin, hni⟩ := hf.1
      rw [← hn]
      exact cost_lt w hjk hjy
    obtain ⟨v, hpath, hv⟩ :=
      ih _ hlt _ rfl (swap_properties w hf hg).1
    exact ⟨v, hpath.head ⟨j, k, hf, hg, rfl⟩, hv⟩
  · exact ⟨w, Relation.ReflTransGen.refl, hb⟩

lemma path_unique {u v : Word P} (p : Relation.ReflTransGen Step u v)
    (hu : ¬ ContainsA u) :
    ∀ {w}, ¬ ContainsA w → Relation.ReflTransGen Step w v → u = w := by
  induction p with
  | refl =>
    intro w hw q
    cases q with
    | refl => rfl
    | tail q hs => exact (hu (step_contains hs)).elim
  | tail p hs ih =>
    intro w hw q
    cases q with
    | refl => exact (hw (step_contains hs)).elim
    | tail q ht =>
      have e := step_unique hs ht
      cases e
      exact ih hw q

end PosetPatterns

theorem OMA.solution : type_of% @OMA.S_mo_212683.main := by
  classical
  intro P _ _
  open PosetPatterns in
  have h (w : {w : Word P // ¬ ContainsA w}) :
      ∃ v, Relation.ReflTransGen Step w.val v ∧ ¬ ContainsB v := by
    apply terminal_aux (cost w.val) w.val rfl
    intro j k m n ha hb
    exact (w.property ((hasA _).mpr ⟨j, k, ha⟩)).elim
  let f (w : {w : PosetPatterns.Word P // ¬ ContainsA w}) :
      {v : PosetPatterns.Word P // ¬ ContainsB v} :=
    ⟨(h w).choose, (h w).choose_spec.2⟩
  apply Nat.card_le_card_of_injective f
  intro u w huv
  apply Subtype.ext
  have he : (h u).choose = (h w).choose := congrArg Subtype.val huv
  have hp := (h w).choose_spec.1
  rw [← he] at hp
  exact PosetPatterns.path_unique (h u).choose_spec.1 u.property w.property hp
