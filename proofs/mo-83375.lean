import OMAStatements.S_mo_83375
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_83375

lemma search_spec (x : ℕ) (r : Word) : (search x r).1 = true ↔ ∃ b ∈ r, b.1 = x := by
  induction r with
  | nil => simp [search]
  | cons a l ih =>
    by_cases h : a.1 = x
    · simp only [search, h, if_true, true_iff]
      exact ⟨a, by simp, h⟩
    · simp only [search, h, if_false, ih, List.mem_cons]
      constructor
      · rintro ⟨b, hb, e⟩
        exact ⟨b, Or.inr hb, e⟩
      · rintro ⟨b, rfl | hb, e⟩
        · exact absurd e h
        · exact ⟨b, hb, e⟩

lemma search_cost (x : ℕ) (r : Word) : (search x r).2 ≤ r.length := by
  induction r with
  | nil => simp [search]
  | cons a l ih =>
    by_cases h : a.1 = x
    · simp [search, h]
    · simp only [search, h, if_false, List.length_cons]
      omega

lemma apart_spec (u r : Word) : (apart u r).1 = true ↔ Apart u r := by
  induction u with
  | nil => simp [apart, Apart]
  | cons a u ih =>
    by_cases h : (search a.1 r).1 = true
    · simp only [apart, h, if_true]
      obtain ⟨b, hb, e⟩ := (search_spec _ _).1 h
      constructor
      · intro h; simp at h
      · intro h; exact absurd e.symm (h a (by simp) b hb)
    · simp only [apart, h, if_false]
      have h' : ∀ b ∈ r, a.1 ≠ b.1 := fun b hb e => h ((search_spec _ _).2 ⟨b, hb, e.symm⟩)
      refine Iff.trans (by simp) (ih.trans ?_)
      constructor
      · intro k c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h'
        · exact k c hc
      · intro k c hc
        exact k c (List.mem_cons_of_mem _ hc)

lemma apart_cost (u r : Word) : (apart u r).2 ≤ u.length * r.length := by
  induction u with
  | nil => simp [apart]
  | cons a u ih =>
    have := search_cost a.1 r
    by_cases h : (search a.1 r).1 = true
    · simp only [apart, h, if_true, List.length_cons]
      nlinarith
    · simp only [apart, h, List.length_cons]
      simp only [Bool.false_eq_true, if_false]
      nlinarith

lemma mem_cuts (w p u q : Word) : (p, u, q) ∈ cuts w ↔ w = p ++ u ++ q := by
  simp only [cuts, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, _, j, _, rfl, rfl, rfl⟩
    simp
  · rintro rfl
    refine ⟨p.length, by simp only [List.length_append]; omega, u.length,
      by simp only [List.length_append]; omega, ?_, ?_, ?_⟩ <;> simp

lemma cuts_length (w : Word) : (cuts w).length = (w.length + 1) * (w.length + 1) := by
  simp [cuts, List.length_flatMap]

lemma find_none (l : List (Word × Word × Word)) (h : (find l).1 = none) :
    ∀ p u q, (p, u, q) ∈ l → Apart u (p ++ q) → u = [] ∨ p ++ q = [] := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨p, u, q⟩ := t
    intro p' u' q' hm ha
    by_cases h1 : u = [] ∨ p ++ q = []
    · rw [find, if_pos h1] at h
      rcases List.mem_cons.1 hm with e | hm
      · cases e; exact h1
      · exact ih h _ _ _ hm ha
    · rw [find, if_neg h1] at h
      by_cases h2 : (apart u (p ++ q)).1 = true
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2] at h
        rcases List.mem_cons.1 hm with e | hm
        · cases e; exact absurd ((apart_spec _ _).2 ha) h2
        · exact ih h _ _ _ hm ha

lemma find_some (l : List (Word × Word × Word)) (p u q : Word)
    (h : (find l).1 = some (p, u, q)) :
    (p, u, q) ∈ l ∧ Apart u (p ++ q) ∧ u ≠ [] ∧ p ++ q ≠ [] := by
  induction l with
  | nil => simp [find] at h
  | cons t l ih =>
    obtain ⟨p', u', q'⟩ := t
    by_cases h1 : u' = [] ∨ p' ++ q' = []
    · rw [find, if_pos h1] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    · rw [find, if_neg h1] at h
      by_cases h2 : (apart u' (p' ++ q')).1 = true
      · rw [if_pos h2] at h
        cases h
        exact ⟨by simp, (apart_spec _ _).1 h2, fun e => h1 (Or.inl e), fun e => h1 (Or.inr e)⟩
      · rw [if_neg h2] at h
        exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

lemma find_cost (K : ℕ) (l : List (Word × Word × Word))
    (hl : ∀ p u q, (p, u, q) ∈ l → u.length * (p ++ q).length ≤ K) :
    (find l).2 ≤ l.length * K := by
  induction l with
  | nil => simp [find]
  | cons t l ih =>
    obtain ⟨p, u, q⟩ := t
    have h0 := ih fun p u q h => hl p u q (List.mem_cons_of_mem _ h)
    have h3 := (apart_cost u (p ++ q)).trans (hl p u q (by simp))
    rw [find, List.length_cons, Nat.succ_mul]
    split_ifs
    · omega
    · show (apart u (p ++ q)).2 ≤ _
      omega
    · show (apart u (p ++ q)).2 + (find l).2 ≤ _
      omega

lemma find_cuts_cost (w : Word) (M : ℕ) (h : w.length ≤ M) :
    (find (cuts w)).2 ≤ (M + 1) ^ 4 := by
  have h1 := find_cost ((M + 1) * (M + 1)) (cuts w) (by
    intro p u q hm
    rw [mem_cuts] at hm
    subst hm
    simp only [List.length_append] at h ⊢
    exact Nat.mul_le_mul (by omega) (by omega))
  rw [cuts_length] at h1
  refine h1.trans ?_
  calc _ ≤ ((M + 1) * (M + 1)) * ((M + 1) * (M + 1)) := by gcongr
    _ = _ := by ring

lemma split_spec (n : ℕ) : ∀ w : Word, w.length ≤ n →
    Built (split n w).1 w ∧ (∀ v ∈ (split n w).1, PrimeWord v) := by
  induction n with
  | zero =>
    intro w hw
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨Built.nil, by simp [split]⟩
  | succ n ih =>
    intro w hw
    by_cases h0 : w = []
    · subst h0
      simp only [split, if_true]
      exact ⟨Built.nil, by simp⟩
    · rw [split, if_neg h0]
      rcases hf : find (cuts w) with ⟨_ | ⟨p, u, q⟩, c⟩
      · refine ⟨Built.one w, ?_⟩
        intro v hv
        have : v = w := by simpa using hv
        subst this
        refine ⟨h0, fun p u q e ha => ?_⟩
        exact find_none _ (by rw [hf]) p u q ((mem_cuts _ _ _ _).2 e) ha
      · obtain ⟨h1, h2, h3, h4⟩ := find_some (cuts w) p u q (by rw [hf])
        rw [mem_cuts] at h1
        subst h1
        have l3 := List.length_pos_iff.2 h3
        have l4 := List.length_pos_iff.2 h4
        simp only [List.length_append] at hw l4
        have a := ih (p ++ q) (by simp only [List.length_append]; omega)
        have b := ih u (by omega)
        refine ⟨Built.sum a.1 b.1 h2, ?_⟩
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact a.2 v hv
        · exact b.2 v hv

lemma split_cost (M n : ℕ) : ∀ w : Word, w.length ≤ M → w ≠ [] →
    (split n w).2 + (M + 1) ^ 4 ≤ 2 * w.length * (M + 1) ^ 4 := by
  induction n with
  | zero =>
    intro w hw h0
    have := List.length_pos_iff.2 h0
    simp only [split]
    nlinarith [Nat.zero_le ((M + 1) ^ 4)]
  | succ n ih =>
    intro w hw h0
    have l0 := List.length_pos_iff.2 h0
    have hc := find_cuts_cost w M hw
    rw [split, if_neg h0]
    rcases hf : find (cuts w) with ⟨_ | ⟨p, u, q⟩, c⟩
    · rw [hf] at hc
      simp only at hc ⊢
      nlinarith [Nat.zero_le ((M + 1) ^ 4)]
    · obtain ⟨h1, h2, h3, h4⟩ := find_some (cuts w) p u q (by rw [hf])
      rw [mem_cuts] at h1
      subst h1
      rw [hf] at hc
      simp only [List.length_append] at hw hc ⊢
      have a := ih (p ++ q) (by simp only [List.length_append]; omega) h4
      have b := ih u (by omega) h3
      simp only [List.length_append] at a
      nlinarith

lemma built_inv {B : List Word} {w : Word} (h : Built B w) : (∀ v ∈ B, PrimeWord v) →
    (w = [] ∧ B = []) ∨ B = [w] ∨ ∃ p u q A C, w = p ++ u ++ q ∧ Apart u (p ++ q) ∧ u ≠ [] ∧
      p ++ q ≠ [] ∧ Built A (p ++ q) ∧ Built C u ∧ B = A ++ C ∧
      (∀ v ∈ A, PrimeWord v) ∧ (∀ v ∈ C, PrimeWord v) := by
  induction h with
  | nil => intro _; simp
  | one w => intro _; simp
  | @sum A C p u q hA hC ha iA iC =>
    intro hp
    have pA : ∀ v ∈ A, PrimeWord v := fun v hv => hp v (List.mem_append_left _ hv)
    have pC : ∀ v ∈ C, PrimeWord v := fun v hv => hp v (List.mem_append_right _ hv)
    by_cases hu : u = []
    · have : C = [] := by
        rcases iC pC with h | h | ⟨p', u', q', _, _, e, _, h, _⟩
        · exact h.2
        · exact absurd hu (pC u (by simp [h])).1
        · rw [hu] at e; simp at e; exact absurd e.2.1 h
      subst this; subst hu
      simpa using iA pA
    · by_cases hq : p ++ q = []
      · have : A = [] := by
          rcases iA pA with h | h | ⟨p', u', q', _, _, e, _, h, _⟩
          · exact h.2
          · exact absurd hq (pA _ (by rw [h]; simp)).1
          · rw [hq] at e; simp at e; exact absurd e.2.1 h
        subst this
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hq
        simpa using iC pC
      · exact Or.inr (Or.inr ⟨p, u, q, A, C, rfl, ha, hu, hq, hA, hC, rfl, pA, pC⟩)

abbrev F (w : Word) : List Word := (factor w).1

lemma F_built (w : Word) : Built (F w) w := (split_spec _ w le_rfl).1
lemma F_prime (w : Word) : ∀ v ∈ F w, PrimeWord v := (split_spec _ w le_rfl).2

/-- additivity of the factor list, for words shorter than n -/
def Add (n : ℕ) : Prop := ∀ p u q : Word, (p ++ u ++ q).length < n → Apart u (p ++ q) →
  (F (p ++ u ++ q) : Multiset Word) = (F (p ++ q) : Multiset Word) + (F u : Multiset Word)

lemma confl_aux (n : ℕ) (H : Add n) (p u q p' u' q' : Word)
    (hn : (p ++ u ++ q).length = n) (e : p ++ u ++ q = p' ++ u' ++ q')
    (h1 : Apart u (p ++ q)) (h2 : Apart u' (p' ++ q')) (n1 : u ≠ []) (n2 : p ++ q ≠ [])
    (n1' : u' ≠ []) (n2' : p' ++ q' ≠ []) (hl : p.length ≤ p'.length) :
    (F (p ++ q) : Multiset Word) + (F u : Multiset Word)
      = (F (p' ++ q') : Multiset Word) + (F u' : Multiset Word) := by
  have l1 := List.length_pos_iff.2 n1
  have l2 := List.length_pos_iff.2 n2
  have l1' := List.length_pos_iff.2 n1'
  have l2' := List.length_pos_iff.2 n2'
  have hn' : (p' ++ u' ++ q').length = n := by rw [← e, hn]
  obtain ⟨x, rfl⟩ : ∃ x, p' = p ++ x := by
    have : p <+: p' := List.prefix_of_prefix_length_le (l₃ := p ++ u ++ q)
      (by simp) (by rw [e]; simp) hl
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx.symm⟩
  simp only [List.append_assoc, List.append_cancel_left_eq] at e
  rcases List.append_eq_append_iff.1 e with ⟨b, rfl, rfl⟩ | ⟨y, rfl, e2⟩
  · -- disjoint arcs
    simp only [List.length_append] at *
    have a1 := H (p ++ b) u' q' (by simp only [List.length_append]; omega)
      (by simp only [Apart, List.mem_append] at *; grind)
    have a2 := H p u (b ++ q') (by simp only [List.length_append]; omega)
      (by simp only [Apart, List.mem_append] at *; grind)
    simp only [List.append_assoc] at *
    rw [a1, a2]
    abel
  · rcases List.append_eq_append_iff.1 e2 with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
    · -- nested arcs
      simp only [List.length_append] at *
      have a1 := H p (x ++ z) q (by simp only [List.length_append]; omega)
        (by simp only [Apart, List.mem_append] at *; grind)
      have a2 := H x u' z (by simp only [List.length_append]; omega)
        (by simp only [Apart, List.mem_append] at *; grind)
      simp only [List.append_assoc] at *
      rw [a1, a2]
      abel
    · -- overlapping arcs
      simp only [List.length_append] at *
      have a1 := H p z q' (by simp only [List.length_append]; omega)
        (by simp only [Apart, List.mem_append] at *; grind)
      have a2 := H p x q' (by simp only [List.length_append]; omega)
        (by simp only [Apart, List.mem_append] at *; grind)
      have a3 := H x y [] (by simp only [List.length_append, List.length_nil]; omega)
        (by simp only [Apart, List.mem_append] at *; grind)
      have a4 := H [] y z (by simp only [List.length_append, List.length_nil]; omega)
        (by simp only [Apart, List.mem_append] at *; grind)
      simp only [List.append_assoc, List.append_nil, List.nil_append] at *
      rw [a1, a2, a3, a4]
      abel

lemma confl (n : ℕ) (H : Add n) (p u q p' u' q' : Word)
    (hn : (p ++ u ++ q).length = n) (e : p ++ u ++ q = p' ++ u' ++ q')
    (h1 : Apart u (p ++ q)) (h2 : Apart u' (p' ++ q')) (n1 : u ≠ []) (n2 : p ++ q ≠ [])
    (n1' : u' ≠ []) (n2' : p' ++ q' ≠ []) :
    (F (p ++ q) : Multiset Word) + (F u : Multiset Word)
      = (F (p' ++ q') : Multiset Word) + (F u' : Multiset Word) := by
  rcases le_total p.length p'.length with hl | hl
  · exact confl_aux n H p u q p' u' q' hn e h1 h2 n1 n2 n1' n2' hl
  · exact (confl_aux n H p' u' q' p u q (e ▸ hn) e.symm h2 h1 n1' n2' n1 n2 hl).symm

lemma uniq (n : ℕ) : ∀ w : Word, w.length = n → ∀ B : List Word, Built B w →
    (∀ v ∈ B, PrimeWord v) → (B : Multiset Word) = (F w : Multiset Word) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw B hB pB
  have H : Add n := by
    intro p u q hl ha
    have := ih _ hl _ rfl (F (p ++ q) ++ F u) (Built.sum (F_built _) (F_built _) ha) (by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact F_prime _ v hv
      · exact F_prime _ v hv)
    rw [← this, Multiset.coe_add]
  have key : ∀ B : List Word, Built B w → (∀ v ∈ B, PrimeWord v) →
      (w = [] ∧ B = []) ∨ B = [w] ∨ ∃ p u q, w = p ++ u ++ q ∧ Apart u (p ++ q) ∧ u ≠ [] ∧
      p ++ q ≠ [] ∧ (B : Multiset Word) = (F (p ++ q) : Multiset Word) + (F u : Multiset Word) := by
    intro B hB pB
    rcases built_inv hB pB with h | h | ⟨p, u, q, A, C, e, ha, h3, h4, hA, hC, rfl, pA, pC⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨p, u, q, e, ha, h3, h4, ?_⟩)
      have l3 := List.length_pos_iff.2 h3
      have l4 := List.length_pos_iff.2 h4
      subst e
      simp only [List.length_append] at hw l4
      rw [← ih _ (by simp only [List.length_append]; omega) (p ++ q) rfl A hA pA,
        ← ih _ (by omega) u rfl C hC pC, Multiset.coe_add]
  have np : ∀ B : List Word, (∀ v ∈ B, PrimeWord v) → B = [w] → PrimeWord w := by
    intro B pB h; exact pB w (by simp [h])
  rcases key B hB pB with h | h | ⟨p, u, q, e, ha, h3, h4, h5⟩ <;>
  rcases key (F w) (F_built w) (F_prime w) with h' | h' | ⟨p', u', q', e', ha', h3', h4', h5'⟩
  · rw [h.2, h'.2]
  · exact absurd h.1 (np _ (F_prime w) h').1
  · rw [h.1] at e'; simp at e'; exact absurd e'.2.1 h3'
  · exact absurd h'.1 (np _ pB h).1
  · rw [h, h']
  · exact absurd ((np _ pB h).2 _ _ _ e' ha') (by tauto)
  · rw [h'.1] at e; simp at e; exact absurd e.2.1 h3
  · exact absurd ((np _ (F_prime w) h').2 _ _ _ e ha) (by tauto)
  · rw [h5, h5']
    exact confl n H p u q p' u' q' (e ▸ hw) (e ▸ e') ha ha' h3 h4 h3' h4'

lemma count_zero {u r : Word} (h : Apart u r) (a : Letter) (ha : a ∈ u) :
    (r.map Prod.fst).count a.1 = 0 := by
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
  exact h a ha b hb e.symm

lemma gauss_split {p u q : Word} (h : Gauss (p ++ u ++ q)) (ha : Apart u (p ++ q)) :
    Gauss (p ++ q) ∧ Gauss u := by
  constructor
  · intro a hm
    have h1 := h a (by simp only [List.mem_append] at *; tauto)
    have h2 := count_zero (u := p ++ q) (r := u) (fun x hx y hy e => ha y hy x hx e.symm) a hm
    simp only [List.map_append, List.count_append] at *
    omega
  · intro a hm
    have h1 := h a (by simp only [List.mem_append] at *; tauto)
    have h2 := count_zero ha a hm
    simp only [List.map_append, List.count_append] at *
    omega

lemma gauss_even {u : Word} (h : Gauss u) : Even u.length := by
  have h1 := List.sum_toFinset_count_eq_length (u.map Prod.fst)
  rw [List.length_map] at h1
  rw [← h1]
  refine Finset.even_sum _ fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
  rw [h a ha]
  exact even_two

lemma alt_remove (u : Word) (n : ℕ) (hu : u.length = 2 * n) : ∀ p q : Word,
    Alternating (p ++ u ++ q) → Alternating (p ++ q) := by
  induction n generalizing u with
  | zero =>
    intro p q h
    have : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simpa using h
  | succ n ih =>
    intro p q h
    match u, hu with
    | a :: b :: u, hu =>
      refine ih u (by simp at hu; omega) p q ?_
      have h' : Alternating (p ++ (a :: b :: (u ++ q))) := by simpa using h
      rw [List.append_assoc]
      unfold Alternating at *
      rw [List.isChain_append] at h' ⊢
      obtain ⟨h1, h2, h3⟩ := h'
      rw [List.isChain_cons_cons] at h2
      obtain ⟨h4, h5⟩ := h2
      rw [List.isChain_cons] at h5
      refine ⟨h1, h5.2, ?_⟩
      intro x hx y hy
      have k1 := h3 x hx a (by simp)
      have k2 := h5.1 y hy
      revert k1 k2 h4
      cases x.2.1 <;> cases y.2.1 <;> cases a.2.1 <;> cases b.2.1 <;> simp

lemma built_gauss {B : List Word} {w : Word} (h : Built B w) : Gauss w →
    ∀ v ∈ B, Gauss v ∧ (Alternating w → Alternating v) := by
  induction h with
  | nil => simp
  | one w => intro h v hv; simp at hv; subst hv; exact ⟨h, id⟩
  | @sum A C p u q hA hC ha iA iC =>
    intro hg v hv
    obtain ⟨g1, g2⟩ := gauss_split hg ha
    rcases List.mem_append.1 hv with hv | hv
    · refine ⟨(iA g1 v hv).1, fun hw => (iA g1 v hv).2 ?_⟩
      obtain ⟨n, hn⟩ := gauss_even g2
      exact alt_remove u n (by omega) p q hw
    · refine ⟨(iC g2 v hv).1, fun hw => (iC g2 v hv).2 ?_⟩
      unfold Alternating at *
      exact (List.isChain_append.1 (List.isChain_append.1 hw).1).2.1

lemma prime_reduced {v : Word} (hg : Gauss v) (hp : PrimeWord v) (hl : 2 < v.length) :
    Reduced v := by
  intro p a u b q e hab ha
  have hc := hg a (by rw [e]; simp)
  rw [e] at hc
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, hab] at hc
  simp only [beq_self_eq_true, if_true] at hc
  have z : (u.map Prod.fst).count b.1 = 0 := by omega
  have z1 : (p.map Prod.fst).count b.1 = 0 := by omega
  have z2 : (q.map Prod.fst).count b.1 = 0 := by omega
  rw [List.count_eq_zero] at z z1 z2
  have m : ∀ (r : Word), b.1 ∉ r.map Prod.fst → ∀ x ∈ r, x.1 ≠ b.1 :=
    fun r h x hx e => h (e ▸ List.mem_map_of_mem hx)
  have hu : u = [] := by
    rcases hp.2 (p ++ [a]) u (b :: q) (by rw [e]; simp) (by
      intro x hx y hy
      have hxb := m u z x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (hy | rfl) | rfl | hy
      · exact ha x hx y (by simp [hy])
      · rw [hab]; exact hxb
      · exact hxb
      · exact ha x hx y (by simp [hy])) with h | h
    · exact h
    · simp at h
  subst hu
  rcases hp.2 p [a, b] q (by rw [e]; simp) (by
    intro x hx y hy
    have hy' : y.1 ≠ b.1 := by
      rcases List.mem_append.1 hy with hy | hy
      · exact m p z1 y hy
      · exact m q z2 y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hab]; exact hy'.symm
    · exact hy'.symm) with h | h
  · simp at h
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
    rw [e] at hl; simp at hl

lemma cost (w : Word) : (factor w).2 ≤ 2 * (w.length + 1) ^ 5 := by
  by_cases h : w = []
  · subst h; simp [factor, split]
  · have := split_cost w.length w.length w le_rfl h
    unfold factor
    calc _ ≤ 2 * w.length * (w.length + 1) ^ 4 := by omega
      _ ≤ 2 * (w.length + 1) * (w.length + 1) ^ 4 := by gcongr; omega
      _ = _ := by ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_83375.main := by
  intro w
  refine ⟨F_built w, F_prime w, cost w, ?_, ?_, ?_⟩
  · intro hg v hv
    have h := built_gauss (F_built w) hg v hv
    exact ⟨h.1, prime_reduced h.1 (F_prime w v hv), h.2⟩
  · intro B hB pB
    exact Multiset.coe_eq_coe.1 (uniq _ w rfl B hB pB)
  · constructor
    · intro hp
      rcases built_inv (F_built w) (F_prime w) with h | h | ⟨p, u, q, A, C, e, ha, h3, h4, _⟩
      · exact absurd h.1 hp.1
      · exact h
      · exact absurd (hp.2 _ _ _ e ha) (by tauto)
    · intro h
      exact F_prime w w (by rw [F, h]; simp)
