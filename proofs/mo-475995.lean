import OMAStatements.S_mo_475995
open OMA.S_mo_475995
open Filter Finset
open scoped Topology BigOperators

namespace Rearrange475995

def pos (a : ℕ → ℝ) (i : ℕ) : ℝ := max (a i) 0

def ps (a : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∑ i ∈ s, a i

lemma parts (a : ℕ → ℝ) (i : ℕ) :
    pos a i - pos (fun j => -a j) i = a i ∧
    pos a i + pos (fun j => -a j) i = |a i| := by
  by_cases h : 0 ≤ a i
  · simp [pos, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · have hh : a i ≤ 0 := le_of_not_ge h
    simp [pos, max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), abs_of_nonpos hh]

lemma unbounded (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun n => ps a (range n)) atTop (𝓝 L))
    (ha : ¬ Summable (fun n => |a n|)) :
    ∀ B : ℝ, ∃ n, B < ps (pos a) (range n) := by
  intro B
  by_contra! h
  obtain ⟨D, hD⟩ := hL.bddBelow_range
  have hd (n : ℕ) : D ≤ ps a (range n) := hD ⟨n, rfl⟩
  have he (n : ℕ) : ps (pos a) (range n) -
      ps (pos (fun j => -a j)) (range n) = ps a (range n) := by
    unfold ps
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (parts a i).1
  apply ha
  apply summable_of_sum_range_le (c := B + (B - D)) (fun n => abs_nonneg (a n))
  intro n
  have hh : ps (fun i => |a i|) (range n) =
      ps (pos a) (range n) + ps (pos (fun j => -a j)) (range n) := by
    unfold ps
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (parts a i).2.symm
  change ps (fun i => |a i|) (range n) ≤ _
  rw [hh]
  linarith [h n, hd n, he n]

lemma pos_le {a : ℕ → ℝ} {s t : Finset ℕ}
    (h : s ⊆ t) : ps (pos a) s ≤ ps (pos a) t :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => le_max_right (a i) 0

lemma available (a : ℕ → ℝ)
    (ha : ∀ B : ℝ, ∃ n, B < ps (pos a) (range n)) (s : Finset ℕ) :
    ∃ i, i ∉ s ∧ 0 ≤ a i := by
  by_contra! h
  obtain ⟨n, hn⟩ := ha (ps (pos a) s)
  have he : ps (pos a) s = ps (pos a) (s ∪ range n) := by
    apply sum_subset (fun i hi => mem_union_left _ hi)
    intro i _ hi
    exact max_eq_right (le_of_lt (h i hi))
  have hl : ps (pos a) (range n) ≤ ps (pos a) (s ∪ range n) :=
    pos_le (fun i hi => mem_union_right _ hi)
  linarith

def states (next : Finset ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (next (states next n)) (states next n)

lemma visit {S : ℕ → Finset ℕ} (hm : Monotone S) (t : Finset ℕ) (N : ℕ)
    (h : ∀ i ∈ t, ∃ n, i ∈ S n) : ∃ n ≥ N, t ⊆ S n := by
  induction t using Finset.induction_on with
  | empty => exact ⟨N, le_rfl, empty_subset _⟩
  | @insert i t hi ih =>
    obtain ⟨n, hn, ht⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨m, hm'⟩ := h i (mem_insert_self _ _)
    refine ⟨max n m, hn.trans (le_max_left _ _), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hm (le_max_right _ _) hm'
    · exact hm (le_max_left _ _) (ht hj)

lemma escape (b : ℕ → ℝ) (S : ℕ → Finset ℕ) (p : ℕ → ℕ)
    (hm : Monotone S)
    (hs : ∀ n, S (n+1) = insert (p n) (S n))
    (hf : ∀ n, p n ∉ S n)
    (hu : ∀ B : ℝ, ∃ n, B < ps (pos b) (range n))
    (N : ℕ) (B : ℝ)
    (hcover : ∀ i, 0 ≤ b i → ∃ n, i ∈ S n)
    (hstep : ∀ n ≥ N, 0 ≤ b (p n))
    (hbound : ∀ n ≥ N, ps b (S n) ≤ B) : False := by
  classical
  have hd : ∀ n ≥ N, ps (pos b) (S n) - ps b (S n) =
      ps (pos b) (S N) - ps b (S N) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      unfold ps at *
      rw [hs, sum_insert (hf n), sum_insert (hf n)]
      rw [show pos b (p n) = b (p n) from max_eq_left (hstep n hn)]
      linarith
  obtain ⟨k, hk⟩ := hu (B + (ps (pos b) (S N) - ps b (S N)))
  let t := (range k).filter (fun i => 0 ≤ b i)
  have he : ps (pos b) t = ps (pos b) (range k) := by
    refine sum_subset (filter_subset _ _) ?_
    intro i hi ht
    apply max_eq_right
    by_contra! hh
    exact ht (mem_filter.mpr ⟨hi, hh.le⟩)
  obtain ⟨n, hn, ht⟩ := visit hm t N (fun i hi => hcover i (mem_filter.mp hi).2)
  have hl := pos_le (a := b) ht
  rw [he] at hl
  linarith [hd n hn, hbound n hn]

lemma inj_atTop (p : ℕ → ℕ) (hp : Function.Injective p) :
    Tendsto p atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro i
  have hfin : (p ⁻¹' (↑(range i) : Set ℕ)).Finite := by
    exact (range i).finite_toSet.preimage hp.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N+1, fun n hn => ?_⟩
  by_contra! hh
  have hle : n ≤ N := hN (show p n ∈ range i from mem_range.mpr hh)
  omega

end Rearrange475995

open Rearrange475995

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_475995.main := by
  classical
  intro a ⟨L, hL⟩ ha x
  change Tendsto (fun n => ps a (range n)) atTop (𝓝 L) at hL
  let b : ℕ → ℝ := fun i => -a i
  have hneg (s : Finset ℕ) : ps b s = -ps a s := sum_neg_distrib _
  have hbL : Tendsto (fun n => ps b (range n)) atTop (𝓝 (-L)) := by
    simpa only [hneg] using hL.neg
  have hu := unbounded a L hL ha
  have huv := unbounded b (-L) hbL (by simpa [b] using ha)
  let P (s : Finset ℕ) (i : ℕ) := i ∉ s ∧
    if ps a s ≤ x then 0 ≤ a i else 0 ≤ b i
  have hP (s : Finset ℕ) : ∃ i, P s i := by
    by_cases h : ps a s ≤ x
    · simpa [P, h] using available a hu s
    · simpa [P, h] using available b huv s
  let next (s : Finset ℕ) := Nat.find (hP s)
  let S := states next
  let p (n : ℕ) := next (S n)
  have hspec (n : ℕ) : P (S n) (p n) := Nat.find_spec (hP (S n))
  have hmin (n i : ℕ) (hi : P (S n) i) : p n ≤ i := Nat.find_min' (hP (S n)) hi
  have hf (n : ℕ) : p n ∉ S n := (hspec n).1
  have hs (n : ℕ) : S (n+1) = insert (p n) (S n) := rfl
  have hm : Monotone S := monotone_nat_of_le_succ (fun n => by
    rw [hs]
    exact subset_insert _ _)
  have hins (n : ℕ) : p n ∈ S (n+1) := by rw [hs]; exact mem_insert_self _ _
  have hlt : ∀ m n : ℕ, m < n → p m ≠ p n := by
    intro m n hmn he
    exact hf n (he ▸ hm hmn (hins m))
  have hp : Function.Injective p := by
    intro m n he
    rcases lt_trichotomy m n with h | h | h
    · exact (hlt m n h he).elim
    · exact h
    · exact (hlt n m h he.symm).elim
  have hpTop := inj_atTop p hp
  have hcover (C : ℕ → Prop) (i : ℕ)
      (hlate : ∀ N, ∃ n ≥ N, C n)
      (hel : ∀ n, C n → i ∉ S n → P (S n) i) : ∃ n, i ∈ S n := by
    by_contra! h
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hpTop (i+1)
    obtain ⟨n, hn, hc⟩ := hlate N
    exact (Nat.not_succ_le_self i) ((hN n hn).trans (hmin n i (hel n hc (h n))))
  have hpos (n : ℕ) (h : ps a (S n) ≤ x) : 0 ≤ a (p n) := by
    simpa only [if_pos h] using (hspec n).2
  have hnegstep (n : ℕ) (h : ¬ ps a (S n) ≤ x) : 0 ≤ b (p n) := by
    simpa only [if_neg h] using (hspec n).2
  have hbelow (N : ℕ) : ∃ n ≥ N, ps a (S n) ≤ x := by
    by_contra! H
    have H' (n : ℕ) (hn : N ≤ n) : ¬ ps a (S n) ≤ x := not_le.mpr (H n hn)
    refine escape b S p hm hs hf huv N (-x) ?_ (fun n hn => hnegstep n (H' n hn)) ?_
    · intro i hi
      apply hcover (fun n => ¬ ps a (S n) ≤ x) i
      · intro M
        exact ⟨max M N, le_max_left _ _, H' _ (le_max_right _ _)⟩
      · intro n hn hmiss
        exact ⟨hmiss, by simpa only [if_neg hn] using hi⟩
    · intro n hn
      rw [hneg]
      linarith [H n hn]
  have habove (N : ℕ) : ∃ n ≥ N, x < ps a (S n) := by
    by_contra! H
    refine escape a S p hm hs hf hu N x ?_ (fun n hn => hpos n (H n hn)) H
    intro i hi
    apply hcover (fun n => ps a (S n) ≤ x) i
    · intro M
      exact ⟨max M N, le_max_left _ _, H _ (le_max_right _ _)⟩
    · intro n hn hmiss
      exact ⟨hmiss, by simpa only [if_pos hn] using hi⟩
  have hsurj : Function.Surjective p := by
    intro i
    have hv : ∃ n, i ∈ S n := by
      by_cases hi : 0 ≤ a i
      · apply hcover (fun n => ps a (S n) ≤ x) i hbelow
        intro n hn hmiss
        exact ⟨hmiss, by simpa only [if_pos hn] using hi⟩
      · apply hcover (fun n => x < ps a (S n)) i habove
        intro n hn hmiss
        exact ⟨hmiss, by simpa only [if_neg (not_le.mpr hn), b] using neg_nonneg.mpr (le_of_not_ge hi)⟩
    obtain ⟨n, hn⟩ := hv
    induction n with
    | zero => exact (notMem_empty i hn).elim
    | succ n ih =>
      rw [hs, mem_insert] at hn
      exact hn.elim (fun h => ⟨n, h.symm⟩) ih
  refine ⟨p, ⟨hp, hsurj⟩, ?_⟩
  have hsum (n : ℕ) : ps a (S (n+1)) = a (p n) + ps a (S n) := by
    unfold ps
    rw [hs, sum_insert (hf n)]
  have heq (n : ℕ) : (∑ i ∈ range n, a (p i)) = ps a (S n) := by
    induction n with
    | zero => simp [ps, S, states]
    | succ n ih => rw [sum_range_succ, ih, hsum, add_comm]
  simp only [heq]
  have hadd : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun n => ⟨n, fun m hm => by omega⟩)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa [Function.comp_def, ps, sum_range_succ] using (hL.comp hadd).sub hL
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ha0.comp hpTop) ε hε
  have hsmall (n : ℕ) (hn : N ≤ n) : -ε < a (p n) ∧ a (p n) < ε := by
    have hh := hN n hn
    simpa [Real.dist_eq, abs_lt, Function.comp_def] using hh
  obtain ⟨u, hu', hu⟩ := hbelow N
  obtain ⟨v, hv', hv⟩ := habove N
  have hup : ∀ n ≥ u, ps a (S n) < x + ε := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      rw [hsum]
      by_cases hc : ps a (S n) ≤ x
      · linarith [(hsmall n (hu'.trans hn)).2]
      · have hh := hnegstep n hc
        change 0 ≤ -a (p n) at hh
        linarith
  have hlo : ∀ n ≥ v, x - ε < ps a (S n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      rw [hsum]
      by_cases hc : ps a (S n) ≤ x
      · linarith [hpos n hc]
      · linarith [(hsmall n (hv'.trans hn)).1, lt_of_not_ge hc]
  refine ⟨max u v, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hlo n ((le_max_right u v).trans hn)]
  · linarith [hup n ((le_max_left u v).trans hn)]
