import OMAStatements.S_mo_87386
import Mathlib

/-!
Proof of mo-87386 (solution: all five clauses are true).
Proved: clause_scan (clause 1), clause_best (clause 2), clause_increasing (LP value 1/5),
clause_repeated (LP value 23/80, primal and dual certificates).
clause_count_limit: weighted Cesaro lemma (`weighted`) applied to the nested sums s1, s2, s3.
clause_pack_limit: LP optimum by compactness (`lp_exists`); upper bound by clamping the empirical
packing point (`clamp`, `pack_count`, `pack_upper`); lower bound by a block construction
(`block_pack`, `equi_bound`, `pack_lower`).
-/

namespace OMA.P_mo_87386

open OMA.S_mo_87386 Filter Topology

lemma inc_inj : ∀ i j : Fin 3, inc i = inc j → i = j := by decide

lemma zig_inj : ∀ i j : Fin 4, zig i = zig j → i = j := by decide

lemma sum_increasing (f : Pattern → ℝ) : ∑ t ∈ increasing, f t = ∑ i : Fin 3, f (inc i) := by
  rw [increasing, Finset.sum_image (fun i _ j _ h => inc_inj i j h)]

lemma sum_repeated (f : Pattern → ℝ) : ∑ t ∈ repeated, f t = ∑ i : Fin 4, f (zig i) := by
  rw [repeated, Finset.sum_image (fun i _ j _ h => zig_inj i j h)]

lemma mult_inc : ∀ i : Fin 3, S_mo_87386.multiplicity (inc i) 2 = 1 := by decide

theorem clause_increasing : IsGreatest (objectives increasing (fun _ => 1 / 5)) (1 / 5) := by
  constructor
  · refine ⟨fun t => if t = inc 0 then 1 / 5 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro t _
      dsimp only
      split_ifs <;> norm_num
    · intro a
      rw [sum_increasing, Fin.sum_univ_three]
      have h1 : inc 1 ≠ inc 0 := by decide
      have h2 : inc 2 ≠ inc 0 := by decide
      simp only [if_true, h1, h2, if_false, mul_zero, add_zero]
      have : S_mo_87386.multiplicity (inc 0) a ≤ 1 := by revert a; decide
      have : (S_mo_87386.multiplicity (inc 0) a : ℝ) ≤ 1 := by exact_mod_cast this
      nlinarith
    · rw [sum_increasing, Fin.sum_univ_three]
      have h1 : inc 1 ≠ inc 0 := by decide
      have h2 : inc 2 ≠ inc 0 := by decide
      simp [h1, h2]
  · rintro r ⟨x, ⟨hx0, hx⟩, rfl⟩
    have h := hx 2
    rw [sum_increasing] at h ⊢
    simp only [mult_inc, Nat.cast_one, one_mul] at h
    exact h

lemma mult_zig : ∀ i : Fin 4, ∀ a : Letter, S_mo_87386.multiplicity (zig i) a =
    (if a = i.castSucc then 2 else 0) + (if a = i.succ then 1 else 0) := by decide

lemma zig_ne : zig 1 ≠ zig 0 ∧ zig 2 ≠ zig 0 ∧ zig 3 ≠ zig 0 ∧ zig 2 ≠ zig 1 ∧
    zig 3 ≠ zig 1 ∧ zig 3 ≠ zig 2 := by decide

theorem clause_repeated : IsGreatest (objectives repeated (fun _ => 1 / 5)) (23 / 80) := by
  obtain ⟨z10, z20, z30, z21, z31, z32⟩ := zig_ne
  constructor
  · refine ⟨fun t => if t = zig 0 then 1 / 10 else if t = zig 1 then 1 / 20 else
      if t = zig 2 then 3 / 40 else if t = zig 3 then 1 / 16 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro t _
      dsimp only
      split_ifs <;> norm_num
    · intro a
      rw [sum_repeated, Fin.sum_univ_four]
      simp only [mult_zig]
      fin_cases a <;> simp [z10, z20, z30, z21, z31, z32, Fin.ext_iff] <;> norm_num
    · rw [sum_repeated, Fin.sum_univ_four]
      simp [z10, z20, z30, z21, z31, z32, Fin.ext_iff]
      norm_num
  · rintro r ⟨x, ⟨hx0, hx⟩, rfl⟩
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    rw [sum_repeated, Fin.sum_univ_four] at h0 h1 h2 h3 ⊢
    simp only [mult_zig] at h0 h1 h2 h3
    simp [z10, z20, z30, z21, z31, z32, Fin.ext_iff] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    linarith

/-- Clause 1: the left-to-right scan counts occurrences. Plan: by induction on n,
(scan w t n) = (number of i < n with w i = t 0, number of i < j < n matching t 0 t 1,
number of i < j < k < n matching t); a strictly monotone triple has exactly one pattern
w ∘ v, so summing over t in F gives the card of occurs. -/
def s1 (w : ℕ → Letter) (t : Pattern) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if w i = t 0 then 1 else 0
def s2 (w : ℕ → Letter) (t : Pattern) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if w j = t 1 then s1 w t j else 0
def s3 (w : ℕ → Letter) (t : Pattern) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if w k = t 2 then s2 w t k else 0

lemma scan_eq (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    scan w t n = (s1 w t n, s2 w t n, s3 w t n) := by
  induction n with
  | zero => simp [scan, s1, s2, s3]
  | succ n ih =>
    rw [scan, ih]
    simp only [s1, s2, s3, Finset.sum_range_succ]

/-- Occurrences of one pattern. -/
def occ1 {n : ℕ} (w : Fin n → Letter) (t : Pattern) : Finset (Triple n) :=
  Finset.univ.filter fun v => StrictMono v ∧ w ∘ v = t

lemma occurs_eq {n : ℕ} (w : Fin n → Letter) (F : Finset Pattern) :
    occurs w F = F.biUnion (fun t => occ1 w t) := by
  ext v
  simp only [occurs, occ1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, h1, rfl⟩
  · rintro ⟨t, ht, h1, rfl⟩; exact ⟨h1, ht⟩

lemma card_occurs {n : ℕ} (w : Fin n → Letter) (F : Finset Pattern) :
    (occurs w F).card = ∑ t ∈ F, (occ1 w t).card := by
  rw [occurs_eq, Finset.card_biUnion]
  intro t _ t' _ htt'
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  simp only [occ1, Finset.mem_filter] at hv hv'
  exact htt' (hv.2.2.symm.trans hv'.2.2)

/-- Piece of clause 1: the triple counter counts occurrences of one pattern. -/
lemma sum_lt (f : ℕ → ℕ) (j n : ℕ) (h : j ≤ n) :
    ∑ i ∈ Finset.range n, (if i < j then f i else 0) = ∑ i ∈ Finset.range j, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma ite_sum (c : Prop) [Decidable c] (s : Finset ℕ) (f : ℕ → ℕ) :
    (if c then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, (if c then f i else 0) := by
  split_ifs <;> simp

/-- The ℕ-triples counted by s3. -/
def P3 (w : ℕ → Letter) (t : Pattern) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter fun x =>
    x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ w x.1 = t 0 ∧ w x.2.1 = t 1 ∧ w x.2.2 = t 2

lemma s3_P3 (w : ℕ → Letter) (t : Pattern) (n : ℕ) : s3 w t n = (P3 w t n).card := by
  have h1 : ∀ j, j ≤ n → s1 w t j =
      ∑ i ∈ Finset.range n, (if i < j then (if w i = t 0 then 1 else 0) else 0) :=
    fun j hj => (sum_lt _ j n hj).symm
  have h2 : ∀ k, k ≤ n → s2 w t k =
      ∑ j ∈ Finset.range n, (if j < k then (if w j = t 1 then s1 w t j else 0) else 0) :=
    fun k hk => (sum_lt _ k n hk).symm
  have hswap : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ),
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k = ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s, f i j k := by
    intro s f
    calc ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k = ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, f i j k :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, f i j k := Finset.sum_comm
      _ = ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s, f i j k :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
  rw [P3, Finset.card_filter, Finset.sum_product, s3]
  simp only [Finset.sum_product]
  rw [hswap]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [h2 k hk.le, ite_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  by_cases hC : w k = t 2 <;> by_cases hjk : j < k <;> by_cases hB : w j = t 1 <;>
    simp only [hC, hjk, hB, if_true, if_false, and_true, and_false, true_and, false_and,
      Finset.sum_const_zero]
  rw [h1 j hj.le]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hij : i < j <;> by_cases hA : w i = t 0 <;> simp [hij, hA]

lemma occ1_P3 (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (occ1 (wordPrefix w n) t).card = (P3 w t n).card := by
  apply Finset.card_bij (fun v _ => ((v 0 : ℕ), (v 1 : ℕ), (v 2 : ℕ)))
  · intro v hv
    simp only [occ1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hm, hw⟩ := hv
    have e0 := congrFun hw 0
    have e1 := congrFun hw 1
    have e2 := congrFun hw 2
    simp only [Function.comp, wordPrefix] at e0 e1 e2
    simp only [P3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨(v 0).isLt, (v 1).isLt, (v 2).isLt⟩, hm (show (0 : Fin 3) < 1 by decide),
      hm (show (1 : Fin 3) < 2 by decide), e0, e1, e2⟩
  · intro v _ v' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
    · exact Fin.ext h2
  · intro x hx
    simp only [P3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨ha, hb, hc⟩, hab, hbc, ea, eb, ec⟩ := hx
    refine ⟨![⟨x.1, ha⟩, ⟨x.2.1, hb⟩, ⟨x.2.2, hc⟩], ?_, ?_⟩
    · simp only [occ1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        · exact hab
        · exact hbc
      · funext i
        fin_cases i
        · exact ea
        · exact eb
        · exact ec
    · rfl

lemma s3_eq (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    s3 w t n = (occ1 (wordPrefix w n) t).card := by
  rw [s3_P3, occ1_P3]

theorem clause_scan (w : ℕ → Letter) (F : Finset Pattern) (n : ℕ) :
    overlapCount w F n = (occurs (wordPrefix w n) F).card := by
  rw [card_occurs, overlapCount]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [scan_eq, s3_eq]

lemma fp_disj {n : ℕ} (u v : Triple n) :
    Disjoint (footprint u) (footprint v) ↔ ∀ i j, u i ≠ v j := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i j e
    exact h (Finset.mem_image_of_mem u (Finset.mem_univ i)) (e ▸ Finset.mem_image_of_mem v
      (Finset.mem_univ j))
  · intro h x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 hx'
    exact h i j e.symm

lemma fp_nonempty {n : ℕ} (v : Triple n) : (footprint v).Nonempty :=
  ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩

/-- Admissible choices for `best l used`. -/
def Good {n : ℕ} (l : List (Triple n)) (used : Finset (Fin n)) (T : Finset (Triple n)) : Prop :=
  T ⊆ l.toFinset ∧ positionDisjoint T ∧ ∀ v ∈ T, Disjoint (footprint v) used

lemma best_spec {n : ℕ} (l : List (Triple n)) (used : Finset (Fin n)) :
    (∀ T, Good l used T → T.card ≤ best l used) ∧
      ∃ T, Good l used T ∧ T.card = best l used := by
  classical
  induction l generalizing used with
  | nil =>
    refine ⟨fun T hT => ?_, ⟨∅, ⟨by simp, fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩, by simp [best]⟩⟩
    have : T = ∅ := Finset.subset_empty.1 (by simpa using hT.1)
    simp [this, best]
  | cons v rest ih =>
    have sub_cons : rest.toFinset ⊆ (v :: rest).toFinset := by
      intro u; simp only [List.mem_toFinset, List.mem_cons]; exact Or.inr
    by_cases hv : Disjoint (footprint v) used
    · have hb : best (v :: rest) used =
          max (best rest used) (1 + best rest (used ∪ footprint v)) := by
        simp only [best, if_pos hv]
      rw [hb]
      obtain ⟨ih1, T1, hT1, hc1⟩ := ih used
      obtain ⟨ih2, T2, hT2, hc2⟩ := ih (used ∪ footprint v)
      constructor
      · intro T hT
        by_cases hvT : v ∈ T
        · have hG : Good rest (used ∪ footprint v) (T.erase v) := by
            refine ⟨?_, ?_, ?_⟩
            · intro u hu
              have hu' := Finset.mem_erase.1 hu
              have := hT.1 hu'.2
              simp only [List.mem_toFinset, List.mem_cons] at this ⊢
              rcases this with h | h
              · exact absurd h hu'.1
              · exact h
            · intro a ha b hb hab
              exact hT.2.1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
            · intro u hu
              have hu' := Finset.mem_erase.1 hu
              rw [Finset.disjoint_union_right]
              exact ⟨hT.2.2 u hu'.2, (fp_disj u v).2 (hT.2.1 u hu'.2 v hvT hu'.1)⟩
          have h1 := ih2 _ hG
          have hc := Finset.card_erase_add_one hvT
          exact le_trans (by omega) (le_max_right _ _)
        · have hG : Good rest used T := by
            refine ⟨fun u hu => ?_, hT.2.1, hT.2.2⟩
            have := hT.1 hu
            simp only [List.mem_toFinset, List.mem_cons] at this ⊢
            rcases this with h | h
            · exact absurd (h ▸ hu) hvT
            · exact h
          exact le_trans (ih1 T hG) (le_max_left _ _)
      · rcases le_total (1 + best rest (used ∪ footprint v)) (best rest used) with hle | hle
        · rw [max_eq_left hle]
          exact ⟨T1, ⟨hT1.1.trans sub_cons, hT1.2.1, hT1.2.2⟩, hc1⟩
        · rw [max_eq_right hle]
          have hvT2 : v ∉ T2 := by
            intro h
            have := hT2.2.2 v h
            rw [Finset.disjoint_union_right] at this
            obtain ⟨x, hx⟩ := fp_nonempty v
            exact Finset.disjoint_left.1 this.2 hx hx
          refine ⟨insert v T2, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro u hu
            rcases Finset.mem_insert.1 hu with h | h
            · subst h; simp
            · exact sub_cons (hT2.1 h)
          · intro a ha b hb hab
            rcases Finset.mem_insert.1 ha with h1 | h1 <;>
              rcases Finset.mem_insert.1 hb with h2 | h2
            · exact absurd (h1.trans h2.symm) hab
            · have := hT2.2.2 b h2
              rw [Finset.disjoint_union_right] at this
              subst h1
              exact (fp_disj a b).1 this.2.symm
            · have := hT2.2.2 a h1
              rw [Finset.disjoint_union_right] at this
              subst h2
              exact (fp_disj a b).1 this.2
            · exact hT2.2.1 a h1 b h2 hab
          · intro u hu
            rcases Finset.mem_insert.1 hu with h | h
            · subst h; exact hv
            · exact Finset.disjoint_of_subset_right Finset.subset_union_left (hT2.2.2 u h)
          · rw [Finset.card_insert_of_notMem hvT2, hc2]
            omega
    · have hb : best (v :: rest) used = best rest used := by
        simp only [best, if_neg hv]
      rw [hb]
      obtain ⟨ih1, T1, hT1, hc1⟩ := ih used
      constructor
      · intro T hT
        apply ih1
        refine ⟨fun u hu => ?_, hT.2.1, hT.2.2⟩
        have := hT.1 hu
        simp only [List.mem_toFinset, List.mem_cons] at this ⊢
        rcases this with h | h
        · subst h; exact absurd (hT.2.2 _ hu) hv
        · exact h
      · exact ⟨T1, ⟨hT1.1.trans sub_cons, hT1.2.1, hT1.2.2⟩, hc1⟩

/-- Clause 2: the exhaustive search computes the packing number. Plan: by induction on
the list, best l used = max card of a position-disjoint subfamily of l.toFinset whose
footprints avoid used (duplicates are harmless: a footprint is nonempty, so a triple cannot be
taken twice). -/
theorem clause_best (n : ℕ) (w : Fin n → Letter) (F : Finset Pattern) (l : List (Triple n))
    (hl : l.toFinset = occurs w F) : best l ∅ = packing w F := by
  classical
  have key := best_spec l ∅
  obtain ⟨T, ⟨hTl, hTd, -⟩, hTc⟩ := key.2
  apply le_antisymm
  · rw [← hTc, packing]
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset, ← hl]
    exact ⟨hTl, hTd⟩
  · rw [packing]
    apply Finset.sup_le
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset, ← hl] at hT
    exact key.1 T ⟨hT.1, hT.2, fun _ _ => Finset.disjoint_empty_right _⟩

section Cesaro
open Asymptotics Finset

lemma isLittleO_of_tendsto_div (k : ℕ) (f : ℕ → ℝ) (r : ℝ)
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ k) atTop (𝓝 r)) :
    (fun n : ℕ => f n - r * (n : ℝ) ^ k) =o[atTop] fun n : ℕ => (n : ℝ) ^ k := by
  rw [isLittleO_iff_tendsto']
  · have h2 : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ k - r) atTop (𝓝 0) := by
      simpa using hf.sub_const r
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with n hn h
    exact absurd h (pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0)))

lemma tendsto_of_isLittleO (k : ℕ) (S : ℕ → ℝ) (L : ℝ)
    (h : (fun n : ℕ => S n - L * (n : ℝ) ^ k) =o[atTop] fun n : ℕ => (n : ℝ) ^ k) :
    Tendsto (fun n : ℕ => S n / (n : ℝ) ^ k) atTop (𝓝 L) := by
  have h1 := h.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => (S n - L * (n : ℝ) ^ k) / (n : ℝ) ^ k + L) atTop (𝓝 (0 + L)) :=
    h1.add_const L
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
  field_simp
  ring

lemma bigO_sum_le (k : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hle : ∀ n, g n ≤ (n : ℝ) ^ (k + 1)) :
    g =O[atTop] fun n : ℕ => (n : ℝ) ^ (k + 1) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (hg n), Real.norm_of_nonneg (by positivity), one_mul]
  exact hle n

/-- Weighted Cesaro lemma: indicator-like weights of density `q` against `f ~ r n^k`. -/
lemma weighted (k : ℕ) (hk : 1 ≤ k) (c : ℕ → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1)
    (q r : ℝ) (hC : Tendsto (fun n : ℕ => (∑ j ∈ range n, c j) / (n : ℝ) ^ 1) atTop (𝓝 q))
    (f : ℕ → ℝ) (hf : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ k) atTop (𝓝 r))
    (hP : ∀ n : ℕ, |∑ j ∈ range n, (j : ℝ) ^ k - (n : ℝ) ^ (k + 1) / (k + 1)| ≤ (n : ℝ) ^ k) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, c j * f j) / (n : ℝ) ^ (k + 1)) atTop
      (𝓝 (q * r / (k + 1))) := by
  apply tendsto_of_isLittleO
  set e : ℕ → ℝ := fun n => f n - r * (n : ℝ) ^ k with he
  set C : ℕ → ℝ := fun n => ∑ j ∈ range n, c j with hCdef
  set d : ℕ → ℝ := fun n => C n - q * (n : ℝ) ^ 1 with hd
  have he_o : e =o[atTop] fun n : ℕ => (n : ℝ) ^ k := isLittleO_of_tendsto_div k f r hf
  have hd_o : d =o[atTop] fun n : ℕ => (n : ℝ) ^ 1 := isLittleO_of_tendsto_div 1 C q hC
  have hnk : ∀ n : ℕ, (n : ℝ) ^ k * (n : ℝ) = (n : ℝ) ^ (k + 1) := fun n => by ring
  have hpow_ge : ∀ j : ℕ, (1 : ℝ) ≤ ((j : ℝ) + 1) ^ k - (j : ℝ) ^ k := by
    intro j
    have h1 : ((j : ℝ) + 1) ^ k = ((j + 1 : ℕ) : ℝ) ^ k := by push_cast; ring
    have h2 : (j : ℕ) ^ k + 1 ≤ (j + 1) ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact Nat.pow_lt_pow_left (Nat.lt_succ_self j) (Nat.succ_ne_zero m)
    have h3 : ((j : ℕ) : ℝ) ^ k + 1 ≤ ((j + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast h2
    rw [h1]; linarith
  have htel : ∀ n : ℕ, ∑ j ∈ range n, (((j : ℝ) + 1) ^ k - (j : ℝ) ^ k) = (n : ℝ) ^ k := by
    intro n
    induction n with
    | zero => simp; exact (zero_pow (by omega)).symm
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  -- piece 1
  have P1 : (fun n : ℕ => ∑ j ∈ range n, c j * e j) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (k + 1) := by
    have h1 : (fun j : ℕ => c j * e j) =o[atTop] fun n : ℕ => (n : ℝ) ^ k := by
      refine IsBigO.trans_isLittleO ?_ he_o
      refine IsBigO.of_bound 1 (Eventually.of_forall fun j => ?_)
      rw [norm_mul, one_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (hc0 j)]; exact hc1 j
    have h2 := h1.sum_range (fun j => by positivity) (by
      refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) - 1) (fun n => ?_)
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]; push_cast
        have : (1 : ℝ) ≤ (n : ℝ) ^ k ∨ n = 0 := by
          rcases Nat.eq_zero_or_pos n with h | h
          · exact Or.inr h
          · exact Or.inl (one_le_pow₀ (by exact_mod_cast h))
        rcases this with h | h
        · linarith
        · subst h; simp)
    refine h2.trans_isBigO (bigO_sum_le k _ (fun n => sum_nonneg fun _ _ => by positivity) ?_)
    intro n
    calc ∑ j ∈ range n, (j : ℝ) ^ k ≤ ∑ j ∈ range n, (n : ℝ) ^ k :=
          sum_le_sum fun j hj => pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (mem_range.1 hj).le) k
      _ = (n : ℝ) ^ (k + 1) := by rw [sum_const, card_range, nsmul_eq_mul, ← hnk]; ring
  -- piece 2
  have hD : ∀ n : ℕ, ∑ j ∈ range n, (d (j + 1) - d j) * (j : ℝ) ^ k =
      d n * (n : ℝ) ^ k - ∑ j ∈ range n, d (j + 1) * (((j : ℝ) + 1) ^ k - (j : ℝ) ^ k) := by
    intro n
    induction n with
    | zero => simp [hd, hCdef]
    | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; push_cast; ring
  have P2 : (fun n : ℕ => ∑ j ∈ range n, (d (j + 1) - d j) * (j : ℝ) ^ k) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (k + 1) := by
    simp_rw [hD]
    refine IsLittleO.sub ?_ ?_
    · have := hd_o.mul_isBigO (isBigO_refl (fun n : ℕ => (n : ℝ) ^ k) atTop)
      refine this.congr_right (fun n => by ring)
    · have hd1 : (fun j : ℕ => d (j + 1)) =o[atTop] fun j : ℕ => ((j : ℝ) + 1) := by
        have := hd_o.comp_tendsto (tendsto_add_atTop_nat 1)
        refine this.congr_right (fun j => by simp [Function.comp])
      have h1 := hd1.mul_isBigO (isBigO_refl (fun j : ℕ => ((j : ℝ) + 1) ^ k - (j : ℝ) ^ k) atTop)
      have h2 := h1.sum_range (fun j => mul_nonneg (by positivity) (by linarith [hpow_ge j])) (by
        refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_)
          tendsto_natCast_atTop_atTop
        calc (n : ℝ) = ∑ j ∈ range n, (1 : ℝ) := by simp
          _ ≤ _ := sum_le_sum fun j _ => by
              nlinarith [hpow_ge j, (by positivity : (0 : ℝ) ≤ j)])
      refine h2.trans_isBigO (bigO_sum_le k _
        (fun n => sum_nonneg fun j _ => mul_nonneg (by positivity) (by linarith [hpow_ge j])) ?_)
      intro n
      calc ∑ j ∈ range n, ((j : ℝ) + 1) * (((j : ℝ) + 1) ^ k - (j : ℝ) ^ k)
          ≤ ∑ j ∈ range n, (n : ℝ) * (((j : ℝ) + 1) ^ k - (j : ℝ) ^ k) :=
            sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
              (by have := mem_range.1 hj; exact_mod_cast this) (by linarith [hpow_ge j])
        _ = (n : ℝ) ^ (k + 1) := by rw [← mul_sum, htel, ← hnk]; ring
  -- piece 3
  have P3 : (fun n : ℕ => ∑ j ∈ range n, (j : ℝ) ^ k - (n : ℝ) ^ (k + 1) / (k + 1)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (k + 1) := by
    have h1 : (fun n : ℕ => (n : ℝ) ^ k) =o[atTop] fun n : ℕ => (n : ℝ) ^ (k + 1) :=
      (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (Nat.lt_succ_self k)).comp_tendsto
        tendsto_natCast_atTop_atTop
    refine IsBigO.trans_isLittleO ?_ h1
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
    exact hP n
  -- assemble
  have hc : ∀ j, c j = q + (d (j + 1) - d j) := by
    intro j
    simp only [hd, hCdef, sum_range_succ]
    push_cast; ring
  have key : ∀ n : ℕ, ∑ j ∈ range n, c j * f j - q * r / (k + 1) * (n : ℝ) ^ (k + 1) =
      ∑ j ∈ range n, c j * e j + r * ∑ j ∈ range n, (d (j + 1) - d j) * (j : ℝ) ^ k +
        r * q * (∑ j ∈ range n, (j : ℝ) ^ k - (n : ℝ) ^ (k + 1) / (k + 1)) := by
    intro n
    have h1 : ∑ j ∈ range n, c j * f j =
        ∑ j ∈ range n, c j * e j + r * ∑ j ∈ range n, c j * (j : ℝ) ^ k := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [he]; ring
    have h2 : ∑ j ∈ range n, c j * (j : ℝ) ^ k =
        q * ∑ j ∈ range n, (j : ℝ) ^ k + ∑ j ∈ range n, (d (j + 1) - d j) * (j : ℝ) ^ k := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [hc j]; ring
    rw [h1, h2]
    ring
  simp_rw [key]
  exact (P1.add (P2.const_mul_left r)).add (P3.const_mul_left (r * q))

end Cesaro

lemma ind_cast (w : ℕ → Letter) (a : Letter) (j : ℕ) (x : ℕ) :
    ((if w j = a then x else 0 : ℕ) : ℝ) = (if w j = a then (1 : ℝ) else 0) * (x : ℝ) := by
  split_ifs <;> simp

lemma cnt_tendsto (w : ℕ → Letter) (p : Letter → ℝ) (hw : Freq w p) (a : Letter) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, (if w j = a then (1 : ℝ) else 0)) / (n : ℝ) ^ 1)
      atTop (𝓝 (p a)) := by
  refine (hw a).congr (fun n => ?_)
  rw [letterFreq, pow_one, Finset.card_filter]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => if w j = a then 1 else 0) n]
  push_cast
  rfl

lemma pow_sum_one (n : ℕ) :
    |∑ j ∈ Finset.range n, (j : ℝ) ^ 1 - (n : ℝ) ^ (1 + 1) / ((1 : ℕ) + 1)| ≤ (n : ℝ) ^ 1 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) ^ 1 * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h2 : ∑ j ∈ Finset.range n, (j : ℝ) ^ 1 = n * (n - 1) / 2 := by
    rw [← h n, ← Finset.sum_mul]; ring
  rw [h2, abs_le]
  have : (0 : ℝ) ≤ n := by positivity
  push_cast
  constructor <;> nlinarith

lemma pow_sum_two (n : ℕ) :
    |∑ j ∈ Finset.range n, (j : ℝ) ^ 2 - (n : ℝ) ^ (2 + 1) / ((2 : ℕ) + 1)| ≤ (n : ℝ) ^ 2 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * 6 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h2 : ∑ j ∈ Finset.range n, (j : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
    rw [← h n, ← Finset.sum_mul]; ring
  rw [h2, abs_le]
  have : (0 : ℝ) ≤ n := by positivity
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n ≤ n ^ 2 := by nlinarith
    exact_mod_cast this
  push_cast
  constructor <;> nlinarith

/-- Clause 3a: weighted Cesaro lemma applied twice to the nested sums s1, s2, s3. -/
theorem clause_count_limit (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern)
    (hw : Freq w p) :
    Tendsto (fun n => (overlapCount w F n : ℝ) / (n:ℝ)^3) atTop
        (𝓝 ((∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6)) := by
  have hone : ∀ t : Pattern, Tendsto (fun n : ℕ => (s3 w t n : ℝ) / (n : ℝ) ^ 3) atTop
      (𝓝 (p (t 0) * p (t 1) * p (t 2) / 6)) := by
    intro t
    have hi0 : ∀ (a : Letter) (j : ℕ), (0 : ℝ) ≤ if w j = a then 1 else 0 := fun a j => by
      split_ifs <;> norm_num
    have hi1 : ∀ (a : Letter) (j : ℕ), (if w j = a then (1 : ℝ) else 0) ≤ 1 := fun a j => by
      split_ifs <;> norm_num
    have e1 : ∀ n, (s1 w t n : ℝ) =
        ∑ j ∈ Finset.range n, (if w j = t 0 then (1 : ℝ) else 0) := fun n => by
      simp only [s1]; push_cast; rfl
    have h1 : Tendsto (fun n : ℕ => (s1 w t n : ℝ) / (n : ℝ) ^ 1) atTop (𝓝 (p (t 0))) := by
      simp_rw [e1]; exact cnt_tendsto w p hw (t 0)
    have h2 := weighted 1 le_rfl _ (hi0 (t 1)) (hi1 (t 1)) _ _ (cnt_tendsto w p hw (t 1))
      (fun n => (s1 w t n : ℝ)) h1 pow_sum_one
    have e2 : ∀ n, (s2 w t n : ℝ) = ∑ j ∈ Finset.range n,
        (if w j = t 1 then (1 : ℝ) else 0) * (s1 w t j : ℝ) := fun n => by
      simp only [s2]; push_cast
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have h2' : Tendsto (fun n : ℕ => (s2 w t n : ℝ) / (n : ℝ) ^ 2) atTop
        (𝓝 (p (t 1) * p (t 0) / ((1 : ℕ) + 1))) := by
      simp_rw [e2]; exact h2
    have h3 := weighted 2 (by norm_num) _ (hi0 (t 2)) (hi1 (t 2)) _ _ (cnt_tendsto w p hw (t 2))
      (fun n => (s2 w t n : ℝ)) h2' pow_sum_two
    have e3 : ∀ n, (s3 w t n : ℝ) = ∑ j ∈ Finset.range n,
        (if w j = t 2 then (1 : ℝ) else 0) * (s2 w t j : ℝ) := fun n => by
      simp only [s3]; push_cast
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    simp_rw [e3]
    convert h3 using 2
    push_cast
    ring
  have hsum := tendsto_finsetSum F (fun t _ => hone t)
  have e : ∀ n, (overlapCount w F n : ℝ) / (n : ℝ) ^ 3 =
      ∑ t ∈ F, (s3 w t n : ℝ) / (n : ℝ) ^ 3 := by
    intro n
    rw [overlapCount, ← Finset.sum_div]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [scan_eq]
  simp_rw [e]
  convert hsum using 2
  rw [Finset.sum_div]

lemma p_nonneg (w : ℕ → Letter) (p : Letter → ℝ) (hw : Freq w p) (a : Letter) : 0 ≤ p a :=
  ge_of_tendsto' (hw a) (fun n => by unfold letterFreq; positivity)

lemma mult_pos (t : Pattern) (j : Fin 3) : 1 ≤ S_mo_87386.multiplicity t (t j) := by
  unfold S_mo_87386.multiplicity
  exact Finset.card_pos.2 ⟨j, by simp⟩

lemma x_le (F : Finset Pattern) (p : Letter → ℝ) (x : Pattern → ℝ) (hx : feasible F p x)
    (t : Pattern) (ht : t ∈ F) : x t ≤ p (t 0) := by
  have h := hx.2 (t 0)
  have hle : (S_mo_87386.multiplicity t (t 0) : ℝ) * x t ≤
      ∑ s ∈ F, (S_mo_87386.multiplicity s (t 0) : ℝ) * x s :=
    Finset.single_le_sum (f := fun s => (S_mo_87386.multiplicity s (t 0) : ℝ) * x s)
      (fun s hs => mul_nonneg (Nat.cast_nonneg _) (hx.1 s hs)) ht
  have h1 : (1 : ℝ) ≤ S_mo_87386.multiplicity t (t 0) := by exact_mod_cast mult_pos t 0
  nlinarith [hx.1 t ht]

/-- The LP has an optimum (compactness of the feasible set restricted to `F`). -/
lemma lp_exists (F : Finset Pattern) (p : Letter → ℝ) (hp : ∀ a, 0 ≤ p a) :
    ∃ x, feasible F p x ∧ ∀ y, feasible F p y → ∑ t ∈ F, y t ≤ ∑ t ∈ F, x t := by
  classical
  let K : Set (Pattern → ℝ) := ((⋂ t ∈ F, {x | 0 ≤ x t}) ∩
    ⋂ a, {x | ∑ t ∈ F, (S_mo_87386.multiplicity t a : ℝ) * x t ≤ p a}) ∩
    ⋂ (t : Pattern) (_ : t ∉ F), {x | x t = 0}
  have memK : ∀ x, x ∈ K ↔ feasible F p x ∧ ∀ t, t ∉ F → x t = 0 := by
    intro x
    simp only [K, feasible, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hclosed : IsClosed K := by
    refine (IsClosed.inter (isClosed_biInter fun t _ => isClosed_le continuous_const
      (continuous_apply t)) (isClosed_iInter fun a => isClosed_le
        (continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_apply t))
        continuous_const)).inter (isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply t) continuous_const)
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : Pattern → ℝ)) (r := ∑ a, p a)).subset ?_
    intro x hx
    rw [memK] at hx
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => hp a)]
    intro t
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ F
    · rw [abs_of_nonneg (hx.1.1 t ht)]
      exact (x_le F p x hx.1 t ht).trans
        (Finset.single_le_sum (f := p) (fun a _ => hp a) (Finset.mem_univ _))
    · rw [hx.2 t ht, abs_zero]
      exact Finset.sum_nonneg fun a _ => hp a
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have h0 : (0 : Pattern → ℝ) ∈ K := by
    rw [memK]
    refine ⟨⟨fun t _ => le_rfl, fun a => ?_⟩, fun t _ => rfl⟩
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hp a
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn ⟨0, h0⟩
    (continuous_finsetSum F fun t _ => continuous_apply t).continuousOn
  rw [memK] at hxK
  refine ⟨x, hxK.1, fun y hy => ?_⟩
  let y' : Pattern → ℝ := fun t => if t ∈ F then y t else 0
  have hy' : y' ∈ K := by
    rw [memK]
    refine ⟨⟨fun t ht => by simp only [y', if_pos ht]; exact hy.1 t ht, fun a => ?_⟩,
      fun t ht => by simp only [y', if_neg ht]⟩
    have : ∑ t ∈ F, (S_mo_87386.multiplicity t a : ℝ) * y' t =
        ∑ t ∈ F, (S_mo_87386.multiplicity t a : ℝ) * y t :=
      Finset.sum_congr rfl fun t ht => by simp only [y', if_pos ht]
    rw [this]; exact hy.2 a
  have := hmax hy'
  simp only [Set.mem_ofPred_eq] at this
  have e : ∑ t ∈ F, y' t = ∑ t ∈ F, y t := Finset.sum_congr rfl fun t ht => by
    simp only [y', if_pos ht]
  rw [← e]; exact this

/-- Clamping: a point feasible for slightly larger capacities is close to the optimum. -/
lemma clamp (F : Finset Pattern) (p : Letter → ℝ) (R : ℝ)
    (hR : ∀ y, feasible F p y → ∑ t ∈ F, y t ≤ R) (hp : ∀ a, 0 ≤ p a)
    (x : Pattern → ℝ) (hx0 : ∀ t ∈ F, 0 ≤ x t) (q : Letter → ℝ)
    (hxq : ∀ a, ∑ t ∈ F, (S_mo_87386.multiplicity t a : ℝ) * x t ≤ q a)
    (δ : ℝ) (hδ : 0 < δ) (hq : ∀ a, q a ≤ p a + δ) :
    ∑ t ∈ F, x t ≤ R + F.card * δ := by
  classical
  let y : Pattern → ℝ := fun t => max 0 (x t - δ)
  have hy : feasible F p y := by
    refine ⟨fun t _ => le_max_left _ _, fun a => ?_⟩
    by_cases h : ∃ t ∈ F, 1 ≤ S_mo_87386.multiplicity t a ∧ δ ≤ x t
    · obtain ⟨t0, ht0, hm, hxd⟩ := h
      have hyt0 : y t0 = x t0 - δ := max_eq_right (by linarith)
      have hle : ∀ t ∈ F.erase t0, (S_mo_87386.multiplicity t a : ℝ) * y t ≤
          (S_mo_87386.multiplicity t a : ℝ) * x t := fun t ht =>
        mul_le_mul_of_nonneg_left (max_le (hx0 t (Finset.mem_of_mem_erase ht)) (by linarith))
          (Nat.cast_nonneg _)
      rw [← Finset.add_sum_erase F _ ht0]
      have e := Finset.add_sum_erase F (fun t => (S_mo_87386.multiplicity t a : ℝ) * x t) ht0
      have hs := Finset.sum_le_sum hle
      have hm' : (1 : ℝ) ≤ S_mo_87386.multiplicity t0 a := by exact_mod_cast hm
      rw [hyt0]
      nlinarith [hxq a, hq a, mul_le_mul_of_nonneg_right hm' hδ.le]
    · simp only [not_exists, not_and, not_le] at h
      rw [Finset.sum_eq_zero]
      · exact hp a
      intro t ht
      by_cases hm : 1 ≤ S_mo_87386.multiplicity t a
      · have : y t = 0 := max_eq_left (by linarith [h t ht hm])
        rw [this, mul_zero]
      · have : S_mo_87386.multiplicity t a = 0 := by omega
        rw [this, Nat.cast_zero, zero_mul]
  have h1 := hR y hy
  have h2 : ∑ t ∈ F, x t ≤ ∑ t ∈ F, (y t + δ) := Finset.sum_le_sum fun t _ => by
    have := le_max_right 0 (x t - δ); simp only [y]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  linarith

lemma pack_count {n : ℕ} (w : Fin n → Letter) (F : Finset Pattern) (T : Finset (Triple n))
    (hT : T ⊆ occurs w F) (hd : positionDisjoint T) (a : Letter) :
    ∑ t ∈ F, S_mo_87386.multiplicity t a * (T.filter fun v => w ∘ v = t).card ≤
      (Finset.univ.filter fun i : Fin n => w i = a).card := by
  classical
  have hmaps : ∀ v ∈ T, w ∘ v ∈ F := fun v hv => by
    have := hT hv; simp only [occurs, Finset.mem_filter] at this; exact this.2.2
  have hmono : ∀ v ∈ T, StrictMono v := fun v hv => by
    have := hT hv; simp only [occurs, Finset.mem_filter] at this; exact this.2.1
  have e1 : ∑ t ∈ F, S_mo_87386.multiplicity t a * (T.filter fun v => w ∘ v = t).card =
      ∑ v ∈ T, S_mo_87386.multiplicity (w ∘ v) a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => w ∘ v) (fun v hv => hmaps v hv)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have e2 : ∑ v ∈ T, S_mo_87386.multiplicity (w ∘ v) a =
      ((T ×ˢ (Finset.univ : Finset (Fin 3))).filter fun x => w (x.1 x.2) = a).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [S_mo_87386.multiplicity, Finset.card_filter, Function.comp]
  rw [e1, e2]
  apply Finset.card_le_card_of_injOn (fun x => x.1 x.2)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx.2⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
    by_cases hvu : x.1 = y.1
    · have : x.2 = y.2 := by
        apply (hmono x.1 hx.1.1).injective
        simp only at hxy
        rw [hxy, hvu]
      exact Prod.ext hvu this
    · exact absurd hxy (hd x.1 hx.1.1 y.1 hy.1.1 hvu x.2 y.2)

lemma pack_upper (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (R : ℝ)
    (hR : ∀ y, feasible F p y → ∑ t ∈ F, y t ≤ R) (hp : ∀ a, 0 ≤ p a) (n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ : 0 < δ) (hq : ∀ a, letterFreq w n a ≤ p a + δ) :
    (packing (wordPrefix w n) F : ℝ) / n ≤ R + F.card * δ := by
  classical
  have hne : (((occurs (wordPrefix w n) F).powerset.filter positionDisjoint)).Nonempty :=
    ⟨∅, by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset _, fun v hv => absurd hv (Finset.notMem_empty v)⟩⟩
  obtain ⟨T, hT, hTeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have hpk : packing (wordPrefix w n) F = T.card := by
    rw [packing, ← hTeq]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Pattern → ℝ := fun t => ((T.filter fun v => wordPrefix w n ∘ v = t).card : ℝ) / n
  have hmaps : ∀ v ∈ T, wordPrefix w n ∘ v ∈ F := fun v hv => by
    have := hT.1 hv; simp only [occurs, Finset.mem_filter] at this; exact this.2.2
  have hsum : ∑ t ∈ F, x t = (T.card : ℝ) / n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v => wordPrefix w n ∘ v)
      (fun v hv => hmaps v hv), ← Finset.sum_div]
    push_cast
    rfl
  rw [hpk, ← hsum]
  refine clamp F p R hR hp x (fun t _ => by positivity) (letterFreq w n) (fun a => ?_) δ hδ hq
  have hc := pack_count (wordPrefix w n) F T hT.1 hT.2 a
  have hc' : (∑ t ∈ F, (S_mo_87386.multiplicity t a : ℝ) *
      ((T.filter fun v => wordPrefix w n ∘ v = t).card : ℝ)) ≤
      ((Finset.univ.filter fun i : Fin n => wordPrefix w n i = a).card : ℝ) := by
    exact_mod_cast hc
  rw [letterFreq]
  simp only [x, mul_div_assoc', ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hc' hnpos.le

lemma packing_ge {n : ℕ} (w : Fin n → Letter) (F : Finset Pattern) {ι : Type} [Fintype ι]
    (V : ι → Triple n) (hocc : ∀ i, StrictMono (V i) ∧ w ∘ V i ∈ F)
    (hdisj : ∀ i i', i ≠ i' → ∀ j j', V i j ≠ V i' j') : Fintype.card ι ≤ packing w F := by
  classical
  have hinj : Function.Injective V := by
    intro i i' h
    by_contra hne
    exact hdisj i i' hne 0 0 (by rw [h])
  have hT : (Finset.univ.image V) ∈ (occurs w F).powerset.filter positionDisjoint := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun v hv => ?_, fun v hv u hu hvu => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      simp only [occurs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hocc i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hu
      exact hdisj i i' (fun h => hvu (by rw [h]))
  have := Finset.le_sup (f := Finset.card) hT
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at this
  rw [packing]
  exact this

/-- Block construction at a fixed length: blocks [c L, (c+1) L), c < K; for each b < K - 2 and
t in F take m t triples of type t, letter t j from block b + j. -/
lemma block_pack {n : ℕ} (w : Fin n → Letter) (F : Finset Pattern) (K L : ℕ) (m : Pattern → ℕ)
    (hsup : ∀ c < K, ∀ a, ∑ t ∈ F, S_mo_87386.multiplicity t a * m t ≤
      (Finset.univ.filter fun i : Fin n => c * L ≤ i.val ∧ i.val < (c + 1) * L ∧ w i = a).card) :
    (K - 2) * ∑ t ∈ F, m t ≤ packing w F := by
  classical
  set M := F.sup m with hM
  have hmM : ∀ t ∈ F, m t ≤ M := fun t ht => Finset.le_sup (f := m) ht
  let D : ℕ → Letter → Finset (ℕ × Pattern × Fin 3 × ℕ) := fun c a =>
    ((Finset.range (K - 2)) ×ˢ F ×ˢ (Finset.univ : Finset (Fin 3)) ×ˢ Finset.range M).filter
      fun d => d.1 + d.2.2.1.val = c ∧ d.2.1 d.2.2.1 = a ∧ d.2.2.2 < m d.2.1
  let P : ℕ → Letter → Finset (Fin n) := fun c a =>
    Finset.univ.filter fun i : Fin n => c * L ≤ i.val ∧ i.val < (c + 1) * L ∧ w i = a
  let E : Letter → Finset (Pattern × Fin 3 × ℕ) := fun a =>
    (F ×ˢ (Finset.univ : Finset (Fin 3)) ×ˢ Finset.range M).filter
      fun e => e.1 e.2.1 = a ∧ e.2.2 < m e.1
  have hE : ∀ a, (E a).card = ∑ t ∈ F, S_mo_87386.multiplicity t a * m t := by
    intro a
    simp only [E, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h1 : ∀ j : Fin 3, ∑ r ∈ Finset.range M, (if t j = a ∧ r < m t then 1 else 0) =
        (if t j = a then 1 else 0) * m t := by
      intro j
      by_cases hj : t j = a
      · simp only [hj, true_and, if_true, one_mul]
        rw [← Finset.card_filter]
        have : (Finset.range M).filter (fun r => r < m t) = Finset.range (m t) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]
          have := hmM t ht; omega
        rw [this, Finset.card_range]
      · simp [hj]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, S_mo_87386.multiplicity,
      Finset.card_filter]
  have hDE : ∀ c a, (D c a).card ≤ (E a).card := by
    intro c a
    apply Finset.card_le_card_of_injOn (fun d => d.2)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
      simp only [Finset.mem_product] at hd ⊢
      exact ⟨⟨hd.1.2.1, hd.1.2.2.1, hd.1.2.2.2⟩, hd.2.2⟩
    · intro d hd d' hd' h
      rw [Finset.mem_coe, Finset.mem_filter] at hd hd'
      have e1 : d.1 = d'.1 := by
        have := hd.2.1; have := hd'.2.1
        have h' : d.2 = d'.2 := h
        have hj : (d.2.2.1 : ℕ) = d'.2.2.1 := congrArg (fun e => (e.2.1 : ℕ)) h'
        omega
      exact Prod.ext e1 h
  have hDP : ∀ c a, (D c a).card ≤ (P c a).card := by
    intro c a
    by_cases hc : c < K
    · exact (hDE c a).trans ((hE a).le.trans (hsup c hc a))
    · have : D c a = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro d hd h
        simp only [Finset.mem_product, Finset.mem_range] at hd
        have := d.2.2.1.isLt
        omega
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
  have hemb : ∀ c a, Nonempty ({d // d ∈ D c a} ↪ {i // i ∈ P c a}) := fun c a =>
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_coe]; exact hDP c a)
  let φ : ∀ c a, {d // d ∈ D c a} ↪ {i // i ∈ P c a} := fun c a => Classical.choice (hemb c a)
  have hblock : ∀ c c' x : ℕ, c * L ≤ x → x < (c + 1) * L → c' * L ≤ x → x < (c' + 1) * L →
      c = c' := by
    intro c c' x h1 h2 h3 h4
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_right L (show c + 1 ≤ c' by omega); omega
    · have := Nat.mul_le_mul_right L (show c' + 1 ≤ c by omega); omega
  have hφinj : ∀ c a c' a' (d : {d // d ∈ D c a}) (d' : {d // d ∈ D c' a'}),
      ((φ c a d : Fin n)) = (φ c' a' d' : Fin n) → (d : ℕ × Pattern × Fin 3 × ℕ) = d' := by
    intro c a c' a' d d' h
    have m1 := (φ c a d).2
    have m2 := (φ c' a' d').2
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
    have hc : c = c' := hblock c c' _ m1.1 m1.2.1 (h ▸ m2.1) (h ▸ m2.2.1)
    have ha : a = a' := by rw [← m1.2.2, ← m2.2.2, h]
    subst hc ha
    have := (φ c a).injective (Subtype.ext h)
    rw [this]
  let I : Finset (ℕ × Pattern × ℕ) :=
    ((Finset.range (K - 2)) ×ˢ F ×ˢ Finset.range M).filter fun i => i.2.2 < m i.2.1
  have hmemD : ∀ i ∈ I, ∀ j : Fin 3, (i.1, i.2.1, j, i.2.2) ∈ D (i.1 + j.val) (i.2.1 j) := by
    intro i hi j
    simp only [I, Finset.mem_filter, Finset.mem_product] at hi
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨⟨hi.1.1, hi.1.2.1, hi.1.2.2⟩, hi.2⟩
  let V : {i // i ∈ I} → Triple n := fun i j =>
    (φ (i.1.1 + j.val) (i.1.2.1 j) ⟨(i.1.1, i.1.2.1, j, i.1.2.2), hmemD i.1 i.2 j⟩ : Fin n)
  have hVP : ∀ i j, (i.1.1 + j.val) * L ≤ (V i j).val ∧ (V i j).val < (i.1.1 + j.val + 1) * L ∧
      w (V i j) = i.1.2.1 j := by
    intro i j
    have := (φ (i.1.1 + j.val) (i.1.2.1 j) ⟨(i.1.1, i.1.2.1, j, i.1.2.2), hmemD i.1 i.2 j⟩).2
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hVeq : ∀ i i' j j', V i j = V i' j' → i = i' ∧ j = j' := by
    intro i i' j j' h
    have := hφinj _ _ _ _ _ _ h
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2, h3, h4⟩ := this
    exact ⟨Subtype.ext (Prod.ext h1 (Prod.ext h2 h4)), h3⟩
  have inner : ∑ t ∈ F, ∑ r ∈ Finset.range M, (if r < m t then 1 else 0) = ∑ t ∈ F, m t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.card_filter]
    have : (Finset.range M).filter (fun r => r < m t) = Finset.range (m t) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]
      have := hmM t ht; omega
    rw [this, Finset.card_range]
  have hcard : Fintype.card {i // i ∈ I} = (K - 2) * ∑ t ∈ F, m t := by
    rw [Fintype.card_coe]
    simp only [I, Finset.card_filter, Finset.sum_product]
    rw [Finset.sum_congr rfl (fun _ _ => inner), Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← hcard]
  refine packing_ge w F V (fun i => ⟨?_, ?_⟩) (fun i i' hne j j' h => hne (hVeq i i' j j' h).1)
  · rw [Fin.strictMono_iff_lt_succ]
    intro j
    have h1 := (hVP i j.castSucc).2.1
    have h2 := (hVP i j.succ).1
    simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
    show (V i j.castSucc).val < (V i j.succ).val
    have : (i.1.1 + j.val + 1) * L ≤ (i.1.1 + (j.val + 1)) * L := le_of_eq (by ring)
    omega
  · have : w ∘ V i = i.1.2.1 := funext fun j => (hVP i j).2.2
    rw [this]
    have := i.2
    simp only [I, Finset.mem_filter, Finset.mem_product] at this
    exact this.1.2.1

lemma equi_bound (w : ℕ → Letter) (a : Letter) (pa : ℝ)
    (hfa : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, (if w j = a then (1 : ℝ) else 0)) /
      (n : ℝ) ^ 1) atTop (𝓝 pa)) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
      |∑ j ∈ Finset.range m, (if w j = a then (1 : ℝ) else 0) - m * pa| ≤ η * m + B := by
  have hev := (Metric.tendsto_atTop.1 hfa) η hη
  obtain ⟨M0, hM0⟩ := hev
  refine ⟨(M0 + 1 : ℝ) * (1 + |pa|), by positivity, fun m => ?_⟩
  have hG0 : 0 ≤ ∑ j ∈ Finset.range m, (if w j = a then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hGm : ∑ j ∈ Finset.range m, (if w j = a then (1 : ℝ) else 0) ≤ m := by
    calc _ ≤ ∑ j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            split_ifs <;> norm_num
      _ = m := by simp
  by_cases hm : M0 ≤ m ∧ 1 ≤ m
  · have h := hM0 m hm.1
    rw [Real.dist_eq, pow_one] at h
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm.2
    have : |∑ j ∈ Finset.range m, (if w j = a then (1 : ℝ) else 0) - m * pa| =
        m * |(∑ j ∈ Finset.range m, (if w j = a then (1 : ℝ) else 0)) / m - pa| := by
      rw [← abs_of_pos hmpos, ← abs_mul, abs_of_pos hmpos]
      congr 1
      field_simp
    rw [this]
    have h2 : (0 : ℝ) ≤ (M0 + 1 : ℝ) * (1 + |pa|) := by positivity
    nlinarith
  · have hmM : (m : ℝ) ≤ M0 + 1 := by
      rcases not_and_or.1 hm with h | h
      · have : m < M0 := by omega
        have : (m : ℝ) < M0 := by exact_mod_cast this
        linarith
      · have : m = 0 := by omega
        subst this; simp; positivity
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have e1 : |∑ j ∈ Finset.range m, (if w j = a then (1 : ℝ) else 0) - m * pa| ≤ m + m * |pa| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hG0, abs_mul, abs_of_nonneg hm0]
      linarith
    have e2 : (m : ℝ) + m * |pa| ≤ (M0 + 1) * (1 + |pa|) := by
      nlinarith [abs_nonneg pa]
    nlinarith [abs_nonneg pa]

lemma block_count (w : ℕ → Letter) (n c L : ℕ) (h : (c + 1) * L ≤ n) (a : Letter) :
    ∑ j ∈ Finset.range ((c + 1) * L), (if w j = a then (1 : ℝ) else 0) -
      ∑ j ∈ Finset.range (c * L), (if w j = a then (1 : ℝ) else 0) ≤
      ((Finset.univ.filter fun i : Fin n => c * L ≤ i.val ∧ i.val < (c + 1) * L ∧
        wordPrefix w n i = a).card : ℝ) := by
  classical
  have hle : c * L ≤ (c + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ c)
  rw [← Finset.sum_Ico_eq_sub _ hle, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : (Finset.Ico (c * L) ((c + 1) * L)).filter (fun j => w j = a) ⊆
      (Finset.univ.filter fun i : Fin n => c * L ≤ i.val ∧ i.val < (c + 1) * L ∧
        wordPrefix w n i = a).map Fin.valEmbedding := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨⟨j, by omega⟩, ⟨hj.1.1, hj.1.2, hj.2⟩, rfl⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_map] at this
  exact_mod_cast this

lemma arith_key (G1 G0 pa ε0 K c L B : ℝ) (hpa : 0 < pa) (hε : 0 < ε0) (hK : 0 < K)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hcK : c + 1 ≤ K)
    (ha1 : -(ε0 * pa / (4 * K) * ((c + 1) * L) + B) ≤ G1 - (c + 1) * L * pa)
    (ha2 : G0 - c * L * pa ≤ ε0 * pa / (4 * K) * (c * L) + B)
    (hBa : 4 * B ≤ ε0 * pa * L) : (1 - ε0) * L * pa ≤ G1 - G0 := by
  set η := ε0 * pa / (4 * K) with hη
  have h2K : 2 * K * η = ε0 * pa / 2 := by rw [hη]; field_simp; ring
  have hη0 : 0 ≤ η := by positivity
  have h1 : η * ((c + 1) * L) + η * (c * L) = (η * L) * (2 * c + 1) := by ring
  have h2 := mul_le_mul_of_nonneg_left (show 2 * c + 1 ≤ 2 * K by linarith) (mul_nonneg hη0 hL)
  have h3 : η * L * (2 * K) = ε0 * pa * L / 2 := by
    have : η * L * (2 * K) = (2 * K * η) * L := by ring
    rw [this, h2K]; ring
  linarith

/-- Lower half of clause 3b (block construction, `block_pack`, with `equi_bound`). -/
lemma pack_lower (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hw : Freq w p)
    (x : Pattern → ℝ) (hx : feasible F p x) (b : ℝ) (hb : b < ∑ t ∈ F, x t) :
    ∀ᶠ n in atTop, b < (packing (wordPrefix w n) F : ℝ) / n := by
  classical
  have hp := p_nonneg w p hw
  set R := ∑ t ∈ F, x t with hRdef
  by_cases hb0 : b < 0
  · exact Eventually.of_forall fun n => lt_of_lt_of_le hb0 (by positivity)
  rw [not_lt] at hb0
  have hR : 0 < R := by linarith
  set ρ := b / R with hρ
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hR]; exact hb
  have hρ0 : 0 ≤ ρ := div_nonneg hb0 hR.le
  set ε0 := (1 - ρ) / 4 with hε0
  have hε0p : 0 < ε0 := by rw [hε0]; linarith
  set θ := 1 - ε0 with hθ
  set K : ℕ := ⌈2 / ε0⌉₊ + 3 with hK
  have hK3 : 3 ≤ K := by omega
  have hKr : (2 : ℝ) / ε0 ≤ K := by
    have := Nat.le_ceil (2 / ε0)
    rw [hK]; push_cast; linarith
  have hKpos : (0 : ℝ) < K := by positivity
  have hK2 : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  -- the main margin
  have hmain : b + (R - b) / 2 ≤ ((K : ℝ) - 2) / K * θ * R := by
    have h1 : 1 - ε0 ≤ ((K : ℝ) - 2) / K := by
      rw [le_div_iff₀ hKpos]
      have : 2 ≤ ε0 * K := by rw [div_le_iff₀ hε0p] at hKr; linarith
      linarith
    have h2 : (1 - ε0) * (1 - ε0) ≤ ((K : ℝ) - 2) / K * θ :=
      mul_le_mul h1 (le_of_eq hθ.symm) (by linarith) (le_trans (by linarith) h1)
    have h3 : (1 + ρ) / 2 ≤ (1 - ε0) * (1 - ε0) := by rw [hε0]; nlinarith
    have h4 : b = ρ * R := by rw [hρ]; field_simp
    have := mul_le_mul_of_nonneg_right (h3.trans h2) hR.le
    linarith
  -- equidistribution constants
  have hBex : ∀ a, ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
      |∑ j ∈ Finset.range m, (if w j = a then (1 : ℝ) else 0) - m * p a| ≤
        (if 0 < p a then ε0 * p a / (4 * K) else 1) * m + B := by
    intro a
    refine equi_bound w a (p a) (cnt_tendsto w p hw a) _ ?_
    split_ifs with h
    · positivity
    · norm_num
  choose B hB0 hB using hBex
  set L0 : ℝ := ∑ a, (4 * B a / (ε0 * (if 0 < p a then p a else 1))) with hL0
  set C1 : ℝ := ((K : ℝ) - 2) * (θ * R + F.card) with hC1
  have hγ : 0 < (R - b) / 2 := by linarith
  obtain ⟨N1, hN1⟩ := exists_nat_gt (K * (L0 + 1) + C1 / ((R - b) / 2))
  filter_upwards [eventually_ge_atTop N1] with n hn
  have hnr : (N1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := n / K with hL
  have hnK : (n : ℝ) ≤ K * L + K := by
    have h1 := Nat.div_add_mod n K
    have h2 := Nat.mod_lt n (show K > 0 by omega)
    have : n ≤ K * L + K := by rw [hL]; omega
    exact_mod_cast this
  have hLlow : (n : ℝ) / K - 1 ≤ L := by
    rw [div_sub_one hKpos.ne', div_le_iff₀ hKpos]; linarith
  have hC1n : C1 / ((R - b) / 2) < n := by
    have : 0 ≤ (K : ℝ) * (L0 + 1) := by
      have : 0 ≤ L0 := Finset.sum_nonneg fun a _ => by
        have := hB0 a
        split_ifs with h
        · positivity
        · positivity
      positivity
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : 0 ≤ C1 / ((R - b) / 2) := by
      rw [hC1]
      have : (0 : ℝ) ≤ (K : ℝ) - 2 := by
        have : (3 : ℝ) ≤ K := by exact_mod_cast hK3
        linarith
      have : 0 ≤ θ := by rw [hθ, hε0]; linarith
      positivity
    linarith
  have hLL0 : L0 ≤ L := by
    have : (K : ℝ) * (L0 + 1) < n := by
      have : 0 ≤ C1 / ((R - b) / 2) := by
        rw [hC1]
        have : (0 : ℝ) ≤ (K : ℝ) - 2 := by
          have : (3 : ℝ) ≤ K := by exact_mod_cast hK3
          linarith
        have : 0 ≤ θ := by rw [hθ, hε0]; linarith
        positivity
      linarith
    have : L0 + 1 < (n : ℝ) / K := by rw [lt_div_iff₀ hKpos]; linarith
    linarith
  -- the block packing
  let m : Pattern → ℕ := fun t => ⌊θ * x t * L⌋₊
  have hθ0 : 0 ≤ θ := by rw [hθ, hε0]; linarith
  have hdem : ∀ a, (∑ t ∈ F, S_mo_87386.multiplicity t a * m t : ℝ) ≤ θ * L * p a := by
    intro a
    calc (∑ t ∈ F, S_mo_87386.multiplicity t a * m t : ℝ)
        ≤ ∑ t ∈ F, (S_mo_87386.multiplicity t a : ℝ) * (θ * x t * L) :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (Nat.floor_le (by have := hx.1 t ht; positivity)) (Nat.cast_nonneg _)
      _ = θ * L * ∑ t ∈ F, (S_mo_87386.multiplicity t a : ℝ) * x t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ θ * L * p a := mul_le_mul_of_nonneg_left (hx.2 a) (by positivity)
  have hsup : ∀ c < K, ∀ a, ∑ t ∈ F, S_mo_87386.multiplicity t a * m t ≤
      (Finset.univ.filter fun i : Fin n => c * L ≤ i.val ∧ i.val < (c + 1) * L ∧
        wordPrefix w n i = a).card := by
    intro c hc a
    have hcL : (c + 1) * L ≤ n := by
      calc (c + 1) * L ≤ K * L := Nat.mul_le_mul_right L hc
        _ ≤ n := by rw [hL]; exact Nat.mul_div_le n K
    have hbc := block_count w n c L hcL a
    by_cases hpa : 0 < p a
    · have e1 := hB a ((c + 1) * L)
      have e2 := hB a (c * L)
      rw [if_pos hpa] at e1 e2
      have ha1 := (abs_le.1 e1).1
      have ha2 := (abs_le.1 e2).2
      push_cast at ha1 ha2
      have hcK : (c : ℝ) + 1 ≤ K := by exact_mod_cast hc
      have hL0a : 4 * B a / (ε0 * p a) ≤ L := by
        refine le_trans ?_ hLL0
        rw [hL0]
        have := Finset.single_le_sum (f := fun a => 4 * B a / (ε0 * (if 0 < p a then p a else 1)))
          (fun a _ => by
            have := hB0 a
            split_ifs with h
            · positivity
            · positivity) (Finset.mem_univ a)
        simp only [if_pos hpa] at this
        exact this
      have hBa : 4 * B a ≤ ε0 * p a * L := by
        rw [div_le_iff₀ (by positivity)] at hL0a; linarith
      have hL0' : (0 : ℝ) ≤ L := by positivity
      have key : θ * L * p a ≤
          ∑ j ∈ Finset.range ((c + 1) * L), (if w j = a then (1 : ℝ) else 0) -
          ∑ j ∈ Finset.range (c * L), (if w j = a then (1 : ℝ) else 0) := by
        rw [hθ]
        exact arith_key _ _ (p a) ε0 K c L (B a) hpa hε0p hKpos (by positivity) hL0' hcK
          (by linarith) (by linarith) hBa
      have := (hdem a).trans (key.trans hbc)
      exact_mod_cast this
    · have hpa0 : p a = 0 := le_antisymm (not_lt.1 hpa) (hp a)
      have := hdem a
      rw [hpa0, mul_zero] at this
      have h0 : (∑ t ∈ F, S_mo_87386.multiplicity t a * m t : ℝ) = 0 :=
        le_antisymm this (by positivity)
      have h0' : ∑ t ∈ F, S_mo_87386.multiplicity t a * m t = 0 := by exact_mod_cast h0
      rw [h0']; exact Nat.zero_le _
  have hpk := block_pack (wordPrefix w n) F K L m hsup
  have hpk' : ((K : ℝ) - 2) * ∑ t ∈ F, (m t : ℝ) ≤ packing (wordPrefix w n) F := by
    rw [← hK2]; exact_mod_cast hpk
  have hmsum : θ * R * L - F.card ≤ ∑ t ∈ F, (m t : ℝ) := by
    have : ∀ t ∈ F, θ * x t * L - 1 ≤ (m t : ℝ) := fun t ht =>
      by have := Nat.lt_floor_add_one (θ * x t * L); simp only [m]; linarith
    have h := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have e : ∑ t ∈ F, θ * x t * L = θ * R * L := by
      rw [hRdef, Finset.mul_sum, Finset.sum_mul]
    linarith
  have hK20 : (0 : ℝ) ≤ (K : ℝ) - 2 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK3
    linarith
  rw [lt_div_iff₀ hnpos]
  have h1 : ((K : ℝ) - 2) * (θ * R * ((n : ℝ) / K - 1) - F.card) ≤
      packing (wordPrefix w n) F := by
    refine le_trans ?_ hpk'
    refine mul_le_mul_of_nonneg_left ?_ hK20
    refine le_trans ?_ hmsum
    have : θ * R * ((n : ℝ) / K - 1) ≤ θ * R * L :=
      mul_le_mul_of_nonneg_left hLlow (by positivity)
    linarith
  have h2 : ((K : ℝ) - 2) * (θ * R * ((n : ℝ) / K - 1) - F.card) =
      ((K : ℝ) - 2) / K * θ * R * n - C1 := by
    rw [hC1]; field_simp; ring
  have h3 : C1 < (R - b) / 2 * n := by
    rw [div_lt_iff₀ hγ] at hC1n; linarith
  have h4 := mul_le_mul_of_nonneg_right hmain hnpos.le
  linarith

/-- Clause 3b. -/
theorem clause_pack_limit (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern)
    (hw : Freq w p) :
    ∃ R, IsGreatest (objectives F p) R ∧
      Tendsto (fun n => (packing (wordPrefix w n) F : ℝ)/(n:ℝ)) atTop (𝓝 R) := by
  have hp := p_nonneg w p hw
  obtain ⟨x, hx, hmax⟩ := lp_exists F p hp
  refine ⟨∑ t ∈ F, x t, ⟨⟨x, hx, rfl⟩, fun r ⟨y, hy, hr⟩ => hr ▸ hmax y hy⟩, ?_⟩
  rw [tendsto_order]
  refine ⟨fun b hb => pack_lower w p F hw x hx b hb, fun b hb => ?_⟩
  set R := ∑ t ∈ F, x t
  set δ : ℝ := (b - R) / (2 * (F.card + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hev : ∀ᶠ n in atTop, ∀ a, letterFreq w n a < p a + δ :=
    Filter.eventually_all.2 fun a => (hw a).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have h := pack_upper w p F R hmax hp n hn1 δ hδ0 (fun a => (hn a).le)
  have : (F.card : ℝ) * δ < b - R := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ F.card := by positivity
    nlinarith [(by linarith : (0 : ℝ) < b - R)]
  linarith

theorem clause_limits (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hw : Freq w p) :
    Tendsto (fun n => (overlapCount w F n : ℝ) / (n:ℝ)^3) atTop
        (𝓝 ((∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6)) ∧
      ∃ R, IsGreatest (objectives F p) R ∧
        Tendsto (fun n => (packing (wordPrefix w n) F : ℝ)/(n:ℝ)) atTop (𝓝 R) :=
  ⟨clause_count_limit w p F hw, clause_pack_limit w p F hw⟩

end OMA.P_mo_87386

open OMA.P_mo_87386 in
theorem OMA.solution : type_of% @OMA.S_mo_87386.main :=
  ⟨clause_scan, clause_best, clause_limits, clause_increasing, clause_repeated⟩
