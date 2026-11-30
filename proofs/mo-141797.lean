import OMAStatements.S_mo_141797

/-!
Proof of the seven sparse weighted grid coverage claims by cell-disjoint rectangles:
optimality of tightened candidate layouts, exactness of two-rectangle slab sweeps,
existence of a guillotine cut for three disjoint rectangles, equivalence and soundness
of bisection-based guillotine checking, and completeness of three-rectangle search.
-/

noncomputable section

namespace OMA.P_mo_141797

open scoped NNReal
open OMA.S_mo_141797

/-! ### Part A: Basic `Rect`, `subbox`, `hullBox`, `tight`, and `candidates` helpers -/

private lemma mem_points_iff {r : Rect} {P : Finset Cell} {p : Cell} :
    p ∈ r.points P ↔ p ∈ P ∧ r.contains p := by
  simp [Rect.points, Rect.contains]

private lemma contains_of_subbox {s r : Rect} (h : s.subbox r) {p : Cell} (hp : s.contains p) :
    r.contains p := by
  unfold Rect.subbox Rect.contains at *
  omega

private lemma points_subset_of_subbox {s r : Rect} (h : s.subbox r) (P : Finset Cell) :
    s.points P ⊆ r.points P := by
  intro p hp
  rw [mem_points_iff] at hp ⊢
  exact ⟨hp.1, contains_of_subbox h hp.2⟩

private lemma perimeter_le_of_subbox {s r : Rect} (hs : s.proper) (h : s.subbox r) :
    s.perimeter ≤ r.perimeter := by
  unfold Rect.perimeter Rect.proper Rect.subbox at *
  omega

private lemma cost_le_of_subbox {s r : Rect} (hs : s.proper) (h : s.subbox r)
    (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) :
    s.cost P w a b ≤ r.cost P w a b := by
  unfold Rect.cost
  have hper : s.perimeter ≤ r.perimeter := perimeter_le_of_subbox hs h
  have hsum : ∑ p ∈ s.points P, w p ≤ ∑ p ∈ r.points P, w p :=
    Finset.sum_le_sum_of_subset (points_subset_of_subbox h P)
  have hper' : (s.perimeter : ℝ≥0) ≤ (r.perimeter : ℝ≥0) := Nat.cast_le.mpr hper
  have hsum' : ((∑ p ∈ s.points P, w p : ℕ) : ℝ≥0) ≤ ((∑ p ∈ r.points P, w p : ℕ) : ℝ≥0) :=
    Nat.cast_le.mpr hsum
  gcongr

private lemma inside_of_subbox {s r : Rect} {n m : ℕ} (hs : s.proper) (h : s.subbox r)
    (hr : r.inside n m) : s.inside n m := by
  unfold Rect.inside Rect.proper Rect.subbox at *
  omega

private lemma apart_of_subbox {s₁ s₂ r₁ r₂ : Rect} (h1 : s₁.subbox r₁) (h2 : s₂.subbox r₂)
    (ha : r₁.apart r₂) : s₁.apart s₂ := by
  unfold Rect.apart Rect.subbox at *
  omega

private lemma apart_symm {r₁ r₂ : Rect} (h : r₁.apart r₂) : r₂.apart r₁ := by
  unfold Rect.apart at *
  omega

private lemma not_contains_of_apart {r₁ r₂ : Rect} (h : r₁.apart r₂) {p : Cell}
    (h1 : r₁.contains p) : ¬ r₂.contains p := by
  unfold Rect.apart Rect.contains at *
  omega

private lemma hullBox_proper {S : Finset Cell} (h : S.Nonempty) :
    (Guillotine.hullBox S h).proper := by
  obtain ⟨p, hp⟩ := h
  unfold Guillotine.hullBox Rect.proper
  exact ⟨(Finset.inf'_le Prod.fst hp).trans (Finset.le_sup' Prod.fst hp),
    (Finset.inf'_le Prod.snd hp).trans (Finset.le_sup' Prod.snd hp)⟩

private lemma hullBox_contains {S : Finset Cell} (h : S.Nonempty) {p : Cell} (hp : p ∈ S) :
    (Guillotine.hullBox S h).contains p := by
  unfold Guillotine.hullBox Rect.contains
  exact ⟨Finset.inf'_le Prod.fst hp, Finset.le_sup' Prod.fst hp,
    Finset.inf'_le Prod.snd hp, Finset.le_sup' Prod.snd hp⟩

private lemma hullBox_subbox {S : Finset Cell} (h : S.Nonempty) {r : Rect}
    (hr : ∀ p ∈ S, r.contains p) : (Guillotine.hullBox S h).subbox r := by
  unfold Guillotine.hullBox Rect.subbox
  refine ⟨Finset.le_inf' h _ fun p hp => (hr p hp).1,
    Finset.sup'_le h _ fun p hp => (hr p hp).2.1,
    Finset.le_inf' h _ fun p hp => (hr p hp).2.2.1,
    Finset.sup'_le h _ fun p hp => (hr p hp).2.2.2⟩

private lemma tight_proper (P : Finset Cell) (r : Rect) : (tight P r).proper := by
  by_cases h : (r.points P).Nonempty
  · simp only [tight, h, ↓reduceDIte]
    exact hullBox_proper h
  · simp only [tight, h, ↓reduceDIte]
    exact ⟨le_rfl, le_rfl⟩

private lemma tight_subbox (P : Finset Cell) {r : Rect} (hr : r.proper) :
    (tight P r).subbox r := by
  by_cases h : (r.points P).Nonempty
  · simp only [tight, h, ↓reduceDIte]
    refine hullBox_subbox h fun p hp => ?_
    exact (mem_points_iff.mp hp).2
  · simp only [tight, h, ↓reduceDIte]
    exact ⟨le_rfl, hr.1, le_rfl, hr.2⟩

private lemma tight_inside (P : Finset Cell) {r : Rect} {n m : ℕ} (hr : r.inside n m) :
    (tight P r).inside n m :=
  inside_of_subbox (tight_proper P r) (tight_subbox P hr.1) hr

private lemma tight_contains_of_mem {P : Finset Cell} {r : Rect} {p : Cell}
    (hp : p ∈ P) (h : r.contains p) : (tight P r).contains p := by
  have hmem : p ∈ r.points P := mem_points_iff.mpr ⟨hp, h⟩
  have hne : (r.points P).Nonempty := ⟨p, hmem⟩
  unfold tight
  simp only [hne, ↓reduceDIte]
  exact hullBox_contains hne hmem

private lemma tight_mem_candidates {P : Finset Cell} {r : Rect} {n m : ℕ} (hr : r.inside n m) :
    tight P r ∈ candidates P n m := by
  unfold candidates
  by_cases h : (r.points P).Nonempty
  · simp only [tight, h, ↓reduceDIte]
    refine Finset.mem_union_left _ ?_
    obtain ⟨px0, hpx0, hx0⟩ := Finset.exists_mem_eq_inf' h Prod.fst
    obtain ⟨px1, hpx1, hx1⟩ := Finset.exists_mem_eq_sup' h Prod.fst
    obtain ⟨py0, hpy0, hy0⟩ := Finset.exists_mem_eq_inf' h Prod.snd
    obtain ⟨py1, hpy1, hy1⟩ := Finset.exists_mem_eq_sup' h Prod.snd
    have hx0' : px0.1 ∈ P.image Prod.fst := Finset.mem_image_of_mem _ (mem_points_iff.mp hpx0).1
    have hx1' : px1.1 ∈ P.image Prod.fst := Finset.mem_image_of_mem _ (mem_points_iff.mp hpx1).1
    have hy0' : py0.2 ∈ P.image Prod.snd := Finset.mem_image_of_mem _ (mem_points_iff.mp hpy0).1
    have hy1' : py1.2 ∈ P.image Prod.snd := Finset.mem_image_of_mem _ (mem_points_iff.mp hpy1).1
    unfold fromCoords
    rw [Finset.mem_image]
    refine ⟨((px0.1, px1.1), (py0.2, py1.2)), ?_, ?_⟩
    · simp [Finset.mem_product, hx0', hx1', hy0', hy1']
    · simp [hx0, hx1, hy0, hy1]
  · simp only [tight, h, ↓reduceDIte]
    refine Finset.mem_union_right _ ?_
    rw [Finset.mem_image]
    refine ⟨(r.x₀, r.y₀), ?_, rfl⟩
    have hx0n : r.x₀ < n := lt_of_le_of_lt hr.1.1 hr.2.1
    have hy0m : r.y₀ < m := lt_of_le_of_lt hr.1.2 hr.2.2
    simp [Finset.mem_product, Finset.mem_range, hx0n, hy0m]

private lemma mem_assignments_iff (C : Finset Rect) (J : ℕ) (f : Fin J → Rect) :
    f ∈ assignments C J ↔ ∀ i, f i ∈ C := by
  classical
  unfold assignments
  rw [Finset.mem_image]
  constructor
  · rintro ⟨g, _, rfl⟩ i
    exact (g i).2
  · intro hf
    exact ⟨fun i => ⟨f i, hf i⟩, Finset.mem_univ _, rfl⟩

private lemma tight_layout {n m J : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b : ℝ≥0}
    {g : Fin J → Rect} (hg : feasible n m P g) :
    (fun i => tight P (g i)) ∈ layouts P n m J ∧
      score P w a b (fun i => tight P (g i)) ≤ score P w a b g := by
  have hfeas : feasible n m P (fun i => tight P (g i)) := by
    refine ⟨fun i => tight_inside P (hg.1 i), fun i j hij => ?_, fun p hp => ?_⟩
    · exact apart_of_subbox (tight_subbox P (hg.1 i).1) (tight_subbox P (hg.1 j).1) (hg.2.1 i j hij)
    · obtain ⟨i, hi⟩ := hg.2.2 p hp
      exact ⟨i, tight_contains_of_mem hp hi⟩
  have hmem : (fun i => tight P (g i)) ∈ layouts P n m J := by
    classical
    unfold layouts
    rw [Finset.mem_filter, mem_assignments_iff]
    exact ⟨fun i => tight_mem_candidates (hg.1 i), hfeas⟩
  have hscore : score P w a b (fun i => tight P (g i)) ≤ score P w a b g := by
    unfold score
    refine Finset.sup_le fun i _ => ?_
    exact (cost_le_of_subbox (tight_proper P (g i)) (tight_subbox P (hg.1 i).1) P w a b).trans
      (Finset.le_sup (f := fun j => (g j).cost P w a b) (Finset.mem_univ i))
  exact ⟨hmem, hscore⟩

/-! ### Part B: Conjuncts (1) and (2) -/

private lemma answers_nonempty_iff {n m J : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b : ℝ≥0} :
    (answers P w a b n m J).Nonempty ↔ ∃ g : Fin J → Rect, feasible n m P g := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    unfold answers at hf
    rw [Finset.mem_filter] at hf
    unfold layouts at hf
    rw [Finset.mem_filter] at hf
    exact ⟨f, hf.1.2⟩
  · rintro ⟨g, hg⟩
    have htl := (tight_layout (w := w) (a := a) (b := b) hg).1
    have hne : (layouts P n m J).Nonempty := ⟨_, htl⟩
    obtain ⟨f, hfL, hfmin⟩ := Finset.exists_min_image (layouts P n m J) (score P w a b) hne
    refine ⟨f, ?_⟩
    unfold answers
    rw [Finset.mem_filter]
    exact ⟨hfL, fun g' hg' => hfmin g' hg'⟩

private lemma mem_answers_iff {n m J : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b : ℝ≥0}
    (f : Fin J → Rect) :
    f ∈ answers P w a b n m J ↔
      f ∈ layouts P n m J ∧ ∀ g : Fin J → Rect, feasible n m P g →
        score P w a b f ≤ score P w a b g := by
  classical
  unfold answers
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hfL, hfmin⟩
    refine ⟨hfL, fun g hg => ?_⟩
    have htl := tight_layout (w := w) (a := a) (b := b) hg
    exact (hfmin _ htl.1).trans htl.2
  · rintro ⟨hfL, hfopt⟩
    refine ⟨hfL, fun g hgL => ?_⟩
    unfold layouts at hgL
    rw [Finset.mem_filter] at hgL
    exact hfopt g hgL.2

/-! ### Part C: Conjunct (3) (Two-rectangle sweep) -/

private lemma tight_cost_le_of_points_eq {P : Finset Cell} {S r : Rect}
    (hr : r.proper) (hsub : r.subbox S)
    (hpts : ∀ p ∈ P, S.contains p → r.contains p)
    (w : Cell → ℕ) (a b : ℝ≥0) :
    (tight P S).cost P w a b ≤ r.cost P w a b := by
  have hpeq : S.points P = r.points P := by
    ext p
    rw [mem_points_iff, mem_points_iff]
    exact ⟨fun ⟨hp, hS⟩ => ⟨hp, hpts p hp hS⟩, fun ⟨hp, hr'⟩ => ⟨hp, contains_of_subbox hsub hr'⟩⟩
  by_cases hne : (S.points P).Nonempty
  · have hne' : (r.points P).Nonempty := hpeq ▸ hne
    have htight : tight P S = tight P r := by
      simp only [tight, hne', ↓reduceDIte, hpeq]
    rw [htight]
    exact cost_le_of_subbox (tight_proper P r) (tight_subbox P hr) P w a b
  · have hempty : S.points P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have htight : tight P S = ⟨S.x₀, S.x₀, S.y₀, S.y₀⟩ := by
      simp only [tight, hne, ↓reduceDIte]
    rw [htight]
    unfold Rect.cost
    have hper : (⟨S.x₀, S.x₀, S.y₀, S.y₀⟩ : Rect).perimeter ≤ r.perimeter := by
      unfold Rect.perimeter Rect.proper at *
      dsimp only
      omega
    have hpts_sub : (⟨S.x₀, S.x₀, S.y₀, S.y₀⟩ : Rect).points P ⊆ S.points P := by
      intro p hp
      rw [mem_points_iff] at hp ⊢
      have hS_proper : S.proper := by
        unfold Rect.proper Rect.subbox at *
        omega
      refine ⟨hp.1, ?_⟩
      unfold Rect.contains Rect.subbox Rect.proper at *
      dsimp only at hp
      omega
    rw [hempty, Finset.subset_empty] at hpts_sub
    rw [hpts_sub, Finset.sum_empty, Nat.cast_zero, mul_zero, add_zero]
    have hper' : ((⟨S.x₀, S.x₀, S.y₀, S.y₀⟩ : Rect).perimeter : ℝ≥0) ≤ (r.perimeter : ℝ≥0) :=
      Nat.cast_le.mpr hper
    exact le_trans (mul_le_mul_of_nonneg_left hper' zero_le) le_self_add

private lemma sweep_helper {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b : ℝ≥0}
    {S₁ S₂ rA rB : Rect}
    (hS1 : S₁.inside n m) (hS2 : S₂.inside n m) (hSap : S₁.apart S₂)
    (hrA : rA.proper) (hrB : rB.proper) (hsubA : rA.subbox S₁) (hsubB : rB.subbox S₂)
    (hcovS : ∀ p ∈ P, S₁.contains p ∨ S₂.contains p)
    (hcovR : ∀ p ∈ P, rA.contains p ∨ rB.contains p) :
    feasible n m P ![tight P S₁, tight P S₂] ∧
      score P w a b ![tight P S₁, tight P S₂] ≤ max (rA.cost P w a b) (rB.cost P w a b) := by
  have hfeas : feasible n m P ![tight P S₁, tight P S₂] := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact tight_inside P hS1
      · exact tight_inside P hS2
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact apart_of_subbox (tight_subbox P hS1.1) (tight_subbox P hS2.1) hSap
      · exact apart_symm (apart_of_subbox (tight_subbox P hS1.1) (tight_subbox P hS2.1) hSap)
      · exact absurd rfl hij
    · intro p hp
      rcases hcovS p hp with h1 | h2
      · exact ⟨0, tight_contains_of_mem hp h1⟩
      · exact ⟨1, tight_contains_of_mem hp h2⟩
  have hpts1 : ∀ p ∈ P, S₁.contains p → rA.contains p := by
    intro p hp h1
    rcases hcovR p hp with hA | hB
    · exact hA
    · exfalso
      exact not_contains_of_apart hSap h1 (contains_of_subbox hsubB hB)
  have hpts2 : ∀ p ∈ P, S₂.contains p → rB.contains p := by
    intro p hp h2
    rcases hcovR p hp with hA | hB
    · exfalso
      exact not_contains_of_apart (apart_symm hSap) h2 (contains_of_subbox hsubA hA)
    · exact hB
  have hc1 := tight_cost_le_of_points_eq hrA hsubA hpts1 w a b
  have hc2 := tight_cost_le_of_points_eq hrB hsubB hpts2 w a b
  have hscore : score P w a b ![tight P S₁, tight P S₂] ≤
      max (rA.cost P w a b) (rB.cost P w a b) := by
    unfold score
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact hc1.trans (le_max_left _ _)
    · exact hc2.trans (le_max_right _ _)
  exact ⟨hfeas, hscore⟩

private lemma two_sweep_exact {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b : ℝ≥0}
    (hP : ∀ p ∈ P, p.1 < n ∧ p.2 < m ∧ 0 < w p)
    {f : Fin 2 → Rect} (hf : feasible n m P f) :
    ∃ x t, cutAllowed n m x t ∧ feasible n m P (sweep P n m x t) ∧
      score P w a b (sweep P n m x t) ≤ score P w a b f := by
  have h0in := hf.1 0
  have h1in := hf.1 1
  have hmax : max ((f 0).cost P w a b) ((f 1).cost P w a b) ≤ score P w a b f := by
    refine max_le ?_ ?_
    · exact Finset.le_sup (f := fun i => (f i).cost P w a b) (Finset.mem_univ (0 : Fin 2))
    · exact Finset.le_sup (f := fun i => (f i).cost P w a b) (Finset.mem_univ (1 : Fin 2))
  have hmax_swap : max ((f 1).cost P w a b) ((f 0).cost P w a b) ≤ score P w a b f := by
    rw [max_comm]
    exact hmax
  have hcov_f01 : ∀ p ∈ P, (f 0).contains p ∨ (f 1).contains p := by
    intro p hp
    obtain ⟨i, hi⟩ := hf.2.2 p hp
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hcov_f10 : ∀ p ∈ P, (f 1).contains p ∨ (f 0).contains p := fun p hp =>
    (hcov_f01 p hp).symm
  rcases hf.2.1 0 1 (by decide) with h | h | h | h
  · refine ⟨true, (f 1).x₀, ?_, ?_⟩
    · unfold cutAllowed; unfold Rect.inside Rect.proper at h0in h1in; simp; omega
    · have hS1 : (slabs n m true (f 1).x₀).1.inside n m := by
        unfold slabs Rect.inside Rect.proper at *; simp at *; omega
      have hS2 : (slabs n m true (f 1).x₀).2.inside n m := by
        unfold slabs Rect.inside Rect.proper at *; simp at *; omega
      have hSap : (slabs n m true (f 1).x₀).1.apart (slabs n m true (f 1).x₀).2 := by
        unfold slabs Rect.apart; simp; unfold Rect.inside Rect.proper at *; omega
      have hsubA : (f 0).subbox (slabs n m true (f 1).x₀).1 := by
        unfold slabs Rect.subbox Rect.inside Rect.proper at *; simp at *; omega
      have hsubB : (f 1).subbox (slabs n m true (f 1).x₀).2 := by
        unfold slabs Rect.subbox Rect.inside Rect.proper at *; simp at *; omega
      have hcovS : ∀ p ∈ P, (slabs n m true (f 1).x₀).1.contains p ∨
          (slabs n m true (f 1).x₀).2.contains p := by
        intro p hp
        have hp' := hP p hp
        unfold slabs Rect.contains; simp; omega
      have hres := sweep_helper (w := w) (a := a) (b := b) hS1 hS2 hSap h0in.1 h1in.1 hsubA hsubB
        hcovS hcov_f01
      exact ⟨hres.1, hres.2.trans hmax⟩
  · refine ⟨true, (f 0).x₀, ?_, ?_⟩
    · unfold cutAllowed; unfold Rect.inside Rect.proper at h0in h1in; simp; omega
    · have hS1 : (slabs n m true (f 0).x₀).1.inside n m := by
        unfold slabs Rect.inside Rect.proper at *; simp at *; omega
      have hS2 : (slabs n m true (f 0).x₀).2.inside n m := by
        unfold slabs Rect.inside Rect.proper at *; simp at *; omega
      have hSap : (slabs n m true (f 0).x₀).1.apart (slabs n m true (f 0).x₀).2 := by
        unfold slabs Rect.apart; simp; unfold Rect.inside Rect.proper at *; omega
      have hsubA : (f 1).subbox (slabs n m true (f 0).x₀).1 := by
        unfold slabs Rect.subbox Rect.inside Rect.proper at *; simp at *; omega
      have hsubB : (f 0).subbox (slabs n m true (f 0).x₀).2 := by
        unfold slabs Rect.subbox Rect.inside Rect.proper at *; simp at *; omega
      have hcovS : ∀ p ∈ P, (slabs n m true (f 0).x₀).1.contains p ∨
          (slabs n m true (f 0).x₀).2.contains p := by
        intro p hp
        have hp' := hP p hp
        unfold slabs Rect.contains; simp; omega
      have hres := sweep_helper (w := w) (a := a) (b := b) hS1 hS2 hSap h1in.1 h0in.1 hsubA hsubB
        hcovS hcov_f10
      exact ⟨hres.1, hres.2.trans hmax_swap⟩
  · refine ⟨false, (f 1).y₀, ?_, ?_⟩
    · unfold cutAllowed; unfold Rect.inside Rect.proper at h0in h1in; simp; omega
    · have hS1 : (slabs n m false (f 1).y₀).1.inside n m := by
        unfold slabs Rect.inside Rect.proper at *; simp at *; omega
      have hS2 : (slabs n m false (f 1).y₀).2.inside n m := by
        unfold slabs Rect.inside Rect.proper at *; simp at *; omega
      have hSap : (slabs n m false (f 1).y₀).1.apart (slabs n m false (f 1).y₀).2 := by
        unfold slabs Rect.apart; simp; unfold Rect.inside Rect.proper at *; omega
      have hsubA : (f 0).subbox (slabs n m false (f 1).y₀).1 := by
        unfold slabs Rect.subbox Rect.inside Rect.proper at *; simp at *; omega
      have hsubB : (f 1).subbox (slabs n m false (f 1).y₀).2 := by
        unfold slabs Rect.subbox Rect.inside Rect.proper at *; simp at *; omega
      have hcovS : ∀ p ∈ P, (slabs n m false (f 1).y₀).1.contains p ∨
          (slabs n m false (f 1).y₀).2.contains p := by
        intro p hp
        have hp' := hP p hp
        unfold slabs Rect.contains; simp; omega
      have hres := sweep_helper (w := w) (a := a) (b := b) hS1 hS2 hSap h0in.1 h1in.1 hsubA hsubB
        hcovS hcov_f01
      exact ⟨hres.1, hres.2.trans hmax⟩
  · refine ⟨false, (f 0).y₀, ?_, ?_⟩
    · unfold cutAllowed; unfold Rect.inside Rect.proper at h0in h1in; simp; omega
    · have hS1 : (slabs n m false (f 0).y₀).1.inside n m := by
        unfold slabs Rect.inside Rect.proper at *; simp at *; omega
      have hS2 : (slabs n m false (f 0).y₀).2.inside n m := by
        unfold slabs Rect.inside Rect.proper at *; simp at *; omega
      have hSap : (slabs n m false (f 0).y₀).1.apart (slabs n m false (f 0).y₀).2 := by
        unfold slabs Rect.apart; simp; unfold Rect.inside Rect.proper at *; omega
      have hsubA : (f 1).subbox (slabs n m false (f 0).y₀).1 := by
        unfold slabs Rect.subbox Rect.inside Rect.proper at *; simp at *; omega
      have hsubB : (f 0).subbox (slabs n m false (f 0).y₀).2 := by
        unfold slabs Rect.subbox Rect.inside Rect.proper at *; simp at *; omega
      have hcovS : ∀ p ∈ P, (slabs n m false (f 0).y₀).1.contains p ∨
          (slabs n m false (f 0).y₀).2.contains p := by
        intro p hp
        have hp' := hP p hp
        unfold slabs Rect.contains; simp; omega
      have hres := sweep_helper (w := w) (a := a) (b := b) hS1 hS2 hSap h1in.1 h0in.1 hsubA hsubB
        hcovS hcov_f10
      exact ⟨hres.1, hres.2.trans hmax_swap⟩

/-! ### Part D: Conjunct (4) (Three rectangles admit a guillotine cut) -/

private lemma axisGap_of_two_disj (lo hi : Fin 3 → ℕ) (hproper : ∀ i, lo i ≤ hi i)
    (i j k : Fin 3) (hcover : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k)
    (hd1 : hi i < lo j ∨ hi j < lo i) (hd2 : hi i < lo k ∨ hi k < lo i) :
    AxisGap lo hi := by
  rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
  · refine ⟨hi i + 1, ⟨i, by omega⟩, ⟨j, by omega⟩, fun l => ?_⟩
    rcases hcover l with rfl | rfl | rfl <;> omega
  · refine ⟨lo i, ⟨k, by omega⟩, ⟨i, le_rfl⟩, fun l => ?_⟩
    rcases hcover l with rfl | rfl | rfl
    · exact Or.inr le_rfl
    · exact Or.inr (le_trans (hproper i) (le_of_lt h1))
    · exact Or.inl h2
  · refine ⟨lo i, ⟨j, by omega⟩, ⟨i, le_rfl⟩, fun l => ?_⟩
    rcases hcover l with rfl | rfl | rfl
    · exact Or.inr le_rfl
    · exact Or.inl h1
    · exact Or.inr (le_trans (hproper i) (le_of_lt h2))
  · refine ⟨lo i, ⟨j, by omega⟩, ⟨i, le_rfl⟩, fun l => ?_⟩
    rcases hcover l with rfl | rfl | rfl
    · exact Or.inr le_rfl
    · exact Or.inl h1
    · exact Or.inl h2

private lemma three_guillotine_cut {n m : ℕ} {P : Finset Cell} {f : Fin 3 → Rect}
    (hf : feasible n m P f) :
    AxisGap (fun i => (f i).x₀) (fun i => (f i).x₁) ∨
      AxisGap (fun i => (f i).y₀) (fun i => (f i).y₁) := by
  have hx : ∀ i, (f i).x₀ ≤ (f i).x₁ := fun i => (hf.1 i).1.1
  have hy : ∀ i, (f i).y₀ ≤ (f i).y₁ := fun i => (hf.1 i).1.2
  have hcov0 : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := fun l => by fin_cases l <;> simp
  have hcov1 : ∀ l : Fin 3, l = 1 ∨ l = 0 ∨ l = 2 := fun l => by fin_cases l <;> simp
  have hcov2 : ∀ l : Fin 3, l = 2 ∨ l = 0 ∨ l = 1 := fun l => by fin_cases l <;> simp
  have h01 : ((f 0).x₁ < (f 1).x₀ ∨ (f 1).x₁ < (f 0).x₀) ∨
      ((f 0).y₁ < (f 1).y₀ ∨ (f 1).y₁ < (f 0).y₀) := by
    rcases hf.2.1 0 1 (by decide) with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h02 : ((f 0).x₁ < (f 2).x₀ ∨ (f 2).x₁ < (f 0).x₀) ∨
      ((f 0).y₁ < (f 2).y₀ ∨ (f 2).y₁ < (f 0).y₀) := by
    rcases hf.2.1 0 2 (by decide) with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h12 : ((f 1).x₁ < (f 2).x₀ ∨ (f 2).x₁ < (f 1).x₀) ∨
      ((f 1).y₁ < (f 2).y₀ ∨ (f 2).y₁ < (f 1).y₀) := by
    rcases hf.2.1 1 2 (by decide) with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases h01 with hx01 | hy01 <;> rcases h02 with hx02 | hy02 <;> rcases h12 with hx12 | hy12
  · exact Or.inl (axisGap_of_two_disj _ _ hx 0 1 2 hcov0 hx01 hx02)
  · exact Or.inl (axisGap_of_two_disj _ _ hx 0 1 2 hcov0 hx01 hx02)
  · exact Or.inl (axisGap_of_two_disj _ _ hx 1 0 2 hcov1 hx01.symm hx12)
  · exact Or.inr (axisGap_of_two_disj _ _ hy 2 0 1 hcov2 hy02.symm hy12.symm)
  · exact Or.inl (axisGap_of_two_disj _ _ hx 2 0 1 hcov2 hx02.symm hx12.symm)
  · exact Or.inr (axisGap_of_two_disj _ _ hy 1 0 2 hcov1 hy01.symm hy12)
  · exact Or.inr (axisGap_of_two_disj _ _ hy 0 1 2 hcov0 hy01 hy02)
  · exact Or.inr (axisGap_of_two_disj _ _ hy 0 1 2 hcov0 hy01 hy02)

/-! ### Part E: Conjunct (5) (`check = true ↔ Fits`) -/

private lemma singleCheck_iff_one (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (S : Finset Cell) :
    Guillotine.singleCheck P w a b T S = true ↔ Guillotine.One P w a b T S := by
  unfold Guillotine.singleCheck Guillotine.One
  split_ifs with h
  · rw [decide_eq_true_eq]
    constructor
    · intro hcost
      exact Or.inr ⟨Guillotine.hullBox S h, hullBox_proper h, fun p hp => hullBox_contains h hp, hcost⟩
    · rintro (rfl | ⟨r, _, hcov, hcost⟩)
      · exact absurd rfl h.ne_empty
      · exact (cost_le_of_subbox (hullBox_proper h) (hullBox_subbox h hcov) P w a b).trans hcost
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h]

private lemma fits_empty (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ) :
    ∀ sh : Guillotine.Shape, Guillotine.Fits (Guillotine.One P w a b T) M sh ∅
  | .leaf => Or.inl rfl
  | .branch d L R => by
    refine ⟨0, Nat.zero_le M, ?_, ?_⟩
    · simpa [Guillotine.leftCells] using fits_empty P w a b T M L
    · simpa [Guillotine.rightCells] using fits_empty P w a b T M R

private lemma fits_mono (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ) :
    ∀ (sh : Guillotine.Shape) {S₁ S₂ : Finset Cell}, S₁ ⊆ S₂ →
      Guillotine.Fits (Guillotine.One P w a b T) M sh S₂ →
      Guillotine.Fits (Guillotine.One P w a b T) M sh S₁
  | .leaf, S₁, S₂, hsub, hfit => by
    by_cases h1 : S₁ = ∅
    · exact Or.inl h1
    · rcases hfit with rfl | ⟨r, hrp, hcov, hcost⟩
      · exact absurd (Finset.subset_empty.mp hsub) h1
      · exact Or.inr ⟨r, hrp, fun p hp => hcov p (hsub hp), hcost⟩
  | .branch d L R, S₁, S₂, hsub, ⟨t, htM, hL, hR⟩ => by
    refine ⟨t, htM, ?_, ?_⟩
    · exact fits_mono P w a b T M L (Finset.filter_subset_filter _ hsub) hL
    · exact fits_mono P w a b T M R (Finset.filter_subset_filter _ hsub) hR

private lemma bisect_spec_aux (test : ℕ → Bool) :
    ∀ (d lo hi : ℕ), hi - lo = d → lo < hi → test lo = true → test hi = false →
      lo ≤ Guillotine.bisect test lo hi ∧ Guillotine.bisect test lo hi < hi ∧
        test (Guillotine.bisect test lo hi) = true ∧
        test (Guillotine.bisect test lo hi + 1) = false
  | d, lo, hi, hd, hlt, hlo, hhi => by
    rw [Guillotine.bisect]
    split_ifs with hstop hmid
    · have hhi_eq : hi = lo + 1 := by omega
      refine ⟨le_rfl, hlt, hlo, ?_⟩
      simpa [← hhi_eq] using hhi
    · have hlt' : (lo + hi) / 2 < hi := by omega
      have hd' : hi - (lo + hi) / 2 < d := by omega
      have hrec := bisect_spec_aux test (hi - (lo + hi) / 2) ((lo + hi) / 2) hi rfl hlt' hmid hhi
      exact ⟨le_trans (by omega) hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
    · have hlt' : lo < (lo + hi) / 2 := by omega
      have hd' : (lo + hi) / 2 - lo < d := by omega
      have hmid_false : test ((lo + hi) / 2) = false := Bool.eq_false_iff.mpr hmid
      have hrec := bisect_spec_aux test ((lo + hi) / 2 - lo) lo ((lo + hi) / 2) rfl hlt' hlo hmid_false
      exact ⟨hrec.1, lt_of_lt_of_le hrec.2.1 (by omega), hrec.2.2.1, hrec.2.2.2⟩
termination_by d => d

private lemma check_iff_fits (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ) :
    ∀ (sh : Guillotine.Shape) (S : Finset Cell),
      Guillotine.check (Guillotine.singleCheck P w a b T) M sh S = true ↔
        Guillotine.Fits (Guillotine.One P w a b T) M sh S
  | .leaf, S => singleCheck_iff_one P w a b T S
  | .branch d L R, S => by
    let test : ℕ → Bool := fun t =>
      decide (t ≤ M) && Guillotine.check (Guillotine.singleCheck P w a b T) M L (Guillotine.leftCells S d t)
    have htest_iff : ∀ t, test t = true ↔
        t ≤ M ∧ Guillotine.Fits (Guillotine.One P w a b T) M L (Guillotine.leftCells S d t) := by
      intro t
      dsimp [test]
      rw [Bool.and_eq_true, decide_eq_true_eq, check_iff_fits P w a b T M L]
    have htest0 : test 0 = true := by
      rw [htest_iff]
      refine ⟨Nat.zero_le M, ?_⟩
      have hempty : Guillotine.leftCells S d 0 = ∅ := by
        ext p
        simp [Guillotine.leftCells]
      rw [hempty]
      exact fits_empty P w a b T M L
    have htest_top : test (M + 1) = false := by
      dsimp [test]
      simp
    have htest_anti : ∀ {u v : ℕ}, u ≤ v → test v = true → test u = true := by
      intro u v huv hv
      rw [htest_iff] at hv ⊢
      refine ⟨le_trans huv hv.1, ?_⟩
      have hsub : Guillotine.leftCells S d u ⊆ Guillotine.leftCells S d v := by
        intro p hp
        simp only [Guillotine.leftCells, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, lt_of_lt_of_le hp.2 huv⟩
      exact fits_mono P w a b T M L hsub hv.2
    let t₀ := Guillotine.bisect test 0 (M + 1)
    have hspec := bisect_spec_aux test (M + 1 - 0) 0 (M + 1) rfl (Nat.zero_lt_succ M) htest0 htest_top
    have ht₀_true : test t₀ = true := hspec.2.2.1
    have ht₀_next : test (t₀ + 1) = false := hspec.2.2.2
    have ht₀_max : ∀ t, test t = true → t ≤ t₀ := by
      intro t ht
      by_contra hgt
      have hle : t₀ + 1 ≤ t := by omega
      have h1 := htest_anti hle ht
      rw [ht₀_next] at h1
      cases h1
    change Guillotine.check (Guillotine.singleCheck P w a b T) M R (Guillotine.rightCells S d t₀) = true ↔
      ∃ t ≤ M, Guillotine.Fits (Guillotine.One P w a b T) M L (Guillotine.leftCells S d t) ∧
        Guillotine.Fits (Guillotine.One P w a b T) M R (Guillotine.rightCells S d t)
    rw [check_iff_fits P w a b T M R]
    constructor
    · intro hR
      obtain ⟨ht₀M, hL⟩ := (htest_iff t₀).mp ht₀_true
      exact ⟨t₀, ht₀M, hL, hR⟩
    · rintro ⟨t, htM, hL, hR⟩
      have hle : t ≤ t₀ := ht₀_max t ((htest_iff t).mpr ⟨htM, hL⟩)
      have hsub : Guillotine.rightCells S d t₀ ⊆ Guillotine.rightCells S d t := by
        intro p hp
        simp only [Guillotine.rightCells, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, le_trans hle hp.2⟩
      exact fits_mono P w a b T M R hsub hR

/-! ### Part F: Conjunct (6) (Soundness) -/

private def InBounds (S : Finset Cell) (r : Rect) : Prop :=
  (∀ c, (∀ p ∈ S, p.1 < c) → r.x₁ < c) ∧
  (∀ c, (∀ p ∈ S, c ≤ p.1) → c ≤ r.x₀) ∧
  (∀ c, (∀ p ∈ S, p.2 < c) → r.y₁ < c) ∧
  (∀ c, (∀ p ∈ S, c ≤ p.2) → c ≤ r.y₀)

private lemma inBounds_mono {S₁ S₂ : Finset Cell} (hsub : S₁ ⊆ S₂) {r : Rect}
    (h : InBounds S₁ r) : InBounds S₂ r :=
  ⟨fun c hc => h.1 c fun p hp => hc p (hsub hp),
   fun c hc => h.2.1 c fun p hp => hc p (hsub hp),
   fun c hc => h.2.2.1 c fun p hp => hc p (hsub hp),
   fun c hc => h.2.2.2 c fun p hp => hc p (hsub hp)⟩

private lemma fits_sound {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b T : ℝ≥0}
    (hP : ∀ p ∈ P, p.1 < n ∧ p.2 < m ∧ 0 < w p) (M : ℕ) :
    ∀ (sh : Guillotine.Shape) (S : Finset Cell), S ⊆ P →
      Guillotine.Fits (Guillotine.One P w a b T) M sh S →
      ∃ rs : List Rect, rs.length ≤ sh.leaves ∧ rs.Pairwise Rect.apart ∧
        (∀ r ∈ rs, r.inside n m ∧ r.cost P w a b ≤ T ∧ InBounds S r) ∧
        ∀ p ∈ S, ∃ r ∈ rs, r.contains p
  | .leaf, S, hSP, hfit => by
    by_cases hne : S.Nonempty
    · rcases hfit with rfl | ⟨r, _, hcov, hcost⟩
      · exact absurd rfl hne.ne_empty
      · let r' := Guillotine.hullBox S hne
        have hr'p : r'.proper := hullBox_proper hne
        have hr'sub : r'.subbox r := hullBox_subbox hne hcov
        have hr'cost : r'.cost P w a b ≤ T :=
          (cost_le_of_subbox hr'p hr'sub P w a b).trans hcost
        have hIB : InBounds S r' := by
          refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
          · exact (Finset.sup'_lt_iff hne (f := Prod.fst)).mpr hc
          · exact Finset.le_inf' hne Prod.fst hc
          · exact (Finset.sup'_lt_iff hne (f := Prod.snd)).mpr hc
          · exact Finset.le_inf' hne Prod.snd hc
        have hr'in : r'.inside n m :=
          ⟨hr'p, hIB.1 n (fun p hp => (hP p (hSP hp)).1),
            hIB.2.2.1 m (fun p hp => (hP p (hSP hp)).2.1)⟩
        refine ⟨[r'], by simp [Guillotine.Shape.leaves], by simp, ?_, ?_⟩
        · intro r₀ hr₀
          simp only [List.mem_singleton] at hr₀
          subst hr₀
          exact ⟨hr'in, hr'cost, hIB⟩
        · intro p hp
          exact ⟨r', by simp, hullBox_contains hne hp⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨[], by simp [Guillotine.Shape.leaves], by simp, by simp, by simp⟩
  | .branch d L R, S, hSP, ⟨t, _, hL, hR⟩ => by
    have hsubL : Guillotine.leftCells S d t ⊆ S := Finset.filter_subset _ _
    have hsubR : Guillotine.rightCells S d t ⊆ S := Finset.filter_subset _ _
    obtain ⟨rsL, hlenL, hpwL, hpropL, hcovL⟩ :=
      fits_sound hP M L (Guillotine.leftCells S d t) (hsubL.trans hSP) hL
    obtain ⟨rsR, hlenR, hpwR, hpropR, hcovR⟩ :=
      fits_sound hP M R (Guillotine.rightCells S d t) (hsubR.trans hSP) hR
    refine ⟨rsL ++ rsR, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, Guillotine.Shape.leaves]
      omega
    · rw [List.pairwise_append]
      refine ⟨hpwL, hpwR, fun r₁ hr₁ r₂ hr₂ => ?_⟩
      have hIB1 := (hpropL r₁ hr₁).2.2
      have hIB2 := (hpropR r₂ hr₂).2.2
      cases d
      · have hy1 : r₁.y₁ < t := hIB1.2.2.1 t fun p hp => by
          simpa [Guillotine.leftCells] using (Finset.mem_filter.mp hp).2
        have hy2 : t ≤ r₂.y₀ := hIB2.2.2.2 t fun p hp => by
          simpa [Guillotine.rightCells] using (Finset.mem_filter.mp hp).2
        exact Or.inr (Or.inr (Or.inl (lt_of_lt_of_le hy1 hy2)))
      · have hx1 : r₁.x₁ < t := hIB1.1 t fun p hp => by
          simpa [Guillotine.leftCells] using (Finset.mem_filter.mp hp).2
        have hx2 : t ≤ r₂.x₀ := hIB2.2.1 t fun p hp => by
          simpa [Guillotine.rightCells] using (Finset.mem_filter.mp hp).2
        exact Or.inl (lt_of_lt_of_le hx1 hx2)
    · intro r hr
      rcases List.mem_append.mp hr with hrL | hrR
      · obtain ⟨hin, hc, hIB⟩ := hpropL r hrL
        exact ⟨hin, hc, inBounds_mono hsubL hIB⟩
      · obtain ⟨hin, hc, hIB⟩ := hpropR r hrR
        exact ⟨hin, hc, inBounds_mono hsubR hIB⟩
    · intro p hp
      by_cases hlt : (if d then p.1 else p.2) < t
      · have hpL : p ∈ Guillotine.leftCells S d t := by
          simp [Guillotine.leftCells, hp, hlt]
        obtain ⟨r, hr, hrc⟩ := hcovL p hpL
        exact ⟨r, List.mem_append_left rsR hr, hrc⟩
      · have hpR : p ∈ Guillotine.rightCells S d t := by
          simp [Guillotine.rightCells, hp, le_of_not_gt hlt]
        obtain ⟨r, hr, hrc⟩ := hcovR p hpR
        exact ⟨r, List.mem_append_right rsL hr, hrc⟩

/-! ### Part G: Conjunct (7) (Completeness of `threeSearch`) -/

private lemma mem_trees_two_right (d₁ d₂ : Bool) :
    Guillotine.Shape.branch d₁ .leaf (.branch d₂ .leaf .leaf) ∈ Guillotine.trees 2 ∧
      (Guillotine.Shape.branch d₁ .leaf (.branch d₂ .leaf .leaf)).leaves = 3 := by
  cases d₁ <;> cases d₂ <;> constructor <;> simp [Guillotine.trees, Guillotine.Shape.leaves]

private lemma mem_trees_two_left (d₁ d₂ : Bool) :
    Guillotine.Shape.branch d₁ (.branch d₂ .leaf .leaf) .leaf ∈ Guillotine.trees 2 ∧
      (Guillotine.Shape.branch d₁ (.branch d₂ .leaf .leaf) .leaf).leaves = 3 := by
  cases d₁ <;> cases d₂ <;> constructor <;> simp [Guillotine.trees, Guillotine.Shape.leaves]

private lemma exists_fits_two {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b T : ℝ≥0}
    (S : Finset Cell) {r₁ r₂ : Rect}
    (h1 : r₁.inside n m) (h2 : r₂.inside n m) (hap : r₁.apart r₂)
    (hc1 : r₁.cost P w a b ≤ T) (hc2 : r₂.cost P w a b ≤ T)
    (hcov : ∀ p ∈ S, r₁.contains p ∨ r₂.contains p) :
    ∃ d : Bool, Guillotine.Fits (Guillotine.One P w a b T) (max n m) (.branch d .leaf .leaf) S := by
  rcases hap with h | h | h | h
  · refine ⟨true, r₂.x₀, ?_, ?_, ?_⟩
    · have : r₂.x₀ < n := lt_of_le_of_lt h2.1.1 h2.2.1
      exact le_trans (le_of_lt this) (le_max_left _ _)
    · refine Or.inr ⟨r₁, h1.1, fun p hp => ?_, hc1⟩
      simp only [Guillotine.leftCells, Finset.mem_filter, ↓reduceIte] at hp
      rcases hcov p hp.1 with h1p | h2p
      · exact h1p
      · unfold Rect.contains at h2p; omega
    · refine Or.inr ⟨r₂, h2.1, fun p hp => ?_, hc2⟩
      simp only [Guillotine.rightCells, Finset.mem_filter, ↓reduceIte] at hp
      rcases hcov p hp.1 with h1p | h2p
      · unfold Rect.contains at h1p; omega
      · exact h2p
  · refine ⟨true, r₁.x₀, ?_, ?_, ?_⟩
    · have : r₁.x₀ < n := lt_of_le_of_lt h1.1.1 h1.2.1
      exact le_trans (le_of_lt this) (le_max_left _ _)
    · refine Or.inr ⟨r₂, h2.1, fun p hp => ?_, hc2⟩
      simp only [Guillotine.leftCells, Finset.mem_filter, ↓reduceIte] at hp
      rcases hcov p hp.1 with h1p | h2p
      · unfold Rect.contains at h1p; omega
      · exact h2p
    · refine Or.inr ⟨r₁, h1.1, fun p hp => ?_, hc1⟩
      simp only [Guillotine.rightCells, Finset.mem_filter, ↓reduceIte] at hp
      rcases hcov p hp.1 with h1p | h2p
      · exact h1p
      · unfold Rect.contains at h2p; omega
  · refine ⟨false, r₂.y₀, ?_, ?_, ?_⟩
    · have : r₂.y₀ < m := lt_of_le_of_lt h2.1.2 h2.2.2
      exact le_trans (le_of_lt this) (le_max_right _ _)
    · refine Or.inr ⟨r₁, h1.1, fun p hp => ?_, hc1⟩
      simp only [Guillotine.leftCells, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at hp
      rcases hcov p hp.1 with h1p | h2p
      · exact h1p
      · unfold Rect.contains at h2p; omega
    · refine Or.inr ⟨r₂, h2.1, fun p hp => ?_, hc2⟩
      simp only [Guillotine.rightCells, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at hp
      rcases hcov p hp.1 with h1p | h2p
      · unfold Rect.contains at h1p; omega
      · exact h2p
  · refine ⟨false, r₁.y₀, ?_, ?_, ?_⟩
    · have : r₁.y₀ < m := lt_of_le_of_lt h1.1.2 h1.2.2
      exact le_trans (le_of_lt this) (le_max_right _ _)
    · refine Or.inr ⟨r₂, h2.1, fun p hp => ?_, hc2⟩
      simp only [Guillotine.leftCells, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at hp
      rcases hcov p hp.1 with h1p | h2p
      · unfold Rect.contains at h1p; omega
      · exact h2p
    · refine Or.inr ⟨r₁, h1.1, fun p hp => ?_, hc1⟩
      simp only [Guillotine.rightCells, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at hp
      rcases hcov p hp.1 with h1p | h2p
      · exact h1p
      · unfold Rect.contains at h2p; omega

private lemma threeSearch_of_fits {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b T : ℝ≥0}
    {sh : Guillotine.Shape} (hmem : sh ∈ Guillotine.trees 2) (hlv : sh.leaves = 3)
    (hfit : Guillotine.Fits (Guillotine.One P w a b T) (max n m) sh P) :
    Guillotine.threeSearch (Guillotine.singleCheck P w a b T) (max n m) P = true := by
  unfold Guillotine.threeSearch
  rw [List.any_eq_true]
  refine ⟨sh, hmem, ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq, check_iff_fits]
  exact ⟨hlv, hfit⟩

private lemma threeSearch_one_left {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b T : ℝ≥0}
    {f : Fin 3 → Rect} (hf : feasible n m P f) (hscore : score P w a b f ≤ T)
    (d₁ : Bool) (t₁ : ℕ) (ht₁ : t₁ ≤ max n m) (leftPred rightPred : Fin 3 → Prop)
    (hL_imp : ∀ i, leftPred i → ∀ p, (f i).contains p → (if d₁ then p.1 else p.2) < t₁)
    (hR_imp : ∀ i, rightPred i → ∀ p, (f i).contains p → t₁ ≤ (if d₁ then p.1 else p.2))
    {i j k : Fin 3} (hjk : j ≠ k) (hcov3 : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k)
    (hi : leftPred i) (hj : rightPred j) (hk : rightPred k) :
    Guillotine.threeSearch (Guillotine.singleCheck P w a b T) (max n m) P = true := by
  have hc : ∀ l : Fin 3, (f l).cost P w a b ≤ T := fun l =>
    (Finset.le_sup (f := fun q => (f q).cost P w a b) (Finset.mem_univ l)).trans hscore
  have hcovL : ∀ p ∈ Guillotine.leftCells P d₁ t₁, (f i).contains p := by
    intro p hp
    simp only [Guillotine.leftCells, Finset.mem_filter] at hp
    obtain ⟨l, hl⟩ := hf.2.2 p hp.1
    rcases hcov3 l with hli | hlj | hlk
    · rwa [hli] at hl
    · exfalso; rw [hlj] at hl; have := hR_imp j hj p hl; omega
    · exfalso; rw [hlk] at hl; have := hR_imp k hk p hl; omega
  have hcovR : ∀ p ∈ Guillotine.rightCells P d₁ t₁, (f j).contains p ∨ (f k).contains p := by
    intro p hp
    simp only [Guillotine.rightCells, Finset.mem_filter] at hp
    obtain ⟨l, hl⟩ := hf.2.2 p hp.1
    rcases hcov3 l with hli | hlj | hlk
    · exfalso; rw [hli] at hl; have := hL_imp i hi p hl; omega
    · rw [hlj] at hl; exact Or.inl hl
    · rw [hlk] at hl; exact Or.inr hl
  obtain ⟨d₂, hfitR⟩ := exists_fits_two (Guillotine.rightCells P d₁ t₁)
    (hf.1 j) (hf.1 k) (hf.2.1 j k hjk) (hc j) (hc k) hcovR
  have hmt := mem_trees_two_right d₁ d₂
  exact threeSearch_of_fits hmt.1 hmt.2
    ⟨t₁, ht₁, Or.inr ⟨f i, (hf.1 i).1, hcovL, hc i⟩, hfitR⟩

private lemma threeSearch_two_left {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b T : ℝ≥0}
    {f : Fin 3 → Rect} (hf : feasible n m P f) (hscore : score P w a b f ≤ T)
    (d₁ : Bool) (t₁ : ℕ) (ht₁ : t₁ ≤ max n m) (leftPred rightPred : Fin 3 → Prop)
    (hL_imp : ∀ i, leftPred i → ∀ p, (f i).contains p → (if d₁ then p.1 else p.2) < t₁)
    (hR_imp : ∀ i, rightPred i → ∀ p, (f i).contains p → t₁ ≤ (if d₁ then p.1 else p.2))
    {i j k : Fin 3} (hij : i ≠ j) (hcov3 : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k)
    (hi : leftPred i) (hj : leftPred j) (hk : rightPred k) :
    Guillotine.threeSearch (Guillotine.singleCheck P w a b T) (max n m) P = true := by
  have hc : ∀ l : Fin 3, (f l).cost P w a b ≤ T := fun l =>
    (Finset.le_sup (f := fun q => (f q).cost P w a b) (Finset.mem_univ l)).trans hscore
  have hcovL : ∀ p ∈ Guillotine.leftCells P d₁ t₁, (f i).contains p ∨ (f j).contains p := by
    intro p hp
    simp only [Guillotine.leftCells, Finset.mem_filter] at hp
    obtain ⟨l, hl⟩ := hf.2.2 p hp.1
    rcases hcov3 l with hli | hlj | hlk
    · rw [hli] at hl; exact Or.inl hl
    · rw [hlj] at hl; exact Or.inr hl
    · exfalso; rw [hlk] at hl; have := hR_imp k hk p hl; omega
  have hcovR : ∀ p ∈ Guillotine.rightCells P d₁ t₁, (f k).contains p := by
    intro p hp
    simp only [Guillotine.rightCells, Finset.mem_filter] at hp
    obtain ⟨l, hl⟩ := hf.2.2 p hp.1
    rcases hcov3 l with hli | hlj | hlk
    · exfalso; rw [hli] at hl; have := hL_imp i hi p hl; omega
    · exfalso; rw [hlj] at hl; have := hL_imp j hj p hl; omega
    · rwa [hlk] at hl
  obtain ⟨d₂, hfitL⟩ := exists_fits_two (Guillotine.leftCells P d₁ t₁)
    (hf.1 i) (hf.1 j) (hf.2.1 i j hij) (hc i) (hc j) hcovL
  have hmt := mem_trees_two_left d₁ d₂
  exact threeSearch_of_fits hmt.1 hmt.2
    ⟨t₁, ht₁, hfitL, Or.inr ⟨f k, (hf.1 k).1, hcovR, hc k⟩⟩

private lemma threeSearch_of_split {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b T : ℝ≥0}
    {f : Fin 3 → Rect} (hf : feasible n m P f) (hscore : score P w a b f ≤ T)
    (d₁ : Bool) (t₁ : ℕ) (ht₁ : t₁ ≤ max n m) (leftPred rightPred : Fin 3 → Prop)
    (hL_ne : ∃ i, leftPred i) (hR_ne : ∃ i, rightPred i)
    (hpart : ∀ i, leftPred i ∨ rightPred i)
    (hdisj : ∀ i, ¬ (leftPred i ∧ rightPred i))
    (hL_imp : ∀ i, leftPred i → ∀ p, (f i).contains p → (if d₁ then p.1 else p.2) < t₁)
    (hR_imp : ∀ i, rightPred i → ∀ p, (f i).contains p → t₁ ≤ (if d₁ then p.1 else p.2)) :
    Guillotine.threeSearch (Guillotine.singleCheck P w a b T) (max n m) P = true := by
  have h012 : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := fun l => by fin_cases l <;> simp
  have h102 : ∀ l : Fin 3, l = 1 ∨ l = 0 ∨ l = 2 := fun l => by fin_cases l <;> simp
  have h201 : ∀ l : Fin 3, l = 2 ∨ l = 0 ∨ l = 1 := fun l => by fin_cases l <;> simp
  have h021 : ∀ l : Fin 3, l = 0 ∨ l = 2 ∨ l = 1 := fun l => by fin_cases l <;> simp
  have h120 : ∀ l : Fin 3, l = 1 ∨ l = 2 ∨ l = 0 := fun l => by fin_cases l <;> simp
  by_cases h0 : leftPred 0 <;> by_cases h1 : leftPred 1 <;> by_cases h2 : leftPred 2
  · exfalso
    obtain ⟨i, hi⟩ := hR_ne
    fin_cases i
    · exact hdisj 0 ⟨h0, hi⟩
    · exact hdisj 1 ⟨h1, hi⟩
    · exact hdisj 2 ⟨h2, hi⟩
  · exact threeSearch_two_left hf hscore d₁ t₁ ht₁ leftPred rightPred hL_imp hR_imp
      (by decide) h012 h0 h1 ((hpart 2).resolve_left h2)
  · exact threeSearch_two_left hf hscore d₁ t₁ ht₁ leftPred rightPred hL_imp hR_imp
      (by decide) h021 h0 h2 ((hpart 1).resolve_left h1)
  · exact threeSearch_one_left hf hscore d₁ t₁ ht₁ leftPred rightPred hL_imp hR_imp
      (by decide) h012 h0 ((hpart 1).resolve_left h1) ((hpart 2).resolve_left h2)
  · exact threeSearch_two_left hf hscore d₁ t₁ ht₁ leftPred rightPred hL_imp hR_imp
      (by decide) h120 h1 h2 ((hpart 0).resolve_left h0)
  · exact threeSearch_one_left hf hscore d₁ t₁ ht₁ leftPred rightPred hL_imp hR_imp
      (by decide) h102 h1 ((hpart 0).resolve_left h0) ((hpart 2).resolve_left h2)
  · exact threeSearch_one_left hf hscore d₁ t₁ ht₁ leftPred rightPred hL_imp hR_imp
      (by decide) h201 h2 ((hpart 0).resolve_left h0) ((hpart 1).resolve_left h1)
  · exfalso
    obtain ⟨i, hi⟩ := hL_ne
    fin_cases i
    · exact hdisj 0 ⟨hi, (hpart 0).resolve_left h0⟩
    · exact hdisj 1 ⟨hi, (hpart 1).resolve_left h1⟩
    · exact hdisj 2 ⟨hi, (hpart 2).resolve_left h2⟩

private lemma threeSearch_complete {n m : ℕ} {P : Finset Cell} {w : Cell → ℕ} {a b T : ℝ≥0}
    {f : Fin 3 → Rect} (hf : feasible n m P f) (hscore : score P w a b f ≤ T) :
    Guillotine.threeSearch (Guillotine.singleCheck P w a b T) (max n m) P = true := by
  rcases three_guillotine_cut hf with ⟨t₁, hL, ⟨iR, hiR⟩, hpart⟩ | ⟨t₁, hL, ⟨iR, hiR⟩, hpart⟩
  · have ht₁ : t₁ ≤ max n m := by
      have hx : (f iR).x₀ < n := lt_of_le_of_lt (hf.1 iR).1.1 (hf.1 iR).2.1
      exact le_trans (le_trans hiR (le_of_lt hx)) (le_max_left _ _)
    refine threeSearch_of_split hf hscore true t₁ ht₁
      (fun i => (f i).x₁ < t₁) (fun i => t₁ ≤ (f i).x₀)
      hL ⟨iR, hiR⟩ hpart ?_ ?_ ?_
    · intro i ⟨h1, h2⟩
      have := (hf.1 i).1.1
      omega
    · intro i hi p hp
      simp only [↓reduceIte]
      unfold Rect.contains at hp
      omega
    · intro i hi p hp
      simp only [↓reduceIte]
      unfold Rect.contains at hp
      omega
  · have ht₁ : t₁ ≤ max n m := by
      have hy : (f iR).y₀ < m := lt_of_le_of_lt (hf.1 iR).1.2 (hf.1 iR).2.2
      exact le_trans (le_trans hiR (le_of_lt hy)) (le_max_right _ _)
    refine threeSearch_of_split hf hscore false t₁ ht₁
      (fun i => (f i).y₁ < t₁) (fun i => t₁ ≤ (f i).y₀)
      hL ⟨iR, hiR⟩ hpart ?_ ?_ ?_
    · intro i ⟨h1, h2⟩
      have := (hf.1 i).1.2
      omega
    · intro i hi p hp
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Rect.contains at hp
      omega
    · intro i hi p hp
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Rect.contains at hp
      omega

end OMA.P_mo_141797

theorem OMA.solution : type_of% @OMA.S_mo_141797.main := by
  intro n m J P w a b hP _hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_141797.answers_nonempty_iff
  · exact OMA.P_mo_141797.mem_answers_iff
  · intro f hf
    exact OMA.P_mo_141797.two_sweep_exact hP hf
  · intro f hf
    exact OMA.P_mo_141797.three_guillotine_cut hf
  · intro T M sh
    exact OMA.P_mo_141797.check_iff_fits P w a b T M sh P
  · intro T M sh hchk
    rw [OMA.P_mo_141797.check_iff_fits] at hchk
    obtain ⟨rs, hlen, hpw, hprop, hcov⟩ :=
      OMA.P_mo_141797.fits_sound hP M sh P (Finset.Subset.refl P) hchk
    exact ⟨rs, hlen, hpw, fun r hr => ⟨(hprop r hr).1, (hprop r hr).2.1⟩, hcov⟩
  · intro T f hf hscore
    exact OMA.P_mo_141797.threeSearch_complete hf hscore
