import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R3
import Mathlib

/-! Parallel-pencil bound. A line through two distinct points `p, q` with
`p 1 - c * p 0 = q 1 - c * q 0` is exactly the level set `{z | z 1 - c * z 0 = p 1 - c * p 0}`.
Hence two such lines sharing a point coincide, so the counted lines are pairwise disjoint,
each meets `S` in exactly four points, and four times their number is at most `|S|`. -/

namespace PencilBound

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

lemma lineMap_coord (x y : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap x y t : ℝ²) i = x i + t * (y i - x i) := by
  rw [AffineMap.lineMap_apply]
  simp [vsub_eq_sub, vadd_eq_add]
  ring

lemma level_set (c : ℝ) (S : Set ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 S) (p q : ℝ²) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q)
    (hg : p 1 - c * p 0 = q 1 - c * q 0) :
    ∀ z : ℝ², z ∈ L ↔ z 1 - c * z 0 = p 1 - c * p 0 := by
  obtain ⟨⟨x, _, y, _, hxy, rfl⟩, _⟩ := hL
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp hq
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨s', rfl⟩ := hq
  simp only [lineMap_coord] at hg
  have hss : s ≠ s' := by rintro rfl; exact hpq rfl
  have hd : (y 1 - x 1) = c * (y 0 - x 0) := by
    have h : (s - s') * ((y 1 - x 1) - c * (y 0 - x 0)) = 0 := by linear_combination hg
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hss
    · linarith
  have hd0 : y 0 - x 0 ≠ 0 := by
    intro h0
    apply hxy
    ext i
    fin_cases i
    · simp; linarith
    · simp; rw [h0, mul_zero] at hd; linarith
  intro z
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [lineMap_coord]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [lineMap_coord]
    rw [hd]; ring
  · intro hz
    refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
    ext i
    fin_cases i
    · simp only [lineMap_coord]; simp; field_simp; ring
    · simp only [lineMap_coord]; simp; rw [hd]; field_simp; rw [hd] at hz; linarith

lemma pencil (c : ℝ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - c * p 0 = q 1 - c * q 0)).card ≤ S.card := by
  set F := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - c * p 0 = q 1 - c * q 0) with hF
  have hcard : ∀ L ∈ F, (S.filter (fun z => z ∈ L)).card = 4 := by
    intro L hLF
    have h4 := (hA L (Finset.mem_filter.mp hLF).1).2
    have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun z => z ∈ L) : Finset ℝ²) : Set ℝ²) := by
      ext z; simp [and_comm]
    rw [hset, Set.ncard_coe_finset] at h4
    exact h4
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (fun z => z ∈ L)) := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr hr'
    apply hne
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, hg⟩ := Finset.mem_filter.mp hL
    obtain ⟨hLA', p', _, q', _, hp', hq', hpq', hg'⟩ := Finset.mem_filter.mp hL'
    have e := level_set c _ L (hA L hLA) p q hp hq hpq hg
    have e' := level_set c _ L' (hA L' hLA') p' q' hp' hq' hpq' hg'
    have hrL := (Finset.mem_filter.mp hr).2
    have hrL' := (Finset.mem_filter.mp hr').2
    apply AffineSubspace.ext
    intro z
    rw [e z, e' z, ← (e r).mp hrL, ← (e' r).mp hrL']
  have hsub : F.biUnion (fun L => S.filter (fun z => z ∈ L)) ⊆ S := by
    intro z hz
    obtain ⟨L, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hz).1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul] at h1
  linarith

end PencilBound

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R3.H1 := by
  intro S A hA
  exact ⟨PencilBound.pencil 2 S A hA, PencilBound.pencil (-2) S A hA⟩
