import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1
import Mathlib

/-!
# Proof of `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1.H1`

Parallel-pencil four-point line bounds for slopes `1` and `-1`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma line_slope_eq {m : ℝ} {a b p q : ℝ²}
    (hab : a ≠ b) (hp : p ∈ affineSpan ℝ {a, b}) (hq : q ∈ affineSpan ℝ {a, b})
    (hpq : p ≠ q) (hslope : p 1 - m * p 0 = q 1 - m * q 0) :
    b 1 - a 1 = m * (b 0 - a 0) ∧ b 0 - a 0 ≠ 0 := by
  obtain ⟨tp, htp⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨tq, htq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have htpq : tp ≠ tq := by
    intro h
    apply hpq
    rw [← htp, ← htq, h]
  rw [← htp, ← htq] at hslope
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hslope
  have hdiff : (tp - tq) * ((b 1 - a 1) - m * (b 0 - a 0)) = 0 := by linarith
  have h0 : (b 1 - a 1) - m * (b 0 - a 0) = 0 := by
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd (sub_eq_zero.mp h) htpq
    · exact h
  have hba : b 1 - a 1 = m * (b 0 - a 0) := sub_eq_zero.mp h0
  refine ⟨hba, ?_⟩
  intro h0x
  apply hab
  ext i
  fin_cases i <;> dsimp
  · linarith
  · have : b 1 - a 1 = 0 := by rw [hba, h0x, mul_zero]
    linarith

private lemma affineSpan_subset_of_same_slope {m : ℝ} {a b a' b' r : ℝ²}
    (hba : b 1 - a 1 = m * (b 0 - a 0))
    (hba' : b' 1 - a' 1 = m * (b' 0 - a' 0)) (hb0' : b' 0 - a' 0 ≠ 0)
    (hr1 : r ∈ affineSpan ℝ {a, b}) (hr2 : r ∈ affineSpan ℝ {a', b'}) :
    affineSpan ℝ {a, b} ≤ affineSpan ℝ {a', b'} := by
  intro x hx
  obtain ⟨tx, htx⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨tr, htr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr1
  obtain ⟨tr', htr'⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr2
  rw [← htx, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨tr' + (tx - tr) * (b 0 - a 0) / (b' 0 - a' 0), ?_⟩
  have h0 : r 0 = AffineMap.lineMap a b tr 0 := by rw [htr]
  have h1 : r 1 = AffineMap.lineMap a b tr 1 := by rw [htr]
  have h0' : r 0 = AffineMap.lineMap a' b' tr' 0 := by rw [htr']
  have h1' : r 1 = AffineMap.lineMap a' b' tr' 1 := by rw [htr']
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h0 h1 h0' h1'
  ext i
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  fin_cases i <;> dsimp
  · field_simp [hb0']
    nlinarith
  · field_simp [hb0']
    linear_combination (b' 0 - a' 0) * (h1 - h1') + (tx - tr) * (b 0 - a 0) * hba' -
      (tx - tr) * (b' 0 - a' 0) * hba

private lemma slope_parallel_bound (m : ℝ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0)).card ≤ S.card := by
  let F := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    p 1 - m * p 0 = q 1 - m * q 0)
  let pts : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun x => x ∈ L)
  have hsub : F.biUnion pts ⊆ S := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨L, _, hxL⟩ := hx
    exact (Finset.mem_filter.mp hxL).1
  have hcard : ∀ L ∈ F, (pts L).card = 4 := by
    intro L hL
    have hLA := hA L (Finset.mem_filter.mp hL).1
    have hncard : (↑L ∩ (S : Set ℝ²)).ncard = 4 := hLA.2
    have heq : (pts L : Set ℝ²) = ↑L ∩ (S : Set ℝ²) := by
      ext x
      simp [pts, Set.mem_inter_iff, and_comm]
    rw [← Set.ncard_coe_finset (pts L), heq, hncard]
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have hrL₁ : r ∈ L₁ := (Finset.mem_filter.mp hr₁).2
    have hrL₂ : r ∈ L₂ := (Finset.mem_filter.mp hr₂).2
    obtain ⟨hL₁A, p₁, _, q₁, _, hp₁L, hq₁L, hpq₁, hslope₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂A, p₂, _, q₂, _, hp₂L, hq₂L, hpq₂, hslope₂⟩ := Finset.mem_filter.mp hL₂
    obtain ⟨⟨a₁, _, b₁, _, hab₁, rfl⟩, _⟩ := hA L₁ hL₁A
    obtain ⟨⟨a₂, _, b₂, _, hab₂, rfl⟩, _⟩ := hA L₂ hL₂A
    obtain ⟨hba₁, hb0₁⟩ := line_slope_eq hab₁ hp₁L hq₁L hpq₁ hslope₁
    obtain ⟨hba₂, hb0₂⟩ := line_slope_eq hab₂ hp₂L hq₂L hpq₂ hslope₂
    apply hne
    exact le_antisymm
      (affineSpan_subset_of_same_slope hba₁ hba₂ hb0₂ hrL₁ hrL₂)
      (affineSpan_subset_of_same_slope hba₂ hba₁ hb0₁ hrL₂ hrL₁)
  calc
    4 * F.card = ∑ _L ∈ F, 4 := by simp [mul_comm]
    _ = ∑ L ∈ F, (pts L).card := Finset.sum_congr rfl (fun L hL => (hcard L hL).symm)
    _ = (F.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1.H1 := by
  intro S A hA
  exact ⟨slope_parallel_bound 1 S A hA, slope_parallel_bound (-1) S A hA⟩
