import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3
import Mathlib

/-! Parallel pencils of four-point lines.

Fix a slope `c` and put `f x = x 1 - c * x 0`. If a line `L = line[a, b]` contains two distinct
points `p, q` with `f p = f q`, then `f` is constant on `L` (it is affine along `L`). The level
sets of `f` are collinear, so two such lines meeting in a point lie in one level set and
coincide. Hence the sets `S ∩ L` for these lines are pairwise disjoint, each has exactly four
elements, and four times their number is at most `|S|`. -/

namespace Erdos101Pencil

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- The slope functional. -/
noncomputable def fc (c : ℝ) (x : ℝ²) : ℝ := x 1 - c * x 0

lemma fc_lineMap (c : ℝ) (a b : ℝ²) (r : ℝ) :
    fc c (AffineMap.lineMap a b r) = fc c a + r * (fc c b - fc c a) := by
  simp only [fc, AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Level sets of the slope functional are collinear. -/
lemma level_collinear (c v : ℝ) : Collinear ℝ {y : ℝ² | fc c y = v} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, v],
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, c], ?_⟩
  intro y hy
  simp only [Set.mem_ofPred_eq, fc] at hy
  refine ⟨y 0, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp; linarith

/-- On a line through two distinct points of the same level, the functional is constant. -/
lemma const_on_line (c : ℝ) {a b p q x : ℝ²} (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b])
    (hpq : p ≠ q) (hf : fc c p = fc c q) (hx : x ∈ line[ℝ, a, b]) :
    fc c x = fc c p ∧ fc c a = fc c p ∧ fc c b = fc c p := by
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨s', rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [fc_lineMap, fc_lineMap] at hf
  have hss : s ≠ s' := by rintro rfl; exact hpq rfl
  have hba : fc c b = fc c a := by
    have h1 : (s - s') * (fc c b - fc c a) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h) hss
    · linarith
  rw [fc_lineMap, fc_lineMap, hba]
  refine ⟨by ring, by ring, by ring⟩

/-- Two lines on which `fc c` is constant, meeting in a point, coincide. -/
lemma line_eq (c : ℝ) {a b a' b' : ℝ²} (hab : a ≠ b) (v : ℝ)
    (ha : fc c a = v) (hb : fc c b = v) (ha' : fc c a' = v) (hb' : fc c b' = v) :
    line[ℝ, a', b'] ≤ line[ℝ, a, b] := by
  have hcol := level_collinear c v
  apply affineSpan_pair_le_of_mem_of_mem
  · exact hcol.mem_affineSpan_of_mem_of_ne ha hb ha' hab
  · exact hcol.mem_affineSpan_of_mem_of_ne ha hb hb' hab

lemma pencil (c : ℝ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - c * p 0 = q 1 - c * q 0)).card ≤ S.card := by
  set F := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - c * p 0 = q 1 - c * q 0) with hF
  -- structural facts about members of `F`
  have hmem : ∀ L ∈ F, ∃ a b : ℝ², a ≠ b ∧ L = line[ℝ, a, b] ∧
      (S.filter (fun x => x ∈ L)).card = 4 ∧
      ∀ x ∈ L, fc c a = fc c x ∧ fc c b = fc c x := by
    intro L hL
    obtain ⟨hLA, p, -, q, -, hpL, hqL, hpq, hf⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨a, -, b, -, hab, rfl⟩, hcard⟩ := hA L hLA
    refine ⟨a, b, hab, rfl, ?_, ?_⟩
    · rw [← hcard, ← Set.ncard_coe_finset]
      congr 1
      ext x; simp [and_comm]
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := const_on_line c hpL hqL hpq hf hx
      exact ⟨h2.trans h1.symm, h3.trans h1.symm⟩
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => S.filter (fun x => x ∈ L)) := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    apply hne
    obtain ⟨a, b, hab, rfl, -, hc⟩ := hmem L hL
    obtain ⟨a', b', hab', rfl, -, hc'⟩ := hmem L' hL'
    have hx1 := (Finset.mem_filter.mp hx).2
    have hx2 := (Finset.mem_filter.mp hx').2
    obtain ⟨e1, e2⟩ := hc x hx1
    obtain ⟨e3, e4⟩ := hc' x hx2
    exact le_antisymm (line_eq c hab' _ e3 e4 e1 e2) (line_eq c hab _ e1 e2 e3 e4)
  have hcard := Finset.card_biUnion hdisj
  have hsub : F.biUnion (fun L => S.filter (fun x => x ∈ L)) ⊆ S := by
    intro x hx
    obtain ⟨L, -, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx).1
  have hsum : ∑ L ∈ F, (S.filter (fun x => x ∈ L)).card = ∑ _L ∈ F, 4 :=
    Finset.sum_congr rfl fun L hL => by
      obtain ⟨a, b, -, -, h4, -⟩ := hmem L hL
      exact h4
  rw [hsum, Finset.sum_const, smul_eq_mul] at hcard
  have := Finset.card_le_card hsub
  omega

end Erdos101Pencil

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3.H1 := by
  intro S A hA
  exact ⟨Erdos101Pencil.pencil 2 S A hA, Erdos101Pencil.pencil (-2) S A hA⟩
