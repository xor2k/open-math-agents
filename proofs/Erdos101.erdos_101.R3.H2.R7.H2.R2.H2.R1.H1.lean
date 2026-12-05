import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R1
open OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2 (four_lines_finite)
open EuclideanGeometry
open scoped Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R1.H1 := by
  classical
  unfold H1
  intro B W a b hprivate
  let L := (four_lines_finite W).toFinset.filter fun l =>
    ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
      ¬ Disjoint ({a p, b p} : Finset ℝ²) {a q, b q}
  change L.card ≤ B.card ^ 3
  let T := B ×ˢ (B ×ˢ B)
  let pointsOn (l : AffineSubspace ℝ ℝ²) := W.filter fun r => r ∈ l
  let Fits (l : AffineSubspace ℝ ℝ²) (t : ℝ² × ℝ² × ℝ²) : Prop :=
    ∃ p q : ℝ², pointsOn line[ℝ,t.1,t.2.1] = {p} ∧
      pointsOn line[ℝ,t.1,t.2.2] = {q} ∧ line[ℝ,p,q] = l
  have line_eq {l : AffineSubspace ℝ ℝ²} {p q : ℝ²}
      (hl : l ∈ (four_lines_finite W).toFinset)
      (hp : p ∈ l) (hq : q ∈ l) (hpq : p ≠ q) : line[ℝ,p,q] = l := by
    have h := (Set.Finite.mem_toFinset (four_lines_finite W)).mp hl
    first
    | change l ∈ linesWithPointsFor 4 (W : Set ℝ²) at h
      rw [linesWithPointsFor] at h
      rcases h with ⟨⟨u, _, v, _, _, huv⟩, _⟩
      have hrep : line[ℝ,u,v] = l := by
        first | exact huv | exact huv.symm
      rw [← hrep] at hp hq ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
    | have hr : IsLine l := by
        first | exact h | exact h.1 | exact h.2
      have hdir : (line[ℝ,p,q]).direction = l.direction := by
        rw [direction_affineSpan, vectorSpan_pair]
        exact (eq_span_singleton_of_mem_of_finrank_eq_one hr
          ((l.vsub_right_mem_direction_iff_mem hq p).mpr hp)
          (vsub_ne_zero.mpr hpq)).symm
      exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
        ⟨p, left_mem_affineSpan_pair ℝ p q⟩
        (affineSpan_pair_le_of_mem_of_mem hp hq)
  have orient {u v x : ℝ²} (hu : u ∈ B) (hv : v ∈ B)
      (hx : x ∈ ({u, v} : Finset ℝ²)) :
      x ∈ B ∧ ∃ y ∈ B, line[ℝ,x,y] = line[ℝ,u,v] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨hu, v, hv, rfl⟩
    · exact ⟨hv, u, hu, AffineSubspace.affineSpan_pair_comm⟩
  have exists_code (l : ↥L) : ∃ t : ↥T, Fits l.val t.val := by
    have hl := Finset.mem_filter.mp l.property
    obtain ⟨p, hp, q, hq, hpq, hpl, hql, hoverlap⟩ := hl.2
    obtain ⟨x, hxp, hxq⟩ := Finset.not_disjoint_iff.mp hoverlap
    obtain ⟨hap, hbp, _, hfp⟩ := hprivate p hp
    obtain ⟨haq, hbq, _, hfq⟩ := hprivate q hq
    obtain ⟨hx, y, hy, hxy⟩ := orient hap hbp hxp
    obtain ⟨_, z, hz, hxz⟩ := orient haq hbq hxq
    have hpy : pointsOn line[ℝ,x,y] = {p} := by
      rw [hxy]
      exact hfp
    have hqz : pointsOn line[ℝ,x,z] = {q} := by
      rw [hxz]
      exact hfq
    have ht : (x, y, z) ∈ T :=
      Finset.mk_mem_product hx (Finset.mk_mem_product hy hz)
    exact ⟨⟨(x, y, z), ht⟩, p, q, hpy, hqz, line_eq hl.1 hpl hql hpq⟩
  let code (l : ↥L) : ↥T := Classical.choose (exists_code l)
  have code_fits (l : ↥L) : Fits l.val (code l).val :=
    Classical.choose_spec (exists_code l)
  have code_injective : Function.Injective code := by
    intro l m he
    have hm : Fits m.val (code l).val := by
      rw [he]
      exact code_fits m
    obtain ⟨p, q, hp, hq, hl⟩ := code_fits l
    obtain ⟨p', q', hp', hq', hm'⟩ := hm
    have ep : p = p' := Finset.singleton_inj.mp (hp.symm.trans hp')
    have eq : q = q' := Finset.singleton_inj.mp (hq.symm.trans hq')
    subst p'
    subst q'
    exact Subtype.ext (hl.symm.trans hm')
  calc
    L.card ≤ T.card := Finset.card_le_card_of_injective code_injective
    _ = B.card ^ 3 := by
      simp only [T, Finset.card_product, pow_succ, pow_zero, one_mul, Nat.mul_assoc]
