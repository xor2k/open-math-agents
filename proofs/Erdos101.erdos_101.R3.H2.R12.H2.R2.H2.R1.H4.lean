import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1
open EuclideanGeometry

lemma erdos101_h4_line_ncard (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    [DecidablePred (fun p : ℝ² => p ∈ L)] :
    ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = (T.filter (fun p => p ∈ L)).card := by
  have heq : (L : Set ℝ²) ∩ (T : Set ℝ²) =
      (T.filter (fun p => p ∈ L) : Set ℝ²) := by
    apply Set.ext
    intro x
    change (x ∈ L ∧ x ∈ T) ↔ x ∈ T.filter (fun p => p ∈ L)
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [heq, Set.ncard_coe_finset]

lemma erdos101_h4_collinear_line (u v : ℝ²) :
    Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  unfold Collinear
  rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
  exact collinear_pair ℝ u v

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1.H4 := by
  classical
  delta H4
  intro T A u v g U _huv hnc hA hg hcol S
  let D := T.filter (fun q => q ∈ line[ℝ, u, v])
  have hD : D.card ≤ 4 := by
    by_contra h
    obtain ⟨C, hCD, hC⟩ :=
      Finset.exists_subset_card_eq (s := D) (n := 5) (by omega)
    have hCT : (C : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro q hq
      exact (Finset.mem_filter.mp (hCD hq)).1
    have hCL : (C : Set ℝ²) ⊆ (line[ℝ, u, v] : Set ℝ²) := by
      intro q hq
      exact (Finset.mem_filter.mp (hCD hq)).2
    exact hnc (C : Set ℝ²) hCT C.finite_toSet
      ((Set.ncard_coe_finset C).trans hC)
      (Collinear.subset hCL (erdos101_h4_collinear_line u v))

  have hdata : ∀ L ∈ A,
      (∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ line[ℝ, a, b] = L) ∧
        (T.filter (fun q => q ∈ L)).card = 4 := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, he⟩, hc⟩ := hA L hL
    exact ⟨⟨a, ha, b, hb, hab, he⟩, (erdos101_h4_line_ncard T L).symm.trans hc⟩
  have hline : ∀ L ∈ A, ∀ {p q : ℝ²}, p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hpq
    obtain ⟨a, _, b, _, _, he⟩ := (hdata L hL).1
    rw [← he] at hp hq ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

  let G := A.filter (fun L => ¬ ∃ d ∈ D, d ∈ L)
  have hsurvive : ∀ L ∈ G, ∀ q ∈ T, q ∈ L → q ∈ U := by
    intro L hL q hq hqL
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    intro hqD
    exact (Finset.mem_filter.mp hL).2 ⟨q, Finset.mem_filter.mpr ⟨hq, hqD⟩, hqL⟩
  have hGpair : ∀ L ∈ G, ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ line[ℝ, a, b] = L := by
    intro L hL
    obtain ⟨a, ha, b, hb, hab, he⟩ := (hdata L (Finset.mem_filter.mp hL).1).1
    refine ⟨a, hsurvive L hL a ha ?_, b, hsurvive L hL b hb ?_, hab, he⟩
    · rw [← he]
      exact left_mem_affineSpan_pair ℝ a b
    · rw [← he]
      exact right_mem_affineSpan_pair ℝ a b
  have hGcard : ∀ L ∈ G, (U.filter (fun q => q ∈ L)).card = 4 := by
    intro L hL
    have hfilters : U.filter (fun q => q ∈ L) = T.filter (fun q => q ∈ L) := by
      apply Finset.ext
      intro q
      constructor
      · intro hq
        obtain ⟨hqU, hqL⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqU).1, hqL⟩
      · intro hq
        obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hsurvive L hL q hqT hqL, hqL⟩
    rw [hfilters]
    exact (hdata L (Finset.mem_filter.mp hL).1).2

  let M : AffineSubspace ℝ ℝ² → AffineSubspace ℝ ℝ² :=
    fun L => affineSpan ℝ (g '' ((L : Set ℝ²) ∩ (U : Set ℝ²)))
  have hmem : ∀ {L : AffineSubspace ℝ ℝ²} {q : ℝ²}, q ∈ U → q ∈ L → g q ∈ M L := by
    intro L q hq hqL
    change g q ∈ affineSpan ℝ (g '' ((L : Set ℝ²) ∩ (U : Set ℝ²)))
    exact mem_affineSpan ℝ ⟨q, ⟨hqL, hq⟩, rfl⟩
  have hMline : ∀ {a b : ℝ²}, a ∈ U → b ∈ U →
      M (line[ℝ, a, b]) = line[ℝ, g a, g b] := by
    intro a b ha hb
    apply le_antisymm
    · refine affineSpan_le.mpr ?_
      rintro _ ⟨q, ⟨hqL, hqU⟩, rfl⟩
      exact (hcol a ha b hb q hqU).mp hqL
    · exact affineSpan_pair_le_of_mem_of_mem
        (hmem ha (left_mem_affineSpan_pair ℝ a b))
        (hmem hb (right_mem_affineSpan_pair ℝ a b))
  have hchart : ∀ L ∈ G, ∀ q ∈ U, q ∈ L ↔ g q ∈ M L := by
    intro L hL q hq
    obtain ⟨a, ha, b, hb, _, he⟩ := hGpair L hL
    rw [← he, hMline ha hb]
    exact hcol a ha b hb q hq
  have hMinj : Set.InjOn M (G : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL K hK he
    obtain ⟨a, ha, b, hb, hab, habL⟩ := hGpair L hL
    have haL : a ∈ L := by
      rw [← habL]
      exact left_mem_affineSpan_pair ℝ a b
    have hbL : b ∈ L := by
      rw [← habL]
      exact right_mem_affineSpan_pair ℝ a b
    have haK : a ∈ K := (hchart K hK a ha).mpr (by
      rw [← he]
      exact hmem ha haL)
    have hbK : b ∈ K := (hchart K hK b hb).mpr (by
      rw [← he]
      exact hmem hb hbL)
    exact habL.symm.trans (hline K (Finset.mem_filter.mp hK).1 haK hbK hab)

  let F := G.image M
  refine ⟨F, ?_, ?_⟩
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨a, ha, b, hb, hab, he⟩ := hGpair L hL
    have heM : line[ℝ, g a, g b] = M L := by
      rw [← he, hMline ha hb]
    have hga : g a ∈ S := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hgb : g b ∈ S := Finset.mem_image.mpr ⟨b, hb, rfl⟩
    have hgab : g a ≠ g b := fun h => hab (hg ha hb h)
    refine ⟨⟨g a, hga, g b, hgb, hgab, heM⟩, ?_⟩
    have himage : (U.filter (fun q => q ∈ L)).image g = S.filter (fun q => q ∈ M L) := by
      apply Finset.ext
      intro q
      constructor
      · intro hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hxU, hxL⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxU, rfl⟩, hmem hxU hxL⟩
      · intro hq
        obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hq
        obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hqS
        exact Finset.mem_image_of_mem g
          (Finset.mem_filter.mpr ⟨hxU, (hchart L hL x hxU).mpr hqL⟩)
    have hinj : Set.InjOn g (U.filter (fun q => q ∈ L) : Set ℝ²) := by
      intro x hx y hy hxy
      exact hg (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    calc
      ((M L : Set ℝ²) ∩ (S : Set ℝ²)).ncard =
          (S.filter (fun q => q ∈ M L)).card := erdos101_h4_line_ncard S (M L)
      _ = ((U.filter (fun q => q ∈ L)).image g).card := congrArg Finset.card himage.symm
      _ = (U.filter (fun q => q ∈ L)).card := Finset.card_image_of_injOn hinj
      _ = 4 := hGcard L hL
  · intro p hp
    let I := A.filter (fun L => p ∈ L)
    let J := I.filter (fun L => L ∈ G)
    let B := I.filter (fun L => L ∉ G)
    have hpartition : J.card + B.card = I.card :=
      Finset.card_filter_add_card_filter_not (s := I) (fun L => L ∈ G)
    have hJ : J.card ≤ (F.filter (fun L => g p ∈ L)).card := by
      refine Finset.card_le_card_of_injOn M ?_ ?_
      · intro L hL
        change L ∈ J at hL
        change M L ∈ F.filter (fun K => g p ∈ K)
        obtain ⟨hLI, hLG⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem M hLG, hmem hp (Finset.mem_filter.mp hLI).2⟩
      · intro L hL K hK he
        change L ∈ J at hL
        change K ∈ J at hK
        exact hMinj (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hK).2 he
    let through : ℝ² → AffineSubspace ℝ ℝ² := fun d => line[ℝ, p, d]
    have hB : B ⊆ D.image through := by
      intro L hL
      obtain ⟨hLI, hLG⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hLI
      have hmeet : ∃ d ∈ D, d ∈ L := by
        by_contra h
        exact hLG (Finset.mem_filter.mpr ⟨hLA, h⟩)
      obtain ⟨d, hd, hdL⟩ := hmeet
      have hpd : p ≠ d := by
        intro he
        have hdline : d ∈ line[ℝ, u, v] := (Finset.mem_filter.mp hd).2
        exact (Finset.mem_filter.mp hp).2 (he.symm ▸ hdline)
      exact Finset.mem_image.mpr ⟨d, hd, hline L hLA hpL hdL hpd⟩
    have hBcard : B.card ≤ D.card :=
      (Finset.card_le_card hB).trans Finset.card_image_le
    change I.card ≤ (F.filter (fun L => g p ∈ L)).card + 4
    rw [← hpartition]
    exact Nat.add_le_add hJ (hBcard.trans hD)
