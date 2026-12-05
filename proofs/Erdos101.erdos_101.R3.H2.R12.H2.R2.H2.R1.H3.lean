import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1
open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1.H3 := by
  classical
  delta H3
  intro T X A u v g U hu hv _ hXT hA hX hXu hXv hg hcoord S Y
  have hUmem (q : ℝ²) : q ∈ U ↔ q ∈ T ∧ q ∉ line[ℝ, u, v] :=
    Finset.mem_filter
  have hXU : X ⊆ U := by
    intro q hq
    exact (hUmem q).mpr ⟨hXT hq, (hX q hq).1⟩
  have hYmem (y : ℝ²) : y ∈ Y ↔ ∃ p ∈ X, g p = y :=
    Finset.mem_image
  have hSmem (y : ℝ²) : y ∈ S ↔ ∃ q ∈ U, g q = y :=
    Finset.mem_image
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hgX : Set.InjOn g (X : Set ℝ²) := by
      intro p hp q hq he
      exact hg (hXU hp) (hXU hq) he
    exact Finset.card_image_of_injOn hgX
  · exact Finset.image_subset_image hXU
  · intro i y hy z hz he
    obtain ⟨p, hp, rfl⟩ := (hYmem y).mp hy
    obtain ⟨q, hq, rfl⟩ := (hYmem z).mp hz
    have hline := (hcoord p (hXU hp) q (hXU hq) i).mp he
    apply congrArg g
    by_cases hi : i = 0
    · exact hXu hp hq (by simpa only [if_pos hi] using hline)
    · exact hXv hp hq (by simpa only [if_neg hi] using hline)
  · intro y hy i
    obtain ⟨p, hp, rfl⟩ := (hYmem y).mp hy
    let c : ℝ² := if i = 0 then u else v
    let L : AffineSubspace ℝ ℝ² := line[ℝ, c, p]
    have hc : c ∈ T ∧ c ∈ line[ℝ, u, v] ∧ L ∈ A := by
      by_cases hi : i = 0
      · simp only [L, c, if_pos hi]
        exact ⟨hu, left_mem_affineSpan_pair ℝ u v, (hX p hp).2.1⟩
      · simp only [L, c, if_neg hi]
        exact ⟨hv, right_mem_affineSpan_pair ℝ u v, (hX p hp).2.2⟩
    have hFour : ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 := by
      have h := hA L hc.2.2
      change _ ∧ ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 at h
      exact h.2
    let R := T.filter (fun q => q ∈ L)
    have hRmem (q : ℝ²) : q ∈ R ↔ q ∈ T ∧ q ∈ L :=
      Finset.mem_filter
    have hRset : (R : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      apply Set.ext
      intro q
      change q ∈ R ↔ q ∈ L ∧ q ∈ T
      exact (hRmem q).trans and_comm
    have hRcard : R.card = 4 := by
      rw [← Set.ncard_coe_finset, hRset, hFour]
    have hcR : c ∈ R := (hRmem c).mpr ⟨hc.1, left_mem_affineSpan_pair ℝ c p⟩
    let D := R.erase c
    have hDcard : D.card = 3 := by
      change (R.erase c).card = 3
      rw [Finset.card_erase_of_mem hcR, hRcard]
    have hDmem (q : ℝ²) : q ∈ D ↔ q ∈ U ∧ line[ℝ, c, q] = L := by
      change q ∈ R.erase c ↔ _
      rw [Finset.mem_erase, hRmem q]
      constructor
      · rintro ⟨hqc, hqT, hqL⟩
        have hline : line[ℝ, c, q] = L :=
          affineSpan_pair_eq_of_right_mem_of_ne hqL hqc
        refine ⟨(hUmem q).mpr ⟨hqT, ?_⟩, hline⟩
        intro hqBase
        have hbase : line[ℝ, c, q] = line[ℝ, u, v] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne hc.2.1 hqBase hqc.symm
        apply (hX p hp).1
        rw [← hbase, hline]
        exact right_mem_affineSpan_pair ℝ c p
      · rintro ⟨hqU, hline⟩
        obtain ⟨hqT, hqBase⟩ := (hUmem q).mp hqU
        refine ⟨fun hqc => hqBase (hqc.symm ▸ hc.2.1), hqT, ?_⟩
        rw [← hline]
        exact right_mem_affineSpan_pair ℝ c q
    have hcoordP (q : ℝ²) (hq : q ∈ U) :
        g q i = g p i ↔ line[ℝ, c, q] = L :=
      hcoord q hq p (hXU hp) i
    have hfiber : S.filter (fun z => z i = g p i) = D.image g := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        obtain ⟨hzS, hzi⟩ := Finset.mem_filter.mp hz
        obtain ⟨q, hq, rfl⟩ := (hSmem z).mp hzS
        exact Finset.mem_image.mpr
          ⟨q, (hDmem q).mpr ⟨hq, (hcoordP q hq).mp hzi⟩, rfl⟩
      · intro hz
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hqU, hline⟩ := (hDmem q).mp hq
        exact Finset.mem_filter.mpr
          ⟨(hSmem (g q)).mpr ⟨q, hqU, rfl⟩, (hcoordP q hqU).mpr hline⟩
    have hgD : Set.InjOn g (D : Set ℝ²) := by
      intro q hq r hr he
      exact hg ((hDmem q).mp hq).1 ((hDmem r).mp hr).1 he
    rw [hfiber, Finset.card_image_of_injOn hgD, hDcard]
