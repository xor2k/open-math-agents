import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
open EuclideanGeometry

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H3 := by
  classical
  unfold H3
  intro T L r f i U S hT hrT hrL _hL hf hcoord
  let N (x : ℝ²) := T.filter (fun y => y ∈ line[ℝ,r,x])
  have memU (y : ℝ²) : y ∈ U ↔ y ∈ T ∧ y ∉ L := Finset.mem_filter
  have memS (y : ℝ²) : y ∈ S ↔ ∃ z ∈ U, f z = y := Finset.mem_image
  have memN (x y : ℝ²) : y ∈ N x ↔ y ∈ T ∧ y ∈ line[ℝ,r,x] :=
    Finset.mem_filter
  have hcap (x : ℝ²) : (N x).card ≤ 4 := by
    by_contra hn
    obtain ⟨A, hAN, hA⟩ :=
      Finset.exists_subset_card_eq (s := N x) (n := 5) (by omega)
    have hAT : (A : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro y hy
      exact ((memN x y).mp (hAN hy)).1
    have hcol : Collinear ℝ (A : Set ℝ²) := by
      apply (collinear_iff_exists_forall_eq_smul_vadd _).2
      refine ⟨r, x -ᵥ r, ?_⟩
      intro y hy
      have hyline := ((memN x y).mp (hAN hy)).2
      rw [← vsub_vadd y r, vadd_left_mem_affineSpan_pair] at hyline
      obtain ⟨c, hc⟩ := hyline
      exact ⟨c, by rw [hc, vsub_vadd]⟩
    exact hT (A : Set ℝ²) hAT A.finite_toSet
      ((Set.ncard_coe_finset A).trans hA) hcol
  have hbalance (x : ℝ²) (hx : x ∈ U) :
      (S.filter (fun y => y.ofLp i = (f x).ofLp i)).card + 1 = (N x).card := by
    have hrN : r ∈ N x := (memN x r).mpr ⟨hrT, left_mem_affineSpan_pair ℝ r x⟩
    have hxL := ((memU x).mp hx).2
    have memErase (y : ℝ²) :
        y ∈ (N x).erase r ↔ y ∈ U ∧ y ∈ line[ℝ,r,x] := by
      constructor
      · intro hy
        obtain ⟨hyr, hyN⟩ := Finset.mem_erase.mp hy
        obtain ⟨hyT, hyline⟩ := (memN x y).mp hyN
        have hyL : y ∉ L := by
          intro hyL
          have he : line[ℝ,r,y] = line[ℝ,r,x] :=
            affineSpan_pair_eq_of_right_mem_of_ne hyline hyr
          have hle : line[ℝ,r,x] ≤ L := by
            rw [← he]
            exact affineSpan_pair_le_of_mem_of_mem hrL hyL
          exact hxL ((AffineSubspace.le_def' _ _).mp hle x
            (right_mem_affineSpan_pair ℝ r x))
        exact ⟨(memU y).mpr ⟨hyT, hyL⟩, hyline⟩
      · rintro ⟨hyU, hyline⟩
        obtain ⟨hyT, hyL⟩ := (memU y).mp hyU
        have hyr : y ≠ r := by
          intro he
          exact hyL (he.symm ▸ hrL)
        exact Finset.mem_erase.mpr ⟨hyr, (memN x y).mpr ⟨hyT, hyline⟩⟩
    have himage : S.filter (fun y => y.ofLp i = (f x).ofLp i) =
        ((N x).erase r).image f := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        obtain ⟨hyS, hiy⟩ := Finset.mem_filter.mp hy
        obtain ⟨z, hz, rfl⟩ := (memS y).mp hyS
        exact Finset.mem_image.mpr
          ⟨z, (memErase z).mpr ⟨hz, (hcoord x hx z hz).mp hiy⟩, rfl⟩
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hzU, hzline⟩ := (memErase z).mp hz
        exact Finset.mem_filter.mpr
          ⟨(memS (f z)).mpr ⟨z, hzU, rfl⟩, (hcoord x hx z hzU).mpr hzline⟩
    have hinj : Set.InjOn f ((N x).erase r : Set ℝ²) := by
      intro y hy z hz he
      exact hf ((memErase y).mp hy).1 ((memErase z).mp hz).1 he
    rw [himage, Finset.card_image_of_injOn hinj]
    exact Finset.card_erase_add_one hrN
  constructor
  · intro t
    by_cases hn : (S.filter (fun y => y.ofLp i = t)).Nonempty
    · obtain ⟨y, hy⟩ := hn
      obtain ⟨hyS, hit⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := (memS y).mp hyS
      subst t
      have hb := hbalance x hx
      have hc := hcap x
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
      omega
  · intro x hx hline
    have hfour : ((↑(line[ℝ,r,x]) : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 :=
      hline.2
    have hset : (N x : Set ℝ²) = (↑(line[ℝ,r,x]) : Set ℝ²) ∩ (T : Set ℝ²) := by
      apply Set.ext
      intro y
      change y ∈ N x ↔ y ∈ line[ℝ,r,x] ∧ y ∈ T
      exact (memN x y).trans and_comm
    rw [← hset, Set.ncard_coe_finset] at hfour
    have hb := hbalance x hx
    omega
