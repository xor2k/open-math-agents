import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
open EuclideanGeometry

lemma erdos101_card_filter_image
    {α β : Type*} [DecidableEq β] {V U : Finset α} {f : α → β}
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (hf : Set.InjOn f (U : Set α))
    (h : ∀ x, x ∈ V ∧ p x ↔ x ∈ U ∧ q (f x)) :
    ((U.image f).filter q).card = (V.filter p).card := by
  have himage : (V.filter p).image f = (U.image f).filter q := by
    apply Finset.ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxU, hxq⟩ := (h x).mp (Finset.mem_filter.mp hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hxU, hxq⟩
    · intro hy
      obtain ⟨hyU, hyq⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hyU
      exact Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ((h x).mpr ⟨hxU, hyq⟩), rfl⟩
  rw [← himage]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact hf ((h x).mp (Finset.mem_filter.mp hx)).1
    ((h y).mp (Finset.mem_filter.mp hy)).1 hxy

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H4 := by
  classical
  unfold H4
  intro T U f P G hUT hf hinc hG hretain hmarked
  have hlines (V : Finset ℝ²) (M : AffineSubspace ℝ ℝ²) :
      M ∈ linesWithPointsFor 4 (V : Set ℝ²) ↔
        (∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ line[ℝ, a, b] = M) ∧
        (V.filter (fun x => x ∈ M)).card = 4 := by
    have hset : (↑(V.filter (fun x => x ∈ M)) : Set ℝ²) =
        (M : Set ℝ²) ∩ (V : Set ℝ²) := by
      apply Set.ext
      intro x
      change x ∈ V.filter (fun y => y ∈ M) ↔ x ∈ M ∧ x ∈ V
      simp only [Finset.mem_filter, and_comm]
    have hcard : ((M : Set ℝ²) ∩ (V : Set ℝ²)).ncard =
        (V.filter (fun x => x ∈ M)).card := by
      rw [← hset, Set.ncard_coe_finset]
    rw [← hcard]
    unfold linesWithPointsFor
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, heq⟩, hc⟩
      exact ⟨⟨a, ha, b, hb, hab, heq⟩, hc⟩
    · rintro ⟨⟨a, ha, b, hb, hab, heq⟩, hc⟩
      exact ⟨⟨a, ha, b, hb, hab, heq⟩, hc⟩
  have hsource (M : ↥G) := (hlines T M.val).mp (hG M.property)
  have hanchors : ∀ M : ↥G, ∃ a b : ℝ²,
      a ∈ U ∧ b ∈ U ∧ a ≠ b ∧ line[ℝ, a, b] = M.val := by
    intro M
    obtain ⟨a, haT, b, hbT, hab, heq⟩ := (hsource M).1
    have haM : a ∈ M.val := by
      rw [← heq]
      exact left_mem_affineSpan_pair ℝ a b
    have hbM : b ∈ M.val := by
      rw [← heq]
      exact right_mem_affineSpan_pair ℝ a b
    exact ⟨a, b, hretain M.val M.property a haT haM,
      hretain M.val M.property b hbT hbM, hab, heq⟩
  choose a b ha hb hab hspan using hanchors
  let imageLine (M : ↥G) : AffineSubspace ℝ ℝ² :=
    line[ℝ, f (a M), f (b M)]
  have hmem (M : ↥G) (x : ℝ²) (hx : x ∈ U) :
      f x ∈ imageLine M ↔ x ∈ M.val := by
    change f x ∈ line[ℝ, f (a M), f (b M)] ↔ x ∈ M.val
    rw [← hspan M]
    exact hinc (a M) (ha M) (b M) (hb M) x hx
  have hlineInj : Function.Injective imageLine := by
    intro M N heq
    have haN : a M ∈ line[ℝ, a N, b N] := by
      rw [hspan N]
      apply (hmem N (a M) (ha M)).mp
      rw [← heq]
      exact left_mem_affineSpan_pair ℝ (f (a M)) (f (b M))
    have hbN : b M ∈ line[ℝ, a N, b N] := by
      rw [hspan N]
      apply (hmem N (b M) (hb M)).mp
      rw [← heq]
      exact right_mem_affineSpan_pair ℝ (f (a M)) (f (b M))
    have heqSpan := affineSpan_pair_eq_of_mem_of_mem_of_ne haN hbN (hab M)
    exact Subtype.ext ((hspan M).symm.trans (heqSpan.trans (hspan N)))
  have htransport (M : ↥G) :
      imageLine M ∈ linesWithPointsFor 4 (↑(U.image f) : Set ℝ²) ∧
        2 ≤ ((U.image f).filter (fun y => y ∈ imageLine M ∧ P y)).card := by
    constructor
    · apply (hlines (U.image f) (imageLine M)).mpr
      refine ⟨⟨f (a M), Finset.mem_image_of_mem f (ha M),
        f (b M), Finset.mem_image_of_mem f (hb M), ?_, rfl⟩, ?_⟩
      · intro heq
        exact hab M (hf (ha M) (hb M) heq)
      · calc
          _ = (T.filter (fun x => x ∈ M.val)).card := by
            refine erdos101_card_filter_image (V := T) (U := U) (f := f)
              (fun x => x ∈ M.val) (fun y => y ∈ imageLine M) hf ?_
            intro x
            constructor
            · rintro ⟨hxT, hxM⟩
              have hxU := hretain M.val M.property x hxT hxM
              exact ⟨hxU, (hmem M x hxU).mpr hxM⟩
            · rintro ⟨hxU, hxM⟩
              exact ⟨hUT hxU, (hmem M x hxU).mp hxM⟩
          _ = 4 := (hsource M).2
    · refine le_trans (hmarked M.val M.property) (le_of_eq ?_)
      symm
      refine erdos101_card_filter_image (V := U) (U := U) (f := f)
        (fun x => x ∈ M.val ∧ P (f x)) (fun y => y ∈ imageLine M ∧ P y) hf ?_
      intro x
      constructor
      · rintro ⟨hxU, hxM, hxP⟩
        exact ⟨hxU, (hmem M x hxU).mpr hxM, hxP⟩
      · rintro ⟨hxU, hxM, hxP⟩
        exact ⟨hxU, (hmem M x hxU).mp hxM, hxP⟩
  let e : ↥G ↪ AffineSubspace ℝ ℝ² := ⟨imageLine, hlineInj⟩
  refine ⟨G.attach.map e, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_attach]
  · intro N hN
    change N ∈ G.attach.map e at hN
    obtain ⟨M, _, rfl⟩ := Finset.mem_map.mp hN
    exact (htransport M).1
  · intro N hN
    obtain ⟨M, _, rfl⟩ := Finset.mem_map.mp hN
    exact (htransport M).2
