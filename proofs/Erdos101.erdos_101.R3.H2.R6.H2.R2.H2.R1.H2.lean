import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
open EuclideanGeometry Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H2 := by
  classical
  unfold H2
  intro U B f hB hinj hinc hcap hanchors
  dsimp only
  constructor
  · intro T hT _hTfin hTcard hTcol
    let V : Set ℝ² := {x | x ∈ U ∧ f x ∈ T}
    have hVU : V ⊆ (U : Set ℝ²) := fun _ hx => hx.1
    have hVfin : V.Finite := U.finite_toSet.subset hVU
    have himage : f '' V = T := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      · intro y hy
        have hyU : y ∈ U.image f := hT hy
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hyU
        exact ⟨x, ⟨hx, hxy.symm ▸ hy⟩, hxy⟩
    have hVinj : Set.InjOn f V := fun _ hx _ hy hxy =>
      hinj (hVU hx) (hVU hy) hxy
    have hVcard : V.ncard = 5 := by
      calc
        V.ncard = (f '' V).ncard := hVinj.ncard_image.symm
        _ = T.ncard := congrArg Set.ncard himage
        _ = 5 := hTcard
    have htwo : 1 < V.ncard := by rw [hVcard]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hVfin).mp htwo
    have hfab : f a ≠ f b := fun heq => hab (hVinj ha hb heq)
    apply hcap V hVU hVfin hVcard
    rw [collinear_iff_of_mem ha]
    refine ⟨b -ᵥ a, ?_⟩
    intro x hx
    have hxline : x ∈ line[ℝ, a, b] :=
      (hinc a ha.1 b hb.1 x hx.1).mp
        (hTcol.mem_affineSpan_of_mem_of_ne ha.2 hb.2 hx.2 hfab)
    rw [← vsub_vadd x a, vadd_left_mem_affineSpan_pair] at hxline
    obtain ⟨t, ht⟩ := hxline
    exact ⟨t, by rw [ht, vsub_vadd]⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rcases hanchors x hx with hxB | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hlines, hxab, hxcd⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨x, hxB, rfl⟩)
    · have haU : a ∈ U := hB ha
      have hbU : b ∈ U := hB hb
      have hcU : c ∈ U := hB hc
      have hdU : d ∈ U := hB hd
      right
      refine ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        f b, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
        f c, Finset.mem_image.mpr ⟨c, hc, rfl⟩,
        f d, Finset.mem_image.mpr ⟨d, hd, rfl⟩,
        fun heq => hab (hinj haU hbU heq),
        fun heq => hcd (hinj hcU hdU heq), ?_,
        (hinc a haU b hbU x hx).mpr hxab, (hinc c hcU d hdU x hx).mpr hxcd⟩
      intro heq
      apply hlines
      apply affineSpan_pair_eq_of_mem_of_mem_of_ne _ _ hab
      · apply (hinc c hcU d hdU a haU).mp
        rw [← heq]
        exact left_mem_affineSpan_pair ℝ (f a) (f b)
      · apply (hinc c hcU d hdU b hbU).mp
        rw [← heq]
        exact right_mem_affineSpan_pair ℝ (f a) (f b)
