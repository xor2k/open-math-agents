import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1
open EuclideanGeometry
open scoped EuclideanGeometry

lemma erdos101_chart_collinear_of_subset_line {A : Set ℝ²} {a b : ℝ²}
    (h : ∀ p ∈ A, p ∈ line[ℝ, a, b]) : Collinear ℝ A := by
  refine (collinear_iff_exists_forall_eq_smul_vadd A).mpr ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h p hp)
  exact ⟨r, by simpa only [AffineMap.lineMap_apply] using hr.symm⟩

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1.H2
  intro T B u v g U _huv hT hB hOff hGen hInj hInc S E
  unfold NonCollinearFor at hT
  have hUMem {x : ℝ²} : x ∈ U ↔ x ∈ T ∧ x ∉ line[ℝ, u, v] := by
    dsimp only [U]
    exact Finset.mem_filter
  have hUT : U ⊆ T := by
    intro x hx
    exact (hUMem.mp hx).1
  have hBU : B ⊆ U := by
    intro x hx
    exact hUMem.mpr ⟨hB hx, hOff x hx⟩
  have hSCard : S.card = U.card := by
    dsimp only [S]
    exact Finset.card_image_of_injOn hInj
  have hECard : E.card = B.card := by
    dsimp only [E]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact hInj (hBU hx) (hBU hy) hxy
  have hRemoved : (T \ U).card ≤ 4 := by
    by_contra hn
    have hFive : 5 ≤ (T \ U).card := by omega
    obtain ⟨F, hF, hFCard⟩ := Finset.exists_subset_card_eq hFive
    have hFT : (F : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro x hx
      exact (Finset.mem_sdiff.mp (hF hx)).1
    have hFNCard : (F : Set ℝ²).ncard = 5 :=
      (Set.ncard_coe_finset F).trans hFCard
    apply hT (F : Set ℝ²) hFT (Finset.finite_toSet F) hFNCard
    apply erdos101_chart_collinear_of_subset_line (a := u) (b := v)
    intro x hx
    obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp (hF hx)
    by_contra hxOff
    exact hxU (hUMem.mpr ⟨hxT, hxOff⟩)
  refine ⟨?_, ?_, hECard, ?_, ?_, ?_⟩
  · exact hSCard.le.trans (Finset.card_le_card hUT)
  · have hDiff : (T \ U).card = T.card - U.card :=
      Finset.card_sdiff_of_subset hUT
    omega
  · unfold NonCollinearFor
    intro A hAS _hAFinite hACard hCol
    let D : Set ℝ² := {x | x ∈ U ∧ g x ∈ A}
    have hDMem (x : ℝ²) : x ∈ D ↔ x ∈ U ∧ g x ∈ A := Iff.rfl
    have hDU {x : ℝ²} (hx : x ∈ D) : x ∈ U := ((hDMem x).mp hx).1
    have hDA {x : ℝ²} (hx : x ∈ D) : g x ∈ A := ((hDMem x).mp hx).2
    have hDFinite : D.Finite := (Finset.finite_toSet U).subset (fun _ hx => hDU hx)
    have hDInj : Set.InjOn g D := by
      intro x hx y hy hxy
      exact hInj (hDU hx) (hDU hy) hxy
    have hImage : Set.image g D = A := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hDA hp
      · intro hx
        have hxS : x ∈ S := hAS hx
        dsimp only [S] at hxS
        obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hxS
        have hpA : g p ∈ A := by
          rw [hpx]
          exact hx
        exact ⟨p, (hDMem p).mpr ⟨hp, hpA⟩, hpx⟩
    have hDCard : D.ncard = 5 := by
      have hCard : (Set.image g D).ncard = D.ncard := by
        first
        | exact Set.InjOn.ncard_image hDInj
        | exact Set.ncard_image_of_injOn hDInj
      rw [hImage, hACard] at hCard
      exact hCard.symm
    have hOne : 1 < D.ncard := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hDFinite).mp hOne
    have habImage : g a ≠ g b := fun h => hab (hDInj ha hb h)
    apply hT D (fun _ hx => hUT (hDU hx)) hDFinite hDCard
    apply erdos101_chart_collinear_of_subset_line (a := a) (b := b)
    intro x hx
    exact (hInc a (hDU ha) b (hDU hb) x (hDU hx)).mpr
      (hCol.mem_affineSpan_of_mem_of_ne (hDA ha) (hDA hb) (hDA hx) habImage)
  · dsimp only [E, S]
    exact Finset.image_subset_image hBU
  · intro y hy
    dsimp only [S] at hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have memE {x : ℝ²} (hx : x ∈ B) : g x ∈ E := by
      dsimp only [E]
      exact Finset.mem_image_of_mem g hx
    rcases hGen p (hUT hp) with hpB |
      ⟨a, ha, b, hb, e, he, f, hf, hab, hef, hLines, hpab, hpef⟩
    · exact Or.inl (memE hpB)
    · have haU := hBU ha
      have hbU := hBU hb
      have heU := hBU he
      have hfU := hBU hf
      have lineLe {a₁ a₂ b₁ b₂ : ℝ²}
          (ha₁ : a₁ ∈ U) (ha₂ : a₂ ∈ U) (hb₁ : b₁ ∈ U) (hb₂ : b₂ ∈ U)
          (h : line[ℝ, g a₁, g a₂] = line[ℝ, g b₁, g b₂]) :
          line[ℝ, a₁, a₂] ≤ line[ℝ, b₁, b₂] := by
        apply affineSpan_pair_le_of_mem_of_mem
        · apply (hInc b₁ hb₁ b₂ hb₂ a₁ ha₁).mpr
          rw [← h]
          exact left_mem_affineSpan_pair ℝ (g a₁) (g a₂)
        · apply (hInc b₁ hb₁ b₂ hb₂ a₂ ha₂).mpr
          rw [← h]
          exact right_mem_affineSpan_pair ℝ (g a₁) (g a₂)
      right
      refine ⟨g a, memE ha, g b, memE hb, g e, memE he, g f, memE hf,
        ?_, ?_, ?_, (hInc a haU b hbU p hp).mp hpab, (hInc e heU f hfU p hp).mp hpef⟩
      · exact fun h => hab (hInj haU hbU h)
      · exact fun h => hef (hInj heU hfU h)
      · intro h
        exact hLines (le_antisymm
          (lineLe haU hbU heU hfU h)
          (lineLe heU hfU haU hbU h.symm))
