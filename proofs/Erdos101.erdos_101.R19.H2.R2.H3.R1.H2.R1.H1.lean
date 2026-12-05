import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1
open EuclideanGeometry
open scoped BigOperators

namespace Erdos101Deletion

lemma card_on_rich_line (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    [DecidablePred (fun x : ℝ² => x ∈ L)]
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun x => x ∈ L)).card = 4 := by
  have heq : (↑(S.filter (fun x => x ∈ L)) : Set ℝ²) =
      (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    apply Set.ext
    intro x
    change x ∈ S.filter (fun y => y ∈ L) ↔ x ∈ L ∧ x ∈ S
    rw [Finset.mem_filter, and_comm]
  unfold linesWithPointsFor at h
  rw [← Set.ncard_coe_finset, heq]
  exact h.2

lemma rich_line_survives (S T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hTS : T ⊆ S)
    (hkeep : ∀ x ∈ S, x ∈ L → x ∈ T) :
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  have heq : (L : Set ℝ²) ∩ (T : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    apply Set.ext
    intro x
    change (x ∈ L ∧ x ∈ T) ↔ (x ∈ L ∧ x ∈ S)
    exact ⟨fun hx => ⟨hx.1, hTS hx.2⟩, fun hx => ⟨hx.1, hkeep x hx.2 hx.1⟩⟩
  unfold linesWithPointsFor at h ⊢
  rcases h with ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩
  refine ⟨⟨a, hkeep a ha (left_mem_affineSpan_pair ℝ a b),
    b, hkeep b hb (right_mem_affineSpan_pair ℝ a b), hab, rfl⟩, ?_⟩
  rw [heq]
  exact hcard

end Erdos101Deletion

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1.H1 := by
  classical
  unfold H1
  intro S D Q p _ _ hpD hQS hQ U
  have hUS : U ⊆ S := Finset.sdiff_subset
  let sites (c d : ℝ²) : Finset ℝ² :=
    if line[ℝ, c, d] ∈ linesWithPointsFor 4 (S : Set ℝ²) then
      S.filter (fun x => x ∈ line[ℝ, c, d])
    else ∅
  let bad (c : ℝ²) : Finset ℝ² := D.biUnion (sites c)
  have hbadCard (c : ℝ²) : (bad c).card ≤ 4 * D.card := by
    have hsites : ∀ d ∈ D, (sites c d).card ≤ 4 := by
      intro d _
      by_cases hr : line[ℝ, c, d] ∈ linesWithPointsFor 4 (S : Set ℝ²)
      · simpa only [sites, if_pos hr] using
          (Erdos101Deletion.card_on_rich_line S line[ℝ, c, d] hr).le
      · simp [sites, hr]
    calc
      (bad c).card ≤ ∑ d ∈ D, (sites c d).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D, (4 : ℕ) := Finset.sum_le_sum hsites
      _ = 4 * D.card := by simp [nsmul_eq_mul, Nat.mul_comm]
  have hkeep (c y : ℝ²) (hcD : c ∉ D) (hyS : y ∈ S)
      (hr : line[ℝ, c, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))
      (hybad : y ∉ bad c) :
      ∀ x ∈ S, x ∈ line[ℝ, c, y] → x ∈ U := by
    intro x hxS hxL
    apply Finset.mem_sdiff.mpr
    refine ⟨hxS, ?_⟩
    intro hxD
    have hxc : x ≠ c := fun he => hcD (he ▸ hxD)
    have hline : line[ℝ, c, x] = line[ℝ, c, y] :=
      affineSpan_pair_eq_of_right_mem_of_ne hxL hxc
    apply hybad
    change y ∈ D.biUnion (sites c)
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hxD, ?_⟩
    dsimp only [sites]
    rw [hline, if_pos hr]
    exact Finset.mem_filter.mpr ⟨hyS, right_mem_affineSpan_pair ℝ c y⟩
  let V := Q \ bad p
  have hVQ : V ⊆ Q := Finset.sdiff_subset
  have hV (z : ℝ²) (hz : z ∈ V) :
      z ∈ U ∧ line[ℝ, p, z] ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
    obtain ⟨hzQ, hzbad⟩ := Finset.mem_sdiff.mp hz
    have hzS := hQS hzQ
    have hr := hQ z hzQ
    have hk := hkeep p z hpD hzS hr hzbad
    exact ⟨hk z hzS (right_mem_affineSpan_pair ℝ p z),
      Erdos101Deletion.rich_line_survives S U line[ℝ, p, z] hr hUS hk⟩
  refine ⟨V, hVQ, ?_, ?_, ?_⟩
  · intro z hz
    exact (hV z hz).1
  · have h : Q.card ≤ V.card + (bad p).card :=
      Finset.card_le_card_sdiff_add_card
    have hp := hbadCard p
    omega
  · intro z hz
    obtain ⟨hzU, hzp⟩ := hV z hz
    refine ⟨hzp, ?_⟩
    have hzD : z ∉ D := (Finset.mem_sdiff.mp hzU).2
    let test (T : Finset ℝ²) : Finset ℝ² :=
      T.filter (fun y => line[ℝ, p, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        line[ℝ, y, z] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    change (test S).card ≤ (test U).card + 9 * D.card
    have hsub : test S ⊆ test U ∪ (bad p ∪ bad z) := by
      intro y hy
      obtain ⟨hyS, hyp, hyz⟩ := Finset.mem_filter.mp hy
      by_cases hypbad : y ∈ bad p
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hypbad)))
      by_cases hyzbad : y ∈ bad z
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hyzbad)))
      have hpkeep := hkeep p y hpD hyS hyp hypbad
      have hyU := hpkeep y hyS (right_mem_affineSpan_pair ℝ p y)
      have hypU := Erdos101Deletion.rich_line_survives S U line[ℝ, p, y] hyp hUS hpkeep
      have hswap : line[ℝ, y, z] = line[ℝ, z, y] := by
        rw [Set.pair_comm]
      have hzy : line[ℝ, z, y] ∈ linesWithPointsFor 4 (S : Set ℝ²) := hswap ▸ hyz
      have hzkeep := hkeep z y hzD hyS hzy hyzbad
      have hzyU := Erdos101Deletion.rich_line_survives S U line[ℝ, z, y] hzy hUS hzkeep
      have hyzU : line[ℝ, y, z] ∈ linesWithPointsFor 4 (U : Set ℝ²) := hswap.symm ▸ hzyU
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨hyU, hypU, hyzU⟩
    calc
      (test S).card ≤ (test U ∪ (bad p ∪ bad z)).card := Finset.card_le_card hsub
      _ ≤ (test U).card + (bad p ∪ bad z).card := Finset.card_union_le _ _
      _ ≤ (test U).card + 9 * D.card := by
        have h := Finset.card_union_le (bad p) (bad z)
        have hp := hbadCard p
        have hz' := hbadCard z
        omega
