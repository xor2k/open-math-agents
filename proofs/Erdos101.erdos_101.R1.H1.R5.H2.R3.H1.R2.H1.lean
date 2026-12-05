import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2
import Mathlib

open OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2
open EuclideanGeometry
open scoped Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2.H1 := by
  classical
  intro τ hτ S T hTS _hNC hT hInc
  let lineTrace (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
    S.filter fun p => p ∈ L
  have hTrace {p : ℝ²} {L : AffineSubspace ℝ ℝ²} :
      p ∈ lineTrace L ↔ p ∈ S ∧ p ∈ L := by
    exact Finset.mem_filter
  have hLine {L : AffineSubspace ℝ ℝ²}
      (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
      (lineTrace L).card = 4 ∧ ∃ a b : ℝ², L = affineSpan ℝ {a, b} := by
    unfold linesWithPointsFor at hL
    obtain ⟨hspan, hcard⟩ := hL
    constructor
    · have hcoe : (lineTrace L : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
        apply Set.ext
        intro p
        change p ∈ lineTrace L ↔ p ∈ L ∧ p ∈ S
        exact hTrace.trans and_comm
      rw [← Set.ncard_coe_finset (lineTrace L), hcoe]
      exact hcard
    · obtain ⟨a, _, b, _, _, hab⟩ := hspan
      exact ⟨a, b, hab.symm⟩
  have hSpan {L : AffineSubspace ℝ ℝ²}
      (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
      {p q : ℝ²} (hp : p ∈ lineTrace L) (hq : q ∈ lineTrace L) (hpq : p ≠ q) :
      affineSpan ℝ ({p, q} : Set ℝ²) = L := by
    obtain ⟨a, b, h⟩ := (hLine hL).2
    have hpL := (hTrace.mp hp).2
    have hqL := (hTrace.mp hq).2
    rw [h] at hpL hqL ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
  let E : Finset (Finset ℝ²) := S.powerset.filter fun e =>
    (e ∩ T).Nonempty ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), e = lineTrace L
  have hE {e : Finset ℝ²} : e ∈ E ↔ e ⊆ S ∧ (e ∩ T).Nonempty ∧
      ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), e = lineTrace L := by
    simp only [E, Finset.mem_filter, Finset.mem_powerset]
  have hEdges : ∀ e ∈ E, e ⊆ S ∧ e.card = 4 ∧ (e ∩ T).Nonempty := by
    intro e he
    obtain ⟨hs, hm, L, hL, rfl⟩ := hE.mp he
    exact ⟨hs, (hLine hL).1, hm⟩
  let r : ℝ² → Finset ℝ² → Prop := fun p e => p ∈ e
  have hDegree : ∀ p ∈ T, τ * (S.card : ℝ) ≤ ((E.bipartiteAbove r p).card : ℝ) := by
    intro p hp
    obtain ⟨Ls, hLs, hLines⟩ := hInc p hp
    have hle : Ls.card ≤ (E.bipartiteAbove r p).card := by
      apply Finset.card_le_card_of_injOn lineTrace
      · intro L hL
        obtain ⟨hpL, hRich⟩ := hLines L hL
        have hpTrace : p ∈ lineTrace L := hTrace.mpr ⟨hTS hp, hpL⟩
        have he : lineTrace L ∈ E :=
          hE.mpr ⟨fun _ h => (hTrace.mp h).1,
            ⟨p, Finset.mem_inter.mpr ⟨hpTrace, hp⟩⟩, L, hRich, rfl⟩
        change lineTrace L ∈ E.bipartiteAbove r p
        exact (Finset.mem_bipartiteAbove r).mpr ⟨he, hpTrace⟩
      · intro L hL M hM hLM
        have hRichL := (hLines L hL).2
        have hRichM := (hLines M hM).2
        have htwo : 1 < (lineTrace L).card := by
          rw [(hLine hRichL).1]
          norm_num
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
        have haM : a ∈ lineTrace M := by simpa only [← hLM] using ha
        have hbM : b ∈ lineTrace M := by simpa only [← hLM] using hb
        exact (hSpan hRichL ha hb hab).symm.trans (hSpan hRichM haM hbM hab)
    exact hLs.trans (by exact_mod_cast hle)
  have hCapacity : ∀ e ∈ E, ((T.bipartiteBelow r e).card : ℝ) ≤ 4 := by
    intro e he
    have hsub : T.bipartiteBelow r e ⊆ e := by
      intro p hp
      exact ((Finset.mem_bipartiteBelow r).mp hp).2
    have hle := Finset.card_le_card hsub
    rw [(hEdges e he).2.1] at hle
    exact_mod_cast hle
  have hCount : (T.card : ℝ) * (τ * S.card) ≤ (E.card : ℝ) * 4 := by
    simpa only [nsmul_eq_mul] using
      (Finset.card_nsmul_le_card_nsmul (R := ℝ) r (s := T) (t := E) hDegree hCapacity)
  have hMass : (τ * (S.card : ℝ)) * (τ * S.card) ≤ (E.card : ℝ) * 4 :=
    (mul_le_mul_of_nonneg_right hT (by positivity)).trans hCount
  have hBound : (τ ^ 2 / 4) * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    calc
      (τ ^ 2 / 4) * (S.card : ℝ) ^ 2 =
          ((τ * S.card) * (τ * S.card)) / 4 := by ring
      _ ≤ (E.card : ℝ) := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr hMass
  refine ⟨E, ?_, hEdges, ?_, ?_⟩
  · simpa only [Nat.cast_pow] using hBound
  · intro e he f hf hne
    obtain ⟨_, _, L, hL, rfl⟩ := hE.mp he
    obtain ⟨_, _, M, hM, rfl⟩ := hE.mp hf
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hpq
    obtain ⟨hpL, hpM⟩ := Finset.mem_inter.mp hp
    obtain ⟨hqL, hqM⟩ := Finset.mem_inter.mp hq
    have hLM := (hSpan hL hpL hqL hpq).symm.trans (hSpan hM hpM hqM hpq)
    exact hne (congrArg lineTrace hLM)
  · intro e he
    obtain ⟨_, _, L, hL, rfl⟩ := hE.mp he
    obtain ⟨a, b, rfl⟩ := (hLine hL).2
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, ?_⟩
    intro p hp
    change p ∈ lineTrace (affineSpan ℝ ({a, b} : Set ℝ²)) at hp
    have hpL := (hTrace.mp hp).2
    rw [← vsub_vadd p a, vadd_left_mem_affineSpan_pair] at hpL
    obtain ⟨c, hc⟩ := hpL
    exact ⟨c, by rw [hc, vsub_vadd]⟩
