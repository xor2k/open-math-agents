import OMAStatements.S_mo_393133

open OMA.S_mo_393133
open Metric

namespace OMA.SnowflakeProof

lemma ciSup_eq_at_maximum {ι : Type*} (f : ι → ℝ) (i : ι)
    (hi : ∀ j, f j ≤ f i) : (⨆ j, f j) = f i := by
  letI : Nonempty ι := ⟨i⟩
  have hb : BddAbove (Set.range f) := by
    refine ⟨f i, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hi j
  apply le_antisymm
  · exact ciSup_le hi
  · exact le_ciSup hb i

lemma infDist_rpow_eq_ciInf {X : Type*} [MetricSpace X] {S : Set X}
    {α : ℝ} (hα : 0 ≤ α) (hS : IsCompact S) (hne : S.Nonempty) (x : X) :
    infDist x S ^ α = ⨅ y : S, dist (y : X) x ^ α := by
  obtain ⟨y, hy, heq⟩ := hS.exists_infDist_eq_dist hne x
  letI : Nonempty S := ⟨⟨y, hy⟩⟩
  have hlower (z : S) : infDist x S ^ α ≤ dist (z : X) x ^ α := by
    rw [dist_comm (z : X) x]
    exact Real.rpow_le_rpow infDist_nonneg (infDist_le_dist_of_mem z.property) hα
  have hb : BddBelow (Set.range (fun z : S => dist (z : X) x ^ α)) := by
    refine ⟨infDist x S ^ α, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hlower z
  apply le_antisymm
  · exact le_ciInf hlower
  · calc
      (⨅ z : S, dist (z : X) x ^ α) ≤ dist y x ^ α := ciInf_le hb ⟨y, hy⟩
      _ = infDist x S ^ α := by rw [dist_comm y x, ← heq]

end OMA.SnowflakeProof

open OMA.SnowflakeProof

theorem OMA.solution : type_of% @OMA.S_mo_393133.main := by
  intro X _ _ α hα A B hAclosed hBclosed hA hB
  have hAc : IsCompact A := hAclosed.isCompact
  have hBc : IsCompact B := hBclosed.isCompact
  constructor
  · obtain ⟨a, ha, _, hmaxA⟩ :=
      hAc.exists_sSup_image_eq_and_ge hA (continuous_infDist_pt B).continuousOn
    obtain ⟨b, hb, _, hmaxB⟩ :=
      hBc.exists_sSup_image_eq_and_ge hB (continuous_infDist_pt A).continuousOn
    have hfinAB : hausdorffEDist A B ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAc.isBounded hBc.isBounded
    have hfinBA : hausdorffEDist B A ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hB hA hBc.isBounded hAc.isBounded
    have hHaus : max (infDist b A) (infDist a B) = hausdorffDist A B := by
      apply le_antisymm
      · refine max_le ?_ (infDist_le_hausdorffDist_of_mem ha hfinAB)
        rw [hausdorffDist_comm]
        exact infDist_le_hausdorffDist_of_mem hb hfinBA
      · have hnonneg : 0 ≤ max (infDist b A) (infDist a B) :=
          le_trans infDist_nonneg (le_max_left _ _)
        refine hausdorffDist_le_of_infDist hnonneg ?_ ?_
        · intro x hx
          exact (hmaxA x hx).trans (le_max_right _ _)
        · intro x hx
          exact (hmaxB x hx).trans (le_max_left _ _)
    have hSupA : (⨆ x : A, infDist (x : X) B ^ α) = infDist a B ^ α :=
      ciSup_eq_at_maximum (fun x : A => infDist (x : X) B ^ α) ⟨a, ha⟩
        (fun x => Real.rpow_le_rpow infDist_nonneg (hmaxA (x : X) x.property) hα.le)
    have hSupB : (⨆ x : B, infDist (x : X) A ^ α) = infDist b A ^ α :=
      ciSup_eq_at_maximum (fun x : B => infDist (x : X) A ^ α) ⟨b, hb⟩
        (fun x => Real.rpow_le_rpow infDist_nonneg (hmaxB (x : X) x.property) hα.le)
    unfold snowD
    rw [hSupB, hSupA, ← hHaus]
    rcases le_total (infDist b A) (infDist a B) with h | h
    · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow infDist_nonneg h hα.le)]
    · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow infDist_nonneg h hα.le)]
  · unfold snowD snowflakeHausdorff
    simp only [infDist_rpow_eq_ciInf hα.le hAc hA, infDist_rpow_eq_ciInf hα.le hBc hB]
