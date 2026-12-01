import OMAStatements.S_mo_177223
import Mathlib

namespace OMA.P177223

open OMA.S_mo_177223

lemma lsc_var {K 𝕜 : Type} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜] (U : Set K) :
    LowerSemicontinuous (fun L : Ball K 𝕜 => openVariation L U) := by
  unfold openVariation
  apply lowerSemicontinuous_ciSup
  · intro L
    refine ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    have h1 : RCLike.re (L.val g.val) ≤ ‖L.val g.val‖ := RCLike.re_le_norm _
    have h2 := L.property g.val
    have h3 := g.property.1
    linarith
  · intro g
    have hc : Continuous (fun L : Ball K 𝕜 => RCLike.re (L.val g.val)) := by
      have : Continuous (fun L : WeakDual 𝕜 C(K, 𝕜) => L g.val) := WeakDual.eval_continuous _
      exact RCLike.continuous_re.comp (this.comp continuous_subtype_val)
    exact hc.lowerSemicontinuous

lemma meas_diff {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : LowerSemicontinuous a)
    (hb : LowerSemicontinuous b) (ε : ℝ) :
    @MeasurableSet X (borel X) {x | a x - b x < ε} := by
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  have hset : {x | a x - b x < ε} =
      ⋃ q : ℚ, (⋃ n : ℕ, a ⁻¹' Set.Iic ((q : ℝ) + ε - 1 / ((n : ℝ) + 1))) ∩ (b ⁻¹' Set.Ioi (q : ℝ)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h
      -- pick rational q with a x - ε < q < b x
      have : a x - ε < b x := by linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn this
      have hpos : 0 < (q : ℝ) + ε - a x := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨q, ⟨n, by linarith⟩, hq2⟩
    · rintro ⟨q, ⟨n, hn⟩, hq⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hset]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iUnion (fun n => (ha.isClosed_preimage _).measurableSet)
  · exact ((lowerSemicontinuous_iff_isOpen_preimage.1 hb) _).measurableSet

end OMA.P177223

theorem OMA.solution : type_of% @OMA.S_mo_177223.main := by
  intro K 𝕜 _ _ _ _ F _ ε _
  exact OMA.P177223.meas_diff (OMA.P177223.lsc_var Set.univ) (OMA.P177223.lsc_var Fᶜ) ε
