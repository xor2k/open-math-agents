import OMAStatements.S_mo_504328
import Mathlib

namespace OMA.P_mo_504328

open OMA.S_mo_504328 Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma deficits_nonneg (ε d : ℝ) (hd : d ∈ deficits X ε) : 0 ≤ d := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := hd
  have := norm_add_le a b
  linarith

lemma bddBelow_deficits (ε : ℝ) : BddBelow (deficits X ε) :=
  ⟨0, fun d hd => deficits_nonneg ε d hd⟩

/-- the pair (u, -x) bounds the modulus at the distance norm (u + x) -/
lemma modulus_le (u x : X) (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) :
    modulus X ‖u + x‖ ≤ 1 - ‖u - x‖ / 2 := by
  apply csInf_le (bddBelow_deficits _)
  refine ⟨u, -x, hu, by simpa using hx, by simp, by simp [sub_eq_add_neg]⟩

/-- in a strictly convex space the modulus at 2 is 1 -/
lemma modulus_two [StrictConvexSpace ℝ X] (x : X) (hx : ‖x‖ = 1) : modulus X 2 = 1 := by
  apply le_antisymm
  · apply csInf_le (bddBelow_deficits _)
    refine ⟨x, -x, hx, by simpa using hx, ?_, by simp⟩
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]
    norm_num
  · apply le_csInf
    · refine ⟨1, x, -x, hx, by simpa using hx, ?_, by simp⟩
      rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]
      norm_num
    · rintro d ⟨a, b, ha, hb, hab, rfl⟩
      have hnb : ‖-b‖ = 1 := by simpa using hb
      have h : a = -b := by
        apply eq_of_norm_eq_of_norm_add_eq (ha.trans hnb.symm)
        rw [← sub_eq_add_neg, hab, ha, hnb]
        norm_num
      simp [h]

end OMA.P_mo_504328

open OMA.S_mo_504328 OMA.P_mo_504328 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_504328.main := by
  intro X _ _ _ _ hcont x hx u hu hlim
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> norm_num
  have hmem : ∀ n, ‖u n + x‖ ∈ Set.Icc (0 : ℝ) 2 := by
    intro n
    refine ⟨norm_nonneg _, ?_⟩
    have := norm_add_le (u n) x
    rw [hu n, hx] at this
    linarith
  have hw : Tendsto (fun n => ‖u n + x‖) atTop (𝓝[Set.Icc (0 : ℝ) 2] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hmem⟩
  have hm : Tendsto (fun n => modulus X ‖u n + x‖) atTop (𝓝 (modulus X 2)) :=
    (hcont 2 h2).tendsto.comp hw
  rw [modulus_two x hx] at hm
  have hup : Tendsto (fun n => 2 * (1 - modulus X ‖u n + x‖)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hm
    have := this.const_mul 2
    simpa using this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hup
  have := modulus_le (u n) x (hu n) hx
  linarith
