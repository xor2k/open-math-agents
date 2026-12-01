import OMAStatements.S_mo_107266

open OMA.S_mo_107266
open Filter
open scoped BigOperators Topology

namespace OMA

private theorem cast_binaryPrefix (a : ℕ → Fin 2) (n : ℕ) :
    (binaryPrefix a n : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i := by
  simp [binaryPrefix, Real.ofDigitsTerm]

-- adapted from `ofDigits_mem_cell` in proofs/mo-252839.lean
private theorem binaryPrefix_le_value (a : ℕ → Fin 2) (n : ℕ) :
    (binaryPrefix a n : ℝ) ≤ Real.ofDigits a := by
  rw [cast_binaryPrefix, Real.ofDigits_eq_sum_add_ofDigits a n]
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (Real.ofDigits_nonneg _))

/-- The strict rational lower cut of a stream is the lower cut of its binary value. -/
private theorem exists_lt_binaryPrefix_iff (a : ℕ → Fin 2) (q : ℚ) :
    (∃ n, q < binaryPrefix a n) ↔ (q : ℝ) < Real.ofDigits a := by
  constructor
  · rintro ⟨n, hn⟩
    exact (Rat.cast_lt.mpr hn).trans_le (binaryPrefix_le_value a n)
  · intro hq
    have hlim : Tendsto (fun n ↦ (binaryPrefix a n : ℝ)) atTop (𝓝 (Real.ofDigits a)) := by
      simpa only [cast_binaryPrefix, Real.ofDigits] using
        (Real.summable_ofDigitsTerm (digits := a)).hasSum.tendsto_sum_nat
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hq)).exists
    exact ⟨n, Rat.cast_lt.mp hn⟩

private theorem binarySetoid_iff (a b : ℕ → Fin 2) :
    binarySetoid.r a b ↔ Real.ofDigits a = Real.ofDigits b := by
  change (∀ q : ℚ, (∃ n, q < binaryPrefix a n) ↔ (∃ n, q < binaryPrefix b n)) ↔ _
  simp only [exists_lt_binaryPrefix_iff]
  constructor
  · intro h
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨q, hb, ha⟩ := exists_rat_btwn hlt
      exact (not_lt_of_ge hb.le) ((h q).mp ha)
    · by_contra! hlt
      obtain ⟨q, ha, hb⟩ := exists_rat_btwn hlt
      exact (not_lt_of_ge ha.le) ((h q).mpr hb)
  · intro h q
    rw [h]

private noncomputable def streamValue (a : ℕ → Fin 2) : unitInterval :=
  ⟨Real.ofDigits a, Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩

private theorem streamValue_eq_iff (a b : ℕ → Fin 2) :
    streamValue a = streamValue b ↔ binarySetoid.r a b :=
  Subtype.ext_iff.trans (binarySetoid_iff a b).symm

private noncomputable def intervalValue : BinaryInterval → unitInterval :=
  Quotient.lift streamValue fun a b h ↦ (streamValue_eq_iff a b).mpr h

private theorem continuous_intervalValue : Continuous intervalValue :=
  (Real.continuous_ofDigits.subtype_mk _).quotient_lift
    (fun a b h ↦ (streamValue_eq_iff a b).mpr h)

private theorem bijective_intervalValue : Function.Bijective intervalValue := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        intro hab
        exact Quotient.sound ((streamValue_eq_iff a b).mp hab)
  · intro t
    obtain ⟨a, _, ha⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) t.property
    exact ⟨Quotient.mk binarySetoid a, Subtype.ext ha⟩

/-- Binary evaluation identifies the compact quotient with the closed unit interval. -/
private noncomputable def intervalHomeomorph : BinaryInterval ≃ₜ unitInterval :=
  continuous_intervalValue.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective intervalValue bijective_intervalValue)

private theorem intervalHomeomorph_left : intervalHomeomorph leftEndpoint = 0 := by
  apply Subtype.ext
  change Real.ofDigits (fun _ ↦ (0 : Fin 2)) = 0
  simp [Real.ofDigits, Real.ofDigitsTerm]

private theorem intervalHomeomorph_right : intervalHomeomorph rightEndpoint = 1 := by
  apply Subtype.ext
  change Real.ofDigits (fun _ ↦ (1 : Fin 2)) = 1
  exact Real.ofDigits_const_last_eq_one 1

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_107266.main := by
  intro X Y _ _ f g
  let e := intervalHomeomorph.prodCongr (Homeomorph.refl X)
  constructor
  · rintro ⟨H⟩
    refine ⟨H.toContinuousMap.comp ⟨e, e.continuous⟩, ?_, ?_⟩
    · intro x
      change H (intervalHomeomorph leftEndpoint, x) = f x
      rw [intervalHomeomorph_left]
      exact H.map_zero_left x
    · intro x
      change H (intervalHomeomorph rightEndpoint, x) = g x
      rw [intervalHomeomorph_right]
      exact H.map_one_left x
  · rintro ⟨h, h₀, h₁⟩
    refine ⟨{ toContinuousMap := h.comp ⟨e.symm, e.symm.continuous⟩
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      change h (intervalHomeomorph.symm 0, x) = f x
      rw [← intervalHomeomorph_left, intervalHomeomorph.symm_apply_apply]
      exact h₀ x
    · intro x
      change h (intervalHomeomorph.symm 1, x) = g x
      rw [← intervalHomeomorph_right, intervalHomeomorph.symm_apply_apply]
      exact h₁ x
