import OMAStatements.S_mo_372127

namespace OMA.P_mo_372127

open OMA.S_mo_372127

noncomputable local instance : LieRing WordAlgebra := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℚ WordAlgebra := LieAlgebra.ofAssociativeAlgebra
local instance : DecidableEq (FreeMonoid Bool) := inferInstanceAs (DecidableEq (List Bool))

private theorem expand_letter (b : Bool) :
    expand (letter b) = MonoidAlgebra.of ℚ _ (word [b]) :=
  FreeLieAlgebra.lift_of_apply _ _

-- adapted from `coeff_y` in proofs/mo-310630.lean
private theorem coeff_word (xs : List Bool) (w : FreeMonoid Bool) :
    (MonoidAlgebra.of ℚ _ (word xs)).coeff w = if word xs = w then 1 else 0 := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem coeff_relation (b : Bool) (w : FreeMonoid Bool) :
    (expand (⁅letter true, letter false⁆ - letter b)).coeff w =
      (if word [true, false] = w then 1 else 0) -
      (if word [false, true] = w then 1 else 0) -
      (if word [b] = w then 1 else 0) := by
  rw [map_sub, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  simp only [expand_letter, ← map_mul]
  change (MonoidAlgebra.of ℚ _ (word [true, false]) -
      MonoidAlgebra.of ℚ _ (word [false, true]) -
      MonoidAlgebra.of ℚ _ (word [b])).coeff w = _
  simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_word]

private theorem word_ne_of_length_lt {xs : List Bool} {w : FreeMonoid Bool}
    (h : xs.length < w.length) : word xs ≠ w := by
  intro e
  exact (Nat.ne_of_lt h) (congrArg FreeMonoid.length e)

private theorem quadratic_coeff (b : Bool) :
    (expand (⁅letter true, letter false⁆ - letter b)).coeff (word [true, false]) = 1 := by
  have hrev : word [false, true] ≠ word [true, false] := by decide
  have hletter : word [b] ≠ word [true, false] := by
    apply word_ne_of_length_lt
    change 1 < 2
    decide
  rw [coeff_relation]
  simp [hrev, hletter]

private theorem quadratic_degree (b : Bool) :
    HasDegree (⁅letter true, letter false⁆ - letter b) 2 := by
  refine ⟨?_, ⟨word [true, false], rfl, (quadratic_coeff b).trans_ne one_ne_zero⟩⟩
  intro w hw
  have h₁ : word [true, false] ≠ w := word_ne_of_length_lt hw
  have h₂ : word [false, true] ≠ w := word_ne_of_length_lt hw
  have h₃ : word [b] ≠ w := word_ne_of_length_lt (Nat.lt_trans (by decide : 1 < 2) hw)
  rw [coeff_relation]
  simp [h₁, h₂, h₃]

private theorem linear_degree : HasDegree (letter true - letter false) 1 := by
  have hcoeff (w : FreeMonoid Bool) :
      (expand (letter true - letter false)).coeff w =
        (if word [true] = w then 1 else 0) - (if word [false] = w then 1 else 0) := by
    simp only [map_sub, expand_letter, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_word]
  constructor
  · intro w hw
    have h₁ : word [true] ≠ w := word_ne_of_length_lt hw
    have h₂ : word [false] ≠ w := word_ne_of_length_lt hw
    rw [hcoeff]
    simp [h₁, h₂]
  · have h : word [false] ≠ word [true] := by decide
    refine ⟨word [true], rfl, ?_⟩
    rw [hcoeff]
    simp [h]

end OMA.P_mo_372127

open OMA.S_mo_372127 OMA.P_mo_372127

theorem OMA.solution : type_of% @OMA.S_mo_372127.main := by
  -- The inclusion composition cancels the common bracket.
  have h : relation₁ - relation₂ = letter true - letter false := by
    unfold relation₁ relation₂
    abel
  exact ⟨quadratic_degree false, quadratic_degree true, quadratic_coeff false,
    quadratic_coeff true, h, h.symm ▸ linear_degree⟩
