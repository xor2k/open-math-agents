import OMAStatements.S_mo_236445
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg_surj ha_surj hg ha
  have hker : ∀ w, g w = 1 → a w = 1 := by
    intro w hgw
    obtain ⟨i, hi1, hi2⟩ := ((hg w).and (ha w)).exists
    exact hi2.mp (hi1.mpr hgw ▸ (Ki i).one_mem)
  have hwd : ∀ w₁ w₂, g w₁ = g w₂ → a w₁ = a w₂ := by
    intro w₁ w₂ h
    have h1 : g (w₁ * w₂⁻¹) = 1 := by simp [h]
    have h2 : a (w₁ * w₂⁻¹) = 1 := hker _ h1
    simpa [mul_inv_eq_one] using h2
  let φ : G →* A :=
    { toFun := fun x => a (Classical.choose (hg_surj x))
      map_one' := by
        have h : g (Classical.choose (hg_surj 1)) = g 1 := by
          rw [Classical.choose_spec (hg_surj 1), map_one]
        rw [hwd _ 1 h, map_one]
      map_mul' := fun x y => by
        have h : g (Classical.choose (hg_surj (x * y))) =
            g (Classical.choose (hg_surj x) * Classical.choose (hg_surj y)) := by
          rw [Classical.choose_spec (hg_surj (x * y)), map_mul,
            Classical.choose_spec (hg_surj x), Classical.choose_spec (hg_surj y)]
        rw [hwd _ _ h, map_mul] }
  have hcomp : φ.comp g = a := by
    refine MonoidHom.ext fun w => ?_
    change a (Classical.choose (hg_surj (g w))) = a w
    exact hwd _ _ (Classical.choose_spec (hg_surj (g w)))
  refine ⟨φ, ?_, hcomp, ?_⟩
  · intro y
    obtain ⟨w, hw⟩ := ha_surj y
    refine ⟨g w, ?_⟩
    change (φ.comp g) w = y
    rw [hcomp, hw]
  · intro w
    have hφgw : φ (g w) = a w := DFunLike.congr_fun hcomp w
    rw [MonoidHom.mem_ker, hφgw]
    constructor
    · intro haw
      filter_upwards [ha w] with i hi
      exact hi.mpr haw
    · intro hgi
      obtain ⟨i, hi1, hi2⟩ := (hgi.and (ha w)).exists
      exact hi2.mp hi1
