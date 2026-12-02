import OMAStatements.S_mo_343811
import Mathlib

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_343811.main := by
  constructor
  · intro G _
    constructor
    · intro h x y
      have hy : y ∈ Subgroup.normalClosure ({y} : Set G) := Subgroup.subset_normalClosure rfl
      have h1 : ⁅x, y⁆ ∈ Subgroup.normalClosure ({y} : Set G) := by
        have : ⁅x, y⁆ = (x * y * x⁻¹) * y⁻¹ := by simp [commutatorElement_def, mul_assoc]
        rw [this]
        exact Subgroup.mul_mem _ ((Subgroup.normalClosure_normal).conj_mem y hy x) (Subgroup.inv_mem _ hy)
      rw [commutatorElement_eq_one_iff_mul_comm]
      exact h y _ hy _ h1 |>.symm
    · intro h g
      have hgen : ∀ u ∈ Group.conjugatesOfSet ({g} : Set G), ∀ v ∈ Group.conjugatesOfSet ({g} : Set G),
          u * v = v * u := by
        intro u hu v hv
        rw [Group.mem_conjugatesOfSet_iff] at hu hv
        obtain ⟨g1, hg1, hu⟩ := hu
        rw [Set.mem_singleton_iff] at hg1; rw [hg1] at hu
        obtain ⟨g2, hg2, hv⟩ := hv
        rw [Set.mem_singleton_iff] at hg2; rw [hg2] at hv
        obtain ⟨a, rfl⟩ := isConj_iff.mp hu
        obtain ⟨b, rfl⟩ := isConj_iff.mp hv
        have e := h (b⁻¹ * a) g
        rw [commutatorElement_eq_one_iff_mul_comm] at e
        have hc : Commute ((b⁻¹ * a) * g * (b⁻¹ * a)⁻¹) g := by
          have : (b⁻¹ * a) * g * (b⁻¹ * a)⁻¹ = ⁅b⁻¹ * a, g⁆ * g := by
            simp [commutatorElement_def, mul_assoc]
          rw [this]
          exact Commute.mul_left (show Commute ⁅b⁻¹ * a, g⁆ g from e) (Commute.refl g)
        have this' := hc.map (MulAut.conj b : G →* G)
        have this : Commute (b * ((b⁻¹ * a) * g * (b⁻¹ * a)⁻¹) * b⁻¹) (b * g * b⁻¹) := this'
        have q1 : b * ((b⁻¹ * a) * g * (b⁻¹ * a)⁻¹) * b⁻¹ = a * g * a⁻¹ := by group
        rw [q1] at this
        exact this.eq
      have step1 : ∀ u ∈ Group.conjugatesOfSet ({g} : Set G), ∀ b ∈ Subgroup.normalClosure ({g} : Set G),
          u * b = b * u := by
        intro u hu b hb
        rw [Subgroup.normalClosure] at hb
        induction hb using Subgroup.closure_induction with
        | mem x hx => exact hgen u hu x hx
        | one => simp
        | mul x y _ _ h1 h2 => exact (Commute.mul_right (show Commute u x from h1) (show Commute u y from h2)).eq
        | inv x _ h1 => exact (Commute.inv_right (show Commute u x from h1)).eq
      intro a ha b hb
      rw [Subgroup.normalClosure] at ha
      induction ha using Subgroup.closure_induction with
      | mem x hx => exact step1 x hx b hb
      | one => simp
      | mul x y _ _ h1 h2 => exact (Commute.mul_left (show Commute x b from h1) (show Commute y b from h2)).eq
      | inv x _ h1 => exact (Commute.inv_left (show Commute x b from h1)).eq
  · refine ⟨QuaternionGroup 2, inferInstance, ?_, ?_⟩
    · decide
    · decide
