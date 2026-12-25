import OMAStatements.S_mo_358857
import Mathlib

open OMA.S_mo_358857

theorem OMA.solution : type_of% @OMA.S_mo_358857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Laurent multiplication, unit, invertibility, and basis distinctness
    intro m n
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold laurentGen
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    · rfl
    · unfold laurentGen
      rw [AddMonoidAlgebra.single_mul_single, one_mul, add_neg_cancel]
      rfl
    · constructor
      · intro h
        have hval := congrArg (fun p : AddMonoidAlgebra ℂ ℤ => p.coeff m) h
        unfold laurentGen at hval
        by_contra hne
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hne] at hval
      · rintro rfl; rfl
  · -- (2) C^*-character evaluation
    intro lam
    refine ⟨fun n => ?_, ?_⟩
    · unfold charEval laurentGen
      rw [AddMonoidAlgebra.lift_single, one_smul]
      rfl
    · rw [map_sub, AlgHom.commutes]
      unfold charEval laurentGen
      rw [AddMonoidAlgebra.lift_single, one_smul]
      simp
  · -- (3) Separation of distinct points in C^*
    intro lam1 lam2
    constructor
    · intro h
      have h1 := congrArg (fun f => f (laurentGen 1)) h
      unfold charEval laurentGen at h1
      rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, one_smul, one_smul] at h1
      ext
      simpa using h1
    · rintro rfl; rfl
  · -- (4) Universal property of C[x, x^{-1}]
    intro B _ _ u
    let hom : Multiplicative ℤ →* B := {
      toFun := fun m => ((u ^ Multiplicative.toAdd m : Bˣ) : B)
      map_one' := by simp
      map_mul' := fun m n => by simp [zpow_add]
    }
    let Φ : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] B := AddMonoidAlgebra.lift ℂ B ℤ hom
    have hΦ : ∀ n : ℤ, Φ (laurentGen n) = ((u ^ n : Bˣ) : B) := fun n => by
      unfold Φ laurentGen
      rw [AddMonoidAlgebra.lift_single, one_smul]
      rfl
    refine ⟨Φ, ⟨by simpa using hΦ 1, by simpa using hΦ (-1)⟩, ?_⟩
    intro Ψ ⟨h1, hm1⟩
    apply AddMonoidAlgebra.algHom_ext
    · intro n
      change Ψ (laurentGen n) = Φ (laurentGen n)
      rw [hΦ n]
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Units.val_one]
        exact map_one Ψ
      | succ k ih =>
        have hstep : laurentGen ((k : ℤ) + 1) = laurentGen (k : ℤ) * laurentGen 1 := by
          unfold laurentGen; rw [AddMonoidAlgebra.single_mul_single, one_mul]
        rw [hstep, map_mul, ih, h1, zpow_add, zpow_one, Units.val_mul]
      | pred k ih =>
        have hstep : laurentGen (-(k : ℤ) - 1) = laurentGen (-(k : ℤ)) * laurentGen (-1) := by
          unfold laurentGen
          rw [AddMonoidAlgebra.single_mul_single, one_mul, show -(k : ℤ) + -1 = -(k : ℤ) - 1 by ring]
        rw [hstep, map_mul, ih, hm1, sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
    · exact Subsingleton.elim _ _
