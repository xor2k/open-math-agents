import OMAStatements.S_mo_359733
import Mathlib

open OMA.S_mo_359733

lemma mo359733_mul (g h : T) : g * h = (match g, h with
    | T.one, b => b
    | a, T.one => a
    | a, _ => a) := by
  cases g <;> cases h <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  have hxx : T.x * T.x = T.x := rfl
  have hxy : T.x * T.y = T.x := rfl
  have hyx : T.y * T.x = T.y := rfl
  have hyy : T.y * T.y = T.y := rfl
  have h1x : (1 : T) * T.x = T.x := rfl
  have hx1 : T.x * (1 : T) = T.x := rfl
  have h1y : (1 : T) * T.y = T.y := rfl
  have hy1 : T.y * (1 : T) = T.y := rfl
  have hone : T.one = 1 := rfl
  have hxg : ∀ g h : T, T.x * g * h = T.x := by
    intro g h; cases g <;> cases h <;> rfl
  have hyg : ∀ g h : T, T.y * g * h = T.y := by
    intro g h; cases g <;> cases h <;> rfl
  have hne : MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 := by
    intro h
    have := congrArg (fun f => f.coeff T.x) (sub_eq_zero.1 h)
    simp [MonoidAlgebra.of_apply] at this
  have hann : ∀ a : MonoidAlgebra K T,
      (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
        (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0 := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      simp only [sub_mul, mul_sub, ← map_mul, hxg, hyg]
      simp
    | add f g hf hg => rw [mul_add, add_mul, hf, hg, add_zero]
    | smul r f hf => rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]
  refine ⟨?_, hann, hne, ?_⟩
  · ext z
    rw [Subalgebra.mem_center_iff, Algebra.mem_bot]
    constructor
    · intro hc
      have hz : z = algebraMap K _ (z.coeff T.one) + z.coeff T.x • MonoidAlgebra.of K T T.x
          + z.coeff T.y • MonoidAlgebra.of K T T.y := by
        apply MonoidAlgebra.coeff_injective
        ext g
        cases g <;> simp [MonoidAlgebra.of_apply, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, hone]
      have e1 := hc (MonoidAlgebra.of K T T.x)
      have e2 := hc (MonoidAlgebra.of K T T.y)
      rw [hz] at e1 e2
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← map_mul, hxx, hxy, hyx, hyy,
        Algebra.algebraMap_eq_smul_one, mul_one] at e1 e2
      have ey := congrArg (fun f => f.coeff T.y) e1
      have ex := congrArg (fun f => f.coeff T.x) e2
      simp [MonoidAlgebra.of_apply] at ey ex
      refine ⟨z.coeff T.one, ?_⟩
      conv_rhs => rw [hz]
      rw [← ex, ← ey]
      simp
    · rintro ⟨r, rfl⟩ b
      exact (Algebra.commutes r b).symm
  · intro h
    obtain ⟨b, hb⟩ := h (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y)
    have := hann b
    exact hne (hb.trans this)
