import OMAStatements.S_mo_434419
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_434419

private abbrev Index := ℕ × ℕ
private abbrev Poly := Index →₀ ℚ

private def exponent (m : ℤ) (u v : Index) : ℤ :=
  m * ((u.1 : ℤ) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ))

private noncomputable def twist (m : ℤ) (u v : Index) : ℚ :=
  (-1 : ℚ) ^ exponent m u v

private theorem cocycle (m : ℤ) (u v w : Index) :
    twist m u v * twist m (u + v) w = twist m v w * twist m u (v + w) := by
  have hn : (-1 : ℚ) ≠ 0 := by norm_num
  rw [twist, twist, twist, twist, ← zpow_add₀ hn, ← zpow_add₀ hn]
  congr 1
  simp only [exponent, Prod.fst_add, Prod.snd_add, Nat.cast_add]
  ring

private noncomputable def rightLinear (m : ℤ) (u : Index) : Poly →ₗ[ℚ] Poly :=
  Finsupp.lsum ℚ fun v =>
    LinearMap.id.smulRight (Finsupp.single (u + v) (twist m u v))

private noncomputable def bilinear (m : ℤ) : Poly →ₗ[ℚ] Poly →ₗ[ℚ] Poly :=
  Finsupp.lsum ℚ fun u => LinearMap.id.smulRight (rightLinear m u)

private theorem bilinear_apply (m : ℤ) (f g : Poly) :
    bilinear m f g = ksMul m f g := by
  classical
  simp only [bilinear, rightLinear, Finsupp.lsum_apply, LinearMap.smulRight_apply,
    LinearMap.id_apply, ksMul, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  unfold twist exponent
  ring

private theorem single_mul_single (m : ℤ) (u v : Index) (c d : ℚ) :
    ksMul m (Finsupp.single u c) (Finsupp.single v d) =
      Finsupp.single (u + v) (twist m u v * c * d) := by
  classical
  rw [← bilinear_apply]
  simp only [bilinear, rightLinear, Finsupp.lsum_single, LinearMap.smulRight_apply,
    LinearMap.id_apply, LinearMap.smul_apply, Finsupp.smul_single, smul_eq_mul]
  congr 1
  ring

private theorem zero_mul' (m : ℤ) (g : Poly) : ksMul m 0 g = 0 := by
  rw [← bilinear_apply, map_zero, LinearMap.zero_apply]

private theorem mul_zero' (m : ℤ) (f : Poly) : ksMul m f 0 = 0 := by
  rw [← bilinear_apply, map_zero]

private theorem add_mul' (m : ℤ) (f₁ f₂ g : Poly) :
    ksMul m (f₁ + f₂) g = ksMul m f₁ g + ksMul m f₂ g := by
  simp only [← bilinear_apply, map_add, LinearMap.add_apply]

private theorem mul_add' (m : ℤ) (f g₁ g₂ : Poly) :
    ksMul m f (g₁ + g₂) = ksMul m f g₁ + ksMul m f g₂ := by
  simp only [← bilinear_apply, map_add]

private theorem smul_mul' (m : ℤ) (r : ℚ) (f g : Poly) :
    ksMul m (r • f) g = r • ksMul m f g := by
  simp only [← bilinear_apply, map_smul, LinearMap.smul_apply]

private theorem mul_smul' (m : ℤ) (r : ℚ) (f g : Poly) :
    ksMul m f (r • g) = r • ksMul m f g := by
  simp only [← bilinear_apply, map_smul]

private theorem unit (m : ℤ) (f : Poly) :
    ksMul m ksOne f = f ∧ ksMul m f ksOne = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp only [mul_zero', zero_mul', and_self]
  | add f g hf hg =>
      simp only [mul_add', add_mul', hf.1, hf.2, hg.1, hg.2, and_self]
  | single u c =>
      change ksMul m (Finsupp.single (0 : Index) 1) (Finsupp.single u c) = _ ∧
        ksMul m (Finsupp.single u c) (Finsupp.single (0 : Index) 1) = _
      simp [single_mul_single, twist, exponent]

private theorem assoc (m : ℤ) (f g h : Poly) :
    ksMul m (ksMul m f g) h = ksMul m f (ksMul m g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp only [zero_mul']
  | add f₁ f₂ ih₁ ih₂ => simp only [add_mul', ih₁, ih₂]
  | single u a =>
      induction g using Finsupp.induction_linear with
      | zero => simp only [zero_mul', mul_zero']
      | add g₁ g₂ ih₁ ih₂ => simp only [add_mul', mul_add', ih₁, ih₂]
      | single v b =>
          induction h using Finsupp.induction_linear with
          | zero => simp only [mul_zero']
          | add h₁ h₂ ih₁ ih₂ => simp only [mul_add', ih₁, ih₂]
          | single w c =>
              simp only [single_mul_single, add_assoc u v w]
              congr 1
              calc
                _ = (twist m u v * twist m (u + v) w) * (a * b * c) := by ring
                _ = (twist m v w * twist m u (v + w)) * (a * b * c) := by rw [cocycle]
                _ = _ := by ring

end OMA.S_mo_434419

open OMA.S_mo_434419 in
theorem OMA.solution : type_of% @OMA.S_mo_434419.main := by
  intro m
  refine ⟨?_, unit m, assoc m, add_mul' m, mul_add' m,
    fun r f g => ⟨smul_mul' m r f g, mul_smul' m r f g⟩⟩
  intro a b c d
  simp [single_mul_single, twist, exponent, Finsupp.smul_single]
