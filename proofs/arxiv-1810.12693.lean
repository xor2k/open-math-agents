import OMAStatements.S_arxiv_1810_12693
import Mathlib

open OMA.S_arxiv_1810_12693

namespace OMAHelper

def unopAddHom (D : Type*) [Ring D] : Dᵐᵒᵖ →+ D where
  toFun := MulOpposite.unop
  map_zero' := by simp
  map_add' _ _ := by simp

def opAddHom (D : Type*) [Ring D] : D →+ Dᵐᵒᵖ where
  toFun := MulOpposite.op
  map_zero' := by simp
  map_add' _ _ := by simp

lemma unop_sum {D : Type*} [Ring D] {ι : Type*} (s : Finset ι) (f : ι → Dᵐᵒᵖ) :
    (Finset.sum s f).unop = Finset.sum s (fun k => (f k).unop) := by
  change unopAddHom D (Finset.sum s f) = Finset.sum s (fun k => unopAddHom D (f k))
  rw [map_sum]

lemma op_sum {D : Type*} [Ring D] {ι : Type*} (s : Finset ι) (f : ι → D) :
    MulOpposite.op (Finset.sum s f) = Finset.sum s (fun k => MulOpposite.op (f k)) := by
  change opAddHom D (Finset.sum s f) = Finset.sum s (fun k => opAddHom D (f k))
  rw [map_sum]

def toMat (D : Type*) [Ring D] (m : ℕ) (M : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) :
    Matrix (Fin m) (Fin m) D :=
  M.transpose.map MulOpposite.unop

def ofMat (D : Type*) [Ring D] (m : ℕ) (N : Matrix (Fin m) (Fin m) D) :
    Matrix (Fin m) (Fin m) Dᵐᵒᵖ :=
  N.transpose.map MulOpposite.op

lemma ofMat_toMat (D : Type*) [Ring D] (m : ℕ) (M : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) :
    ofMat D m (toMat D m M) = M := by
  apply Matrix.ext
  intro i j
  simp [toMat, ofMat]

lemma toMat_ofMat (D : Type*) [Ring D] (m : ℕ) (N : Matrix (Fin m) (Fin m) D) :
    toMat D m (ofMat D m N) = N := by
  apply Matrix.ext
  intro i j
  simp [toMat, ofMat]

lemma toMat_one (D : Type*) [Ring D] (m : ℕ) :
    toMat D m (1 : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst h
    simp [toMat]
  · simp [toMat, h]

lemma ofMat_one (D : Type*) [Ring D] (m : ℕ) :
    ofMat D m (1 : Matrix (Fin m) (Fin m) D) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst h
    simp [ofMat]
  · simp [ofMat, h]

lemma toMat_mul (D : Type*) [Ring D] (m : ℕ)
    (A B : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) :
    toMat D m (A * B) = toMat D m B * toMat D m A := by
  apply Matrix.ext
  intro i j
  simp only [toMat, Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply]
  rw [unop_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [MulOpposite.unop_mul]

lemma ofMat_mul (D : Type*) [Ring D] (m : ℕ)
    (A B : Matrix (Fin m) (Fin m) D) :
    ofMat D m (A * B) = ofMat D m B * ofMat D m A := by
  apply Matrix.ext
  intro i j
  simp only [ofMat, Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply]
  rw [op_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [MulOpposite.op_mul]

lemma units_val_inv {M : Type*} [Monoid M] (u : Mˣ) : (u⁻¹).val = u.inv := by
  calc (u⁻¹).val
    _ = 1 * (u⁻¹).val := (one_mul _).symm
    _ = (u.inv * u.val) * (u⁻¹).val := by rw [u.inv_val]
    _ = u.inv * (u.val * (u⁻¹).val) := by rw [mul_assoc]
    _ = u.inv * (u * u⁻¹).val := by rw [Units.val_mul]
    _ = u.inv * 1 := by
      have hu : u * u⁻¹ = 1 := by simp
      rw [hu, Units.val_one]
    _ = u.inv := mul_one _

def toUnits (D : Type*) [Ring D] (m : ℕ)
    (g : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ) : (Matrix (Fin m) (Fin m) D)ˣ where
  val := toMat D m (g⁻¹).val
  inv := toMat D m g.val
  val_inv := by
    rw [← toMat_mul, ← Units.val_mul]
    have hg : g * g⁻¹ = 1 := by simp
    rw [hg, Units.val_one, toMat_one]
  inv_val := by
    rw [← toMat_mul, ← Units.val_mul]
    have hg : g⁻¹ * g = 1 := by simp
    rw [hg, Units.val_one, toMat_one]

def ofUnits (D : Type*) [Ring D] (m : ℕ)
    (h : (Matrix (Fin m) (Fin m) D)ˣ) : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ where
  val := ofMat D m (h⁻¹).val
  inv := ofMat D m h.val
  val_inv := by
    rw [← ofMat_mul, ← Units.val_mul]
    have hh : h * h⁻¹ = 1 := by simp
    rw [hh, Units.val_one, ofMat_one]
  inv_val := by
    rw [← ofMat_mul, ← Units.val_mul]
    have hh : h⁻¹ * h = 1 := by simp
    rw [hh, Units.val_one, ofMat_one]

def unitsMulEquiv (D : Type*) [Ring D] (m : ℕ) :
    (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ where
  toFun := toUnits D m
  invFun := ofUnits D m
  left_inv g := by
    apply Units.ext
    change ofMat D m ((toUnits D m g)⁻¹).val = g.val
    rw [units_val_inv]
    change ofMat D m (toMat D m g.val) = g.val
    exact ofMat_toMat D m g.val
  right_inv h := by
    apply Units.ext
    change toMat D m ((ofUnits D m h)⁻¹).val = h.val
    rw [units_val_inv]
    change toMat D m (ofMat D m h.val) = h.val
    exact toMat_ofMat D m h.val
  map_mul' g₁ g₂ := by
    apply Units.ext
    rw [Units.val_mul]
    change toMat D m ((g₁ * g₂)⁻¹).val = toMat D m (g₁⁻¹).val * toMat D m (g₂⁻¹).val
    have hinv : (g₁ * g₂)⁻¹ = g₂⁻¹ * g₁⁻¹ := mul_inv_rev g₁ g₂
    rw [hinv, Units.val_mul, toMat_mul]

end OMAHelper

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693.main := by
  intro D _ m
  refine ⟨OMAHelper.unitsMulEquiv D m, ?_⟩
  intro g
  rfl
