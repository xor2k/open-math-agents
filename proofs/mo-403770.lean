import OMAStatements.S_mo_403770
open OMA.S_mo_403770
open Matrix

namespace OMA403770

def swap (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def upper (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma commutator_val (R : Type*) [CommRing R] :
    (swap R * upper R * (swap R)⁻¹ * (upper R)⁻¹).val = !![1, -1; 1, 0] := by
  change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) *
    !![1, 1; 0, 1] * !![0, 1; 1, 0] * !![1, -1; 0, 1] = !![1, -1; 1, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end OMA403770

theorem OMA.solution : type_of% @OMA.S_mo_403770.main := by
  intro ℓ _ G A _ _ ρ hs q n v hv
  obtain ⟨a, ha⟩ := hs (OMA403770.swap (PadicInt ℓ))
  obtain ⟨b, hb⟩ := hs (OMA403770.upper (PadicInt ℓ))
  let c : G := a * b * a⁻¹ * b⁻¹
  have hc : c ∈ q.ker := by
    change q (a * b * a⁻¹ * b⁻¹) = 1
    simp only [map_mul, map_inv]
    calc
      q a * q b * (q a)⁻¹ * (q b)⁻¹ = (q a * (q a)⁻¹) * (q b * (q b)⁻¹) := by ac_rfl
      _ = 1 := by simp
  have hρ : ρ c =
      OMA403770.swap (PadicInt ℓ) * OMA403770.upper (PadicInt ℓ) *
      (OMA403770.swap (PadicInt ℓ))⁻¹ * (OMA403770.upper (PadicInt ℓ))⁻¹ := by
    simp only [c, map_mul, map_inv, ha, hb]
  have h := hv c hc
  rw [hρ, OMA403770.commutator_val] at h
  have h₀ : v 0 - v 1 = v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using congrFun h 0
  have h₁ : v 0 = v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  have hz : v 1 = 0 := by linear_combination -h₀
  funext i
  fin_cases i
  · exact h₁.trans hz
  · exact hz
