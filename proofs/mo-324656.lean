import OMAStatements.S_mo_324656
open OMA.S_mo_324656

def mo324656Trivial : ValuativeRel ℚ where
  vle a b := b = 0 → a = 0
  vle_total a b := by
    by_cases hb : b = 0
    · exact Or.inr (fun _ => hb)
    · exact Or.inl (fun h => (hb h).elim)
  vle_trans h k := fun hz => h (k hz)
  vle_add h k := fun hz => by rw [h hz, k hz, add_zero]
  mul_vle_mul_left h z := by
    intro hy
    rcases mul_eq_zero.mp hy with hy | hz
    · rw [h hy, zero_mul]
    · rw [hz, mul_zero]
  vle_mul_cancel {x y z} h k := by
    intro hy
    have hz : z ≠ 0 := fun hz => h (fun _ => hz)
    exact (mul_eq_zero.mp (k (by rw [hy, zero_mul]))).resolve_right hz
  not_vle_one_zero := fun h => one_ne_zero (h rfl)
  vle_mul_comm := fun h => (mul_comm _ _).trans h

def mo324656Padic : ValuativeRel ℚ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact {
    vle := fun a b => padicNorm 2 a ≤ padicNorm 2 b
    vle_total := fun a b => le_total (padicNorm 2 a) (padicNorm 2 b)
    vle_trans := fun h k => le_trans h k
    vle_add := fun h k => padicNorm.nonarchimedean.trans (max_le h k)
    mul_vle_mul_left := by
      intro x y h z
      change padicNorm 2 (x * z) ≤ padicNorm 2 (y * z)
      rw [padicNorm.mul, padicNorm.mul]
      exact mul_le_mul_of_nonneg_right h (padicNorm.nonneg z)
    vle_mul_cancel := by
      intro x y z hz h
      change ¬ padicNorm 2 z ≤ padicNorm 2 0 at hz
      change padicNorm 2 (x * z) ≤ padicNorm 2 (y * z) at h
      rw [padicNorm.zero] at hz
      rw [padicNorm.mul, padicNorm.mul] at h
      exact le_of_mul_le_mul_right h (lt_of_not_ge hz)
    not_vle_one_zero := by
      change ¬ padicNorm 2 1 ≤ padicNorm 2 0
      rw [padicNorm.one, padicNorm.zero]
      norm_num
    vle_mul_comm := by
      intro x y
      exact le_of_eq (congrArg (padicNorm 2) (mul_comm x y))
  }

theorem OMA.solution : type_of% @OMA.S_mo_324656.main := by
  rintro ⟨B, instB, e, _⟩
  letI : CommRing B := instB
  have he : e ℚ mo324656Trivial = e ℚ mo324656Padic := RingHom.ext_rat _ _
  have hv := (e ℚ).injective he
  have hh : mo324656Padic.vle 1 2 := by
    rw [← hv]
    change (2 : ℚ) = 0 → (1 : ℚ) = 0
    norm_num
  change padicNorm 2 1 ≤ padicNorm 2 2 at hh
  have hp : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
    simpa using (padicNorm.padicNorm_p (p := 2) (by decide))
  rw [padicNorm.one, hp] at hh
  norm_num at hh
