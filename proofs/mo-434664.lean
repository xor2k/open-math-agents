import OMAStatements.S_mo_434664
import Mathlib.Data.Fintype.Prod

namespace OMA.P_mo_434664

open OMA.S_mo_434664

private lemma sum_const (n : ℕ) (c : ℚ) :
    finSumQ n (fun _ => c) = c * (n : ℚ) := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    simp only [finSumQ, ih, Nat.cast_succ]
    ring

private lemma sum_mul (n : ℕ) (f : Fin n → ℚ) (c : ℚ) :
    finSumQ n (fun i => f i * c) = finSumQ n f * c := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    simp only [finSumQ, ih, add_mul]

end OMA.P_mo_434664

open OMA.S_mo_434664 OMA.P_mo_434664 in
theorem OMA.solution : type_of% @OMA.S_mo_434664.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G mul one inv σ hassoc hone_mul hmul_one hinv_mul hmul_inv hσ_mul hσ_inv hσ_σ
    have inv_one : inv one = one :=
      (hmul_one (inv one)).symm.trans (hinv_mul one)
    have σ_one : σ one = one := by
      calc
        σ one = mul (σ one) one := (hmul_one _).symm
        _ = mul (σ one) (σ (σ one)) := by rw [hσ_σ]
        _ = σ (mul one (σ one)) := (hσ_mul _ _).symm
        _ = one := by rw [hone_mul, hσ_σ]
    have base (h : G) : geoSym mul inv σ one h = σ h := by
      simp only [geoSym, inv_one, hone_mul]
    refine ⟨base, ?_, ?_, ?_, ?_⟩
    · intro g
      simp only [geoSym, hinv_mul, σ_one, hmul_one]
    · intro g h
      simp only [geoSym]
      rw [← hassoc (inv g) g, hinv_mul, hone_mul, hσ_σ,
        ← hassoc g (inv g), hmul_inv, hone_mul]
    · intro g h
      rw [base]
      simp only [geoSym, hσ_mul, hσ_inv, hσ_σ, hassoc]
    · intro g g' h
      simp only [geoSym, hσ_mul, hσ_inv, hσ_σ, hassoc]
  · intro G H mulG mulH π q d Kbar Klift barPhi hq hd hπ hK x y
    simp only [hπ, hK, sum_const, sum_mul, Nat.cast_mul, mul_inv_rev]
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    set z := finSumQ q (fun i => barPhi (mulH (π x) (mulH (Kbar i) (π y))))
    calc
      _ = ((d : ℚ)⁻¹ * (d : ℚ)) * ((q : ℚ)⁻¹ * z) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hd0, one_mul]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
