import OMAStatements.S_mo_297061

open OMA.S_mo_297061

theorem OMA.solution : type_of% @OMA.S_mo_297061.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      exact (Primrec.beq (α := ℕ)).to_comp.comp (hf.comp Computable.fst) Computable.snd
    · intro hf
      have hGraph : ComputablePred (fun p : ℕ × ℕ => f p.1 = p.2) := by
        exact Computable.computablePred (hf.of_eq fun p => Bool.eq_iff_iff.mpr (by simp))
      have hExists (x : ℕ) : ∃ y, f x = y := ⟨f x, rfl⟩
      exact (Computable.find hGraph hExists).of_eq fun x => (Nat.find_spec (hExists x)).symm
  · intro x y
    simp only [oneBitGraph, beq_iff_eq]
    constructor
    · intro h
      simpa only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        using Nat.sum_map_two_pow_bitIndices y
    · rintro rfl
      exact Nat.bitIndices_two_pow x
  · intro c k
    have hGrowth := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
      (by norm_num : (1 : ℝ) < 2)).const_mul_left (c : ℝ)
    obtain ⟨n, hn⟩ := (hGrowth.bound (by norm_num : (0 : ℝ) < 1 / 2)).exists
    change ‖(c : ℝ) * (n : ℝ) ^ k‖ ≤ (1 / 2 : ℝ) * ‖(2 : ℝ) ^ n‖ at hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
    have hlt : (c : ℝ) * (n : ℝ) ^ k < (2 : ℝ) ^ n :=
      hn.trans_lt (by nlinarith [show 0 < (2 : ℝ) ^ n by positivity])
    have hltNat : c * n ^ k < 2 ^ n := by exact_mod_cast hlt
    have hpos := Nat.two_pow_pos n
    refine ⟨2 ^ n - 1, ?_⟩
    have hsize : (2 ^ n - 1).size ≤ n := Nat.size_le.mpr (by omega)
    rw [Nat.size_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ n)]
    exact lt_of_le_of_lt (by gcongr) hltNat
