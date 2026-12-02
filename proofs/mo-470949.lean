import OMAStatements.S_mo_470949

theorem OMA.solution : type_of% @OMA.S_mo_470949.main := by
  intro α hα n
  let shift (b : Bool) : ℝ := if b then 3 / 2 else 1
  let base (bits : Fin n → Bool) (i : Fin n) : ℝ := (i.val : ℝ) + shift (bits i)
  let spectrum (bits : Fin n → Bool) (i : Fin n) := base bits i ^ (-α)
  have hneg : -α < 0 := neg_neg_of_pos hα
  have hbase (bits : Fin n → Bool) (i : Fin n) :
      (i.val : ℝ) + 1 ≤ base bits i ∧ base bits i ≤ (i.val : ℝ) + 3 / 2 := by
    dsimp [base, shift]
    split <;> constructor <;> linarith
  have hpos (bits : Fin n → Bool) (i : Fin n) : 0 < base bits i :=
    lt_of_lt_of_le (by positivity) (hbase bits i).1
  refine ⟨fun bits => Matrix.diagonal (spectrum bits), spectrum, ?_, ?_⟩
  · intro f g hfg
    funext i
    have he := congrFun (Matrix.diagonal_injective hfg) i
    have hb := (Real.rpow_left_inj (hpos f i).le (hpos g i).le (ne_of_lt hneg)).mp he
    have hs : shift (f i) = shift (g i) := add_left_cancel hb
    cases hf : f i <;> cases hg : g i <;> norm_num [shift, hf, hg] at hs <;> rfl
  · intro bits
    refine ⟨Matrix.PosSemidef.diagonal (fun i => (Real.rpow_pos_of_pos (hpos bits i) _).le),
      ?_, Matrix.charpoly_diagonal _, ?_⟩
    · intro i j hij
      have hgap : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (show i.val < j.val from hij))
      exact Real.rpow_lt_rpow_of_neg (hpos bits i)
        (by linarith [(hbase bits i).2, (hbase bits j).1]) hneg
    · intro i
      refine ⟨?_, Real.rpow_le_rpow_of_nonpos (by positivity) (hbase bits i).1 hneg.le⟩
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ (i.val : ℝ) + 1)]
      exact Real.rpow_le_rpow_of_nonpos (hpos bits i)
        (by linarith [(hbase bits i).2, Nat.cast_nonneg (α := ℝ) i.val]) hneg.le
