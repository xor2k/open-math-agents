import OMAStatements.S_mo_107981
open OMA.S_mo_107981

lemma OMA.mo107981_root (a b t : ℝ) (ha : a ≠ 0)
    (ht : t ^ 2 = 1 - 4 * a * b) :
    (1 + t) / (2 * a) = b + a * ((1 + t) / (2 * a)) ^ 2 := by
  have hz : 1 - t ^ 2 - 4 * a * b = 0 := by
    rw [ht]
    ring
  apply sub_eq_zero.mp
  calc
    (1 + t) / (2 * a) - (b + a * ((1 + t) / (2 * a)) ^ 2) =
        (1 - t ^ 2 - 4 * a * b) / (4 * a) := by
      field_simp [ha] <;> ring
    _ = 0 := by rw [hz, zero_div]

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hdisc
  let d := Real.sqrt (1 - 4 * p * q * s ^ 2)
  have hd : d ^ 2 = 1 - 4 * (q * s) * (p * s) := by
    calc
      d ^ 2 = 1 - 4 * p * q * s ^ 2 := Real.sq_sqrt hdisc
      _ = 1 - 4 * (q * s) * (p * s) := by ring
  have hneg : (-d) ^ 2 = 1 - 4 * (q * s) * (p * s) := by
    rw [neg_sq, hd]
  have hlo : (1 - d) / (2 * (q * s)) =
      p * s + q * s * ((1 - d) / (2 * (q * s))) ^ 2 := by
    simpa only [sub_eq_add_neg] using
      OMA.mo107981_root (q * s) (p * s) (-d) hqs.ne' hneg
  have hhi := OMA.mo107981_root (q * s) (p * s) d hqs.ne' hd
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hord : (1 - d) / (2 * (q * s)) ≤ (1 + d) / (2 * (q * s)) := by
    apply div_le_div_of_nonneg_right
    · linarith
    · exact mul_nonneg (by norm_num) hqs.le
  dsimp only
  rw [show (2 : ℝ) * q * s = 2 * (q * s) by ring]
  exact ⟨hlo, hhi, hord⟩
