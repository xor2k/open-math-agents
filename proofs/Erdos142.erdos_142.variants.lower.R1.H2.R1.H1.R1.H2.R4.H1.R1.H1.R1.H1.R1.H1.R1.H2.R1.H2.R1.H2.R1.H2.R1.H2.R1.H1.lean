import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The positive correlation bound after removing the normalization by (a). -/
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ p P ε a f φ v b hε ha hφ hv hgap
  have ha_pos := (Real.exp_pos (-p)).trans_le ha
  cases b
  · have hnonpos :
        (𝔼 z, (1 - (1 + ε)) * v z) ≤ 0 := by
      calc
        (𝔼 z, (1 - (1 + ε)) * v z) ≤ (𝔼 _z : ZMod N, (0 : ℝ)) :=
          Finset.expect_le_expect fun z _ => mul_nonpos_of_nonpos_of_nonneg (by linarith) (hv z)
        _ = 0 := by simp
    exact ((Real.exp_pos (-P)).not_ge (hgap.le.trans hnonpos)).elim
  · change Real.exp (-P) < (𝔼 z, (1 + φ z * (f z / a - 1) - (1 + ε)) * v z) at hgap
    calc
      Real.exp (-(p + P)) = Real.exp (-p) * Real.exp (-P) := by
        rw [neg_add, Real.exp_add]
      _ ≤ a * Real.exp (-P) := mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
      _ ≤ a * (𝔼 z, (1 + φ z * (f z / a - 1) - (1 + ε)) * v z) :=
        mul_le_mul_of_nonneg_left hgap.le ha_pos.le
      _ = 𝔼 z, a * ((1 + φ z * (f z / a - 1) - (1 + ε)) * v z) :=
        Finset.mul_expect _ _ _
      _ ≤ 𝔼 z, (f z - (1 + ε) * a) * (φ z * v z) := by
        apply Finset.expect_le_expect
        intro z _
        have hslack : 0 ≤ a * ε * (1 - φ z) * v z :=
          mul_nonneg (mul_nonneg (mul_nonneg ha_pos.le hε) (sub_nonneg.mpr (hφ z).2)) (hv z)
        have hdiff :
            (f z - (1 + ε) * a) * (φ z * v z) -
                a * ((1 + φ z * (f z / a - 1) - (1 + ε)) * v z) =
              a * ε * (1 - φ z) * v z := by
          field_simp [ha_pos.ne']
          ring
        exact sub_nonneg.mp (hdiff.symm ▸ hslack)
