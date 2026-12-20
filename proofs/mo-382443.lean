import OMAStatements.S_mo_382443
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_382443.main := by
  intro k scale center r hs hst hr
  have key : ∀ (c : OMA.S_mo_382443.coordinateDomain k) (r : ℝ), 0 < r →
      OMA.S_mo_382443.thurstonMeasure k scale (OMA.S_mo_382443.ball k c r) =
        scale * (ENNReal.ofReal (2 * r) ^ k *
          ∏ i, ENNReal.ofReal (r + min r (c.val (Sum.inl i)))) := by
    intro c r hr
    obtain ⟨c, hc⟩ := c
    simp only [OMA.S_mo_382443.thurstonMeasure, Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_eq_self _ (fun x hx => hx.1)]
    congr 1
    let I : Fin k ⊕ Fin k → Set ℝ := Sum.elim
      (fun i => Set.Icc (max 0 (c (Sum.inl i) - r)) (c (Sum.inl i) + r))
      (fun i => Set.Icc (c (Sum.inr i) - r) (c (Sum.inr i) + r))
    let J : Fin k ⊕ Fin k → Set ℝ := Sum.elim
      (fun i => Set.Ioc (max 0 (c (Sum.inl i) - r)) (c (Sum.inl i) + r))
      (fun i => Set.Icc (c (Sum.inr i) - r) (c (Sum.inr i) + r))
    have hnorm : ∀ x : OMA.S_mo_382443.Coordinates k,
        ‖x - c‖ ≤ r ↔ ∀ j, |x j - c j| ≤ r := by
      intro x
      rw [pi_norm_le_iff_of_nonneg hr.le]
      simp [Real.norm_eq_abs]
    have h1 : OMA.S_mo_382443.ball k ⟨c, hc⟩ r ⊆ Set.pi Set.univ I := by
      intro x ⟨hx, hn⟩
      rw [hnorm] at hn
      intro j _
      rcases j with i | i
      · have := hn (Sum.inl i); have := (hx i).1
        simp only [I, Sum.elim_inl, Set.mem_Icc, max_le_iff]
        rw [abs_le] at *; constructor <;> [constructor; skip] <;> linarith
      · have := hn (Sum.inr i)
        simp only [I, Sum.elim_inr, Set.mem_Icc]
        rw [abs_le] at *; constructor <;> linarith
    have h2 : Set.pi Set.univ J ⊆ OMA.S_mo_382443.ball k ⟨c, hc⟩ r := by
      intro x hx
      refine ⟨fun i => ?_, ?_⟩
      · have := hx (Sum.inl i) (Set.mem_univ _)
        simp only [J, Sum.elim_inl, Set.mem_Ioc, max_lt_iff] at this
        exact ⟨by linarith, fun h => by linarith⟩
      · rw [hnorm]
        intro j
        rcases j with i | i
        · have := hx (Sum.inl i) (Set.mem_univ _)
          simp only [J, Sum.elim_inl, Set.mem_Ioc, max_lt_iff] at this
          rw [abs_le]; constructor <;> linarith
        · have := hx (Sum.inr i) (Set.mem_univ _)
          simp only [J, Sum.elim_inr, Set.mem_Icc] at this
          rw [abs_le]; constructor <;> linarith
    have hlen : ∀ i : Fin k, c (Sum.inl i) + r - max 0 (c (Sum.inl i) - r)
        = r + min r (c (Sum.inl i)) := by
      intro i
      have := (hc i).1
      rcases le_total r (c (Sum.inl i)) with h | h
      · rw [max_eq_right (by linarith), min_eq_left h]; ring
      · rw [max_eq_left (by linarith), min_eq_right h]; ring
    have hlen2 : ∀ i : Fin k, c (Sum.inr i) + r - (c (Sum.inr i) - r) = 2 * r := by
      intro i; ring
    have e1 : volume (Set.pi Set.univ I) = ENNReal.ofReal (2 * r) ^ k *
          ∏ i, ENNReal.ofReal (r + min r (c (Sum.inl i))) := by
      rw [volume_pi_pi, Fintype.prod_sum_type]
      simp only [I, Sum.elim_inl, Sum.elim_inr, Real.volume_Icc, hlen, hlen2]
      rw [mul_comm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e2 : volume (Set.pi Set.univ J) = ENNReal.ofReal (2 * r) ^ k *
          ∏ i, ENNReal.ofReal (r + min r (c (Sum.inl i))) := by
      rw [volume_pi_pi, Fintype.prod_sum_type]
      simp only [J, Sum.elim_inl, Sum.elim_inr, Real.volume_Icc, Real.volume_Ioc, hlen, hlen2]
      rw [mul_comm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact le_antisymm (e1 ▸ measure_mono h1) (e2 ▸ measure_mono h2)
  refine ⟨by rw [key center r hr, mul_assoc], ?_⟩
  rw [key center r hr, key _ 1 one_pos]
  simp only [OMA.S_mo_382443.zeroCenter, Pi.zero_apply, min_self, add_zero]
  have : ENNReal.ofReal (2 * r) = ENNReal.ofReal 2 * ENNReal.ofReal r :=
    ENNReal.ofReal_mul (by norm_num)
  rw [this, mul_pow]
  simp
  ring
