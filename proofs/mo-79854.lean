import OMAStatements.S_mo_79854
import Mathlib

/-! The entries of `M = dist / N` lie in `[0, D/N]`; by induction the entries of `M^(k+1)` lie in
`[0, D^(k+1)/N]`. So the trace of `M^(p+1)` is in `[0, D^(p+1)]`, and the normalized trace is
at most `D^(p+1)/N`, uniformly in the sample. Hence the expectation tends to `0`. -/

namespace OMA.P79854
open MeasureTheory Filter
open scoped Topology

lemma pow_entries {N : ℕ} (hN : 0 < N) (D : ℝ) (hD : 0 ≤ D) (M : Matrix (Fin N) (Fin N) ℝ)
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ D / N) (k : ℕ) :
    ∀ i j, 0 ≤ (M ^ (k + 1)) i j ∧ (M ^ (k + 1)) i j ≤ D ^ (k + 1) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  induction k with
  | zero => intro i j; simpa using ⟨h0 i j, h1 i j⟩
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l).1 (h0 l j)
    · calc ∑ l, (M ^ (k + 1)) i l * M l j
          ≤ ∑ _l : Fin N, (D ^ (k + 1) / N) * (D / N) :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul (ih i l).2 (h1 l j) (h0 l j) (by positivity)
        _ = D ^ (k + 1 + 1) / N := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
            ring

end OMA.P79854

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p _hint
  have hbound : ∀ n : ℕ, ∀ ω, ‖((OMA.S_mo_79854.scaled (sample ω) (n+1))^(p+1)).trace /
      ((n+1 : ℕ) : ℝ)‖ ≤ D ^ (p + 1) / ((n : ℝ) + 1) := by
    intro n ω
    have hN : 0 < n + 1 := Nat.succ_pos n
    have hNr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
    have hent := OMA.P79854.pow_entries hN D hD (OMA.S_mo_79854.scaled (sample ω) (n+1))
      (fun i j => by
        unfold OMA.S_mo_79854.scaled
        exact div_nonneg dist_nonneg hNr.le)
      (fun i j => by
        unfold OMA.S_mo_79854.scaled
        exact div_le_div_of_nonneg_right (diam _ _) hNr.le) p
    have htr0 : 0 ≤ ((OMA.S_mo_79854.scaled (sample ω) (n+1))^(p+1)).trace :=
      Finset.sum_nonneg fun i _ => (hent i i).1
    have htr1 : ((OMA.S_mo_79854.scaled (sample ω) (n+1))^(p+1)).trace ≤ D ^ (p + 1) := by
      unfold Matrix.trace
      calc _ ≤ ∑ _i : Fin (n + 1), D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun i _ => (hent i i).2
        _ = D ^ (p + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    rw [Real.norm_of_nonneg (div_nonneg htr0 hNr.le)]
    push_cast at hNr ⊢
    exact div_le_div_of_nonneg_right htr1 hNr.le
  refine squeeze_zero_norm (a := fun n : ℕ => D ^ (p + 1) / ((n : ℝ) + 1)) (fun n => ?_) ?_
  · have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (C := D ^ (p + 1) / ((n : ℝ) + 1))
      (f := fun ω => ((OMA.S_mo_79854.scaled (sample ω) (n+1))^(p+1)).trace / ((n+1 : ℕ) : ℝ))
      (Filter.Eventually.of_forall (hbound n))
    simpa using this
  · exact Filter.Tendsto.div_atTop tendsto_const_nhds
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
