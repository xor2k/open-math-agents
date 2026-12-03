import OMAStatements.S_arxiv_2201_03978

open OMA.S_arxiv_2201_03978
open scoped RealInnerProductSpace

namespace OMA.S_arxiv_2201_03978

lemma energy_inner_sub {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a b : V) :
    ⟪a - b, a⟫ = ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 + ‖a - b‖ ^ 2 / 2 := by
  have h := real_inner_self_eq_norm_sq (a - b)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  linear_combination h / 2

lemma energy_young (ν c x : ℝ) (hν : 0 < ν) :
    c * x ≤ ν / 2 * x ^ 2 + c ^ 2 / (2 * ν) := by
  apply sub_nonneg.mp
  calc
    0 ≤ (c - ν * x) ^ 2 / (2 * ν) := by positivity
    _ = ν / 2 * x ^ 2 + c ^ 2 / (2 * ν) - c * x := by
      field_simp [ne_of_gt hν]
      ring

end OMA.S_arxiv_2201_03978

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_03978.main := by
  intro X H G D _ _ _ _ _ _ _ _ velocity gradient divergence u transport force
    dualNorm k ν hk hν ε hε M hskew hdual hstep
  let E (m : ℕ) := ‖velocity (u m)‖ ^ 2 / 2
  let A (n : ℕ) := ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2
  let B (n : ℕ) := ‖gradient (u (n + 1))‖ ^ 2
  let C (n : ℕ) := k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2
  let F (n : ℕ) := k * force (n + 1) (u (n + 1))
  let Q (n : ℕ) := k / (2 * ν) * dualNorm (n + 1) ^ 2
  have hlocal (n : ℕ) (hn : n < M) :
      E (n + 1) + (A n + k * ν * B n + C n) = E n + F n := by
    have hs := hstep n hn (u (n + 1))
    rw [hskew, add_zero, energy_inner_sub, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hs
    change (E (n + 1) - E n + A n) / k + ν * B n +
      ‖divergence (u (n + 1))‖ ^ 2 / ε (n + 1) = force (n + 1) (u (n + 1)) at hs
    have hscaled :
        E (n + 1) - E n + A n + k * ν * B n + C n = F n := by
      calc
        _ = k * ((E (n + 1) - E n + A n) / k + ν * B n +
            ‖divergence (u (n + 1))‖ ^ 2 / ε (n + 1)) := by
          unfold C
          field_simp [ne_of_gt hk, ne_of_gt (hε (n + 1))]
        _ = F n := congrArg (fun x : ℝ => k * x) hs
    linear_combination hscaled
  have hbound (n : ℕ) : F n ≤ k * ν / 2 * B n + Q n := by
    have hf := ((hdual (n + 1)).1.2) (u (n + 1))
    calc
      F n ≤ k * (dualNorm (n + 1) * ‖gradient (u (n + 1))‖) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf) hk.le
      _ ≤ k * (ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 +
          dualNorm (n + 1) ^ 2 / (2 * ν)) :=
        mul_le_mul_of_nonneg_left (energy_young ν _ _ hν) hk.le
      _ = k * ν / 2 * B n + Q n := by
        unfold B Q
        ring
  have hlocal_le (n : ℕ) (hn : n < M) :
      E (n + 1) + (A n + k * ν / 2 * B n + C n) ≤ E n + Q n := by
    linear_combination (hlocal n hn) + (hbound n)
  have hsum (m : ℕ) (hm : m ≤ M) :
      E m + (∑ n ∈ Finset.range m, (A n + k * ν * B n + C n)) =
        E 0 + (∑ n ∈ Finset.range m, F n) ∧
      E m + (∑ n ∈ Finset.range m, (A n + k * ν / 2 * B n + C n)) ≤
        E 0 + (∑ n ∈ Finset.range m, Q n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hn : m < M := hm
      obtain ⟨heq, hle⟩ := ih (Nat.le_of_lt hn)
      simp only [Finset.sum_range_succ]
      constructor
      · linear_combination heq + hlocal m hn
      · linear_combination hle + hlocal_le m hn
  exact hsum M le_rfl
