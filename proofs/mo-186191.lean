import OMAStatements.S_mo_186191
import Mathlib

namespace OMA.S_mo_186191.Aux
open MeasureTheory ProbabilityTheory

lemma cov_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X X' Y Y' : Ω → ℝ}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') : cov[X, Y; μ] = cov[X', Y'; μ] := by
  unfold covariance
  have h1 : μ[X] = μ[X'] := integral_congr_ae hX
  have h2 : μ[Y] = μ[Y'] := integral_congr_ae hY
  rw [h1, h2]
  apply integral_congr_ae
  filter_upwards [hX, hY] with ω a b
  simp [a, b]

set_option maxHeartbeats 1000000 in
theorem key (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Lp ℝ 2 μ) (Z : Lp ℝ 2 μ) (s : Finset Ω)
    (hs : ∀ a ∈ s, MeasurableSet ({a} : Set Ω))
    (hZ : ∀ᵐ ω ∂μ, Z ω ≠ 0 → ω ∈ s) :
    (∀ i : ℕ, MemLp (fun ω => Z ω * X i ω) 2 μ) ∧
    ∀ m : ℕ, (Matrix.of fun i j : Fin m =>
      covariance (fun ω => Z ω * X i.val ω) (fun ω => Z ω * X j.val ω) μ).rank ≤ s.card := by
  classical
  set ind : Ω → Ω → ℝ := fun a => Set.indicator {a} (fun _ => (1:ℝ)) with hind
  set c : ℕ → Ω → ℝ := fun i a => Z a * X i a with hc
  have hindL : ∀ a ∈ s, MemLp (ind a) 2 μ := fun a ha =>
    (memLp_const (1:ℝ)).indicator (hs a ha)
  have hae : ∀ i, (fun ω => Z ω * X i ω) =ᵐ[μ] fun ω => ∑ a ∈ s, c i a * ind a ω := by
    intro i
    filter_upwards [hZ] with ω hω
    by_cases h : ω ∈ s
    · rw [Finset.sum_eq_single ω]
      · simp [hind, hc]
      · intro b _ hb
        simp [hind, Set.indicator, Ne.symm hb]
      · intro h'; exact absurd h h'
    · have : Z ω = 0 := by
        by_contra hne; exact h (hω hne)
      rw [this, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      have : ω ≠ a := fun e => h (e ▸ ha)
      simp [hind, Set.indicator, this]
  have hgL : ∀ i, MemLp (fun ω => ∑ a ∈ s, c i a * ind a ω) 2 μ := by
    intro i
    have := memLp_finsetSum' (p := 2) (μ := μ) s (f := fun a => fun ω => c i a * ind a ω)
      (fun a ha => (hindL a ha).const_mul (c i a))
    have e : (fun ω => ∑ a ∈ s, c i a * ind a ω) = ∑ a ∈ s, fun ω => c i a * ind a ω := by
      ext ω; simp [Finset.sum_apply]
    rw [e]; exact this
  have hfL : ∀ i, MemLp (fun ω => Z ω * X i ω) 2 μ := fun i => (hgL i).ae_eq (hae i).symm
  refine ⟨hfL, ?_⟩
  intro m
  set K : s → s → ℝ := fun a b => cov[ind a, ind b; μ] with hK
  have hentry : ∀ i j : ℕ, covariance (fun ω => Z ω * X i ω) (fun ω => Z ω * X j ω) μ
      = ∑ a : s, ∑ b : s, c i a * (K a b * c j b) := by
    intro i j
    rw [cov_congr (hae i) (hae j)]
    rw [covariance_fun_sum_fun_sum' (fun a ha => (hindL a ha).const_mul (c i a))
      (fun a ha => (hindL a ha).const_mul (c j a))]
    rw [← Finset.sum_coe_sort s]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_coe_sort s]
    apply Finset.sum_congr rfl; intro b _
    rw [covariance_const_mul_left, covariance_const_mul_right]
    simp only [hK]; ring
  set C : Matrix (Fin m) s ℝ := Matrix.of fun i a => c i.val a.1 with hC
  set Km : Matrix s s ℝ := Matrix.of K with hKm
  have hM : (Matrix.of fun i j : Fin m =>
      covariance (fun ω => Z ω * X i.val ω) (fun ω => Z ω * X j.val ω) μ) = C * Km * C.transpose := by
    ext i j
    simp only [Matrix.of_apply, hentry, Matrix.mul_apply, Matrix.transpose_apply, hC, hKm]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  rw [hM]
  have h1 := Matrix.rank_mul_le_left (C * Km) C.transpose
  have h2 := Matrix.rank_mul_le_left C Km
  have h3 := Matrix.rank_le_card_width C
  have h4 : Fintype.card s = s.card := Fintype.card_coe s
  omega

end OMA.S_mo_186191.Aux

theorem OMA.solution : type_of% @OMA.S_mo_186191.main := by
  intro Ω _ μ _ X Z s hs hZ
  exact OMA.S_mo_186191.Aux.key Ω μ (fun i => X i) Z s hs hZ
