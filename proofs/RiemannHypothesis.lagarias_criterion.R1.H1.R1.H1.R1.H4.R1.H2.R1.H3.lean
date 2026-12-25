import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H2_R1

-- Credit: @Marwangasser1
-- Proof of H3: split the finite prime sum at s and bound each minimum on its range.

theorem OMA.solution :
    OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro H s b hH hs hsb hden
  have hlogH_pos : 0 < Real.log H := Real.log_pos hH
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs
  have hHlogH_pos : 0 < H * Real.log H := mul_pos (by linarith) hlogH_pos
  have hs2logs_pos : 0 < s ^ 2 * Real.log s := mul_pos (by positivity) hlogs_pos
  have hsb_floor : ⌊s⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hsb
  have hdisj : Disjoint (Nat.primesLE ⌊s⌋₊) ((Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have hunion :
      Nat.primesLE ⌊b⌋₊ =
        Nat.primesLE ⌊s⌋₊ ∪ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · intro ⟨hle, hp⟩
      rcases le_or_gt p ⌊s⌋₊ with h | h
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨⟨h, hle⟩, hp⟩
    · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩)
      · exact ⟨hle.trans hsb_floor, hp⟩
      · exact ⟨hle, hp⟩
  have htheta : Chebyshev.theta s = ∑ p ∈ Nat.primesLE ⌊s⌋₊, Real.log (p : ℝ) := by
    rw [Chebyshev.theta]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.pos, hle⟩, hp⟩⟩
  rw [hunion, Finset.sum_union hdisj]
  have hpart1 :
      Chebyshev.theta s / (s ^ 2 * Real.log s) ≤
        ∑ p ∈ Nat.primesLE ⌊s⌋₊, min (Real.log p / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2) := by
    rw [htheta, Finset.sum_div]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp_le_fl, hp_prime⟩ := Nat.mem_primesLE.mp hp
    have hp_le_s : (p : ℝ) ≤ s := (Nat.le_floor_iff (by linarith)).mp hp_le_fl
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
    have hp_pos : (0 : ℝ) < p := by linarith
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_gt1.le
    refine le_min ?_ ?_
    · exact div_le_div_of_nonneg_left hlogp_nonneg hHlogH_pos hden
    · rw [inv_pow, ← one_div, div_le_div_iff₀ hs2logs_pos (sq_pos_of_pos hp_pos), one_mul]
      have h1 : (p : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
      have h2 : Real.log (p : ℝ) ≤ Real.log s := Real.log_le_log hp_pos hp_le_s
      nlinarith
  have hpart2 :
      ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 ≤
        ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime,
          min (Real.log p / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp_Ioc, _⟩ := Finset.mem_filter.mp hp
    have hs_lt_p : s < (p : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hp_Ioc).1
    have hp_pos : (0 : ℝ) < p := by linarith
    refine le_min ?_ le_rfl
    rw [inv_pow, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hp_pos) hHlogH_pos, one_mul]
    have h1 : s ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
    have h2 : Real.log s ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hs_lt_p.le
    nlinarith
  exact add_le_add hpart1 hpart2
