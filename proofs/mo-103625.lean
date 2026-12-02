import OMAStatements.S_mo_103625
import Mathlib

namespace H103625
open OMA.S_mo_103625
lemma two_cases (n : ℤ) (hn : n ≠ 0) : 2 ≤ (2:ℝ) ^ n ∨ (2:ℝ) ^ n ≤ 1 / 2 := by
  rcases lt_or_gt_of_ne hn with h | h
  · right
    have := zpow_le_zpow_right₀ (a := (2:ℝ)) (by norm_num) (show n ≤ -1 by omega)
    simpa using this
  · left
    have := zpow_le_zpow_right₀ (a := (2:ℝ)) (by norm_num) (show (1:ℤ) ≤ n by omega)
    simpa using this
lemma ratio (s t c : ℝ) (hc : 0 < c) (ht : 0 < t) (h1 : abs (s - c) < c / 4) (h2 : abs (t * s - c) < c / 4) :
    ¬ (2 ≤ t ∨ t ≤ 1 / 2) := by
  rw [abs_lt] at h1 h2
  rintro (h | h) <;> nlinarith
lemma wander (p : ℝ × ℝ) (hp : p ≠ 0) : ∃ U ∈ nhds p,
    {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ U}.Finite := by
  obtain ⟨a, b⟩ := p
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by rintro rfl; exact hp (by simp [ha])
    have hc : 0 < |b| := abs_pos.mpr hb
    refine ⟨{z : ℝ × ℝ | abs (z.2 * (SignType.sign b : ℝ) - abs b) < abs b / 4}, ?_, ?_⟩
    · apply IsOpen.mem_nhds
      · exact isOpen_lt (by fun_prop) continuous_const
      · simp [abs_mul_sign]; positivity
    · apply (Set.finite_singleton (0:ℤ)).subset
      rintro n ⟨z, hz, -, hF⟩
      by_contra hn
      have hn0 : n ≠ 0 := fun h => hn (by simp [h])
      apply ratio (z.2 * (SignType.sign b : ℝ)) ((2:ℝ) ^ n) (abs b) hc (by positivity) hz (by simpa [F, mul_assoc] using hF)
      exact two_cases n hn0
  · have hc : 0 < |a| := abs_pos.mpr ha
    refine ⟨{z : ℝ × ℝ | abs (z.1 * (SignType.sign a : ℝ) - abs a) < abs a / 4}, ?_, ?_⟩
    · apply IsOpen.mem_nhds
      · exact isOpen_lt (by fun_prop) continuous_const
      · simp [abs_mul_sign]; positivity
    · apply (Set.finite_singleton (0:ℤ)).subset
      rintro n ⟨z, hz, -, hF⟩
      by_contra hn
      have hn0 : n ≠ 0 := fun h => hn (by simp [h])
      have hn' : -n ≠ 0 := by omega
      apply ratio (z.1 * (SignType.sign a : ℝ)) ((2:ℝ) ^ (-n)) (abs a) hc (by positivity) hz
      · simp only [F, Set.mem_setOf_eq] at hF
        rw [zpow_neg]; convert hF using 3; ring
      exact two_cases _ hn'
lemma notpd : ∀ U ∈ nhds ((1:ℝ), (0:ℝ)), ∀ V ∈ nhds ((0:ℝ), (1:ℝ)),
    {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ V}.Infinite := by
  intro U hU V hV
  obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hVδ⟩ := Metric.mem_nhds_iff.mp hV
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (lt_min hε hδ) (show (1/2:ℝ) < 1 by norm_num)
  set k : ℕ := k0 + B.toNat + 1
  have hk : ((1:ℝ)/2) ^ k < min ε δ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hk0
  rw [one_div_pow] at hk
  have hpos : (0:ℝ) < 1 / 2 ^ k := by positivity
  have hkε := lt_of_lt_of_le hk (min_le_left _ _)
  have hkδ := lt_of_lt_of_le hk (min_le_right _ _)
  have hkB : ¬ ((k:ℤ) ≤ B) := by omega
  apply hkB; apply hB
  refine ⟨((1:ℝ), 1 / 2 ^ k), hUε ?_, ?_, hVδ ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    simp only [sub_self, abs_zero, sub_zero, abs_of_pos hpos]
    exact ⟨hε, hkε⟩
  · intro h; have := congrArg Prod.fst h; simp at this
  · have e : F (k:ℤ) ((1:ℝ), 1 / 2 ^ k) = (1 / 2 ^ k, 1) := by
      simp only [F, zpow_natCast]; ext <;> simp
    rw [e, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    simp only [sub_self, abs_zero, sub_zero, abs_of_pos hpos]
    exact ⟨hkδ, hδ⟩
end H103625
open H103625 in
theorem OMA.solution : type_of% @OMA.S_mo_103625.main :=
  ⟨wander, (1, 0), (0, 1), by simp, by simp, notpd⟩
