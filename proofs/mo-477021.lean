import OMAStatements.S_mo_477021

/-- Differences of indices in a convergent subsequence give simultaneous returns
arbitrarily close to integer vectors. -/
private theorem simultaneous_return {n : ℕ} (x : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (B : ℕ) : ∃ q : ℕ, B < q ∧ ∀ k, ∃ z : ℤ, |(q : ℝ) * x k - z| < ε := by
  let f (m : ℕ) (k : Fin n) : ℝ := Int.fract ((m : ℝ) * x k)
  have hc : IsCompact {y : Fin n → ℝ | ∀ k, y k ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨_, _, a, ha, hlim⟩ := hc.tendsto_subseq (x := f)
    (fun m k => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq ε hε
  let j := a N + B + 1
  have hj : N ≤ j := le_trans (ha.id_le N) (by dsimp [j]; omega)
  have hq : B < a j - a N := by
    have h : a N + B + 1 ≤ a j := ha.id_le j
    omega
  refine ⟨a j - a N, hq, fun k => ⟨⌊(a j : ℝ) * x k⌋ - ⌊(a N : ℝ) * x k⌋, ?_⟩⟩
  have h := (dist_pi_lt_iff hε).mp (hN j hj) k
  change dist (f (a j) k) (f (a N) k) < ε at h
  rw [Real.dist_eq] at h
  dsimp only [f, Int.fract] at h
  rw [Nat.cast_sub (ha.monotone hj), Int.cast_sub]
  convert h using 2
  ring

theorem OMA.solution : type_of% @OMA.S_mo_477021.main := by
  classical
  intro n x hx
  let gap (k : Fin n) : ℝ :=
    if x k = 0 ∨ x k = 1 then 1 else min (x k) (1 - x k)
  have gap_pos (k : Fin n) : 0 < gap k := by
    by_cases h : x k = 0 ∨ x k = 1
    · simp [gap, h]
    · have h₀ : 0 < x k := lt_of_le_of_ne (hx k).1 (fun e => h (Or.inl e.symm))
      have h₁ : x k < 1 := lt_of_le_of_ne (hx k).2 (fun e => h (Or.inr e))
      simpa [gap, h, lt_min_iff] using And.intro h₀ (sub_pos.mpr h₁)
  let gaps : Finset ℝ := insert 1 (Finset.univ.image gap)
  have h_one : (1 : ℝ) ∈ gaps := Finset.mem_insert_self _ _
  let δ := gaps.min' ⟨1, h_one⟩
  have hδmem : δ ∈ gaps := Finset.min'_mem _ _
  have hδpos : 0 < δ := by
    rcases Finset.mem_insert.mp hδmem with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact gap_pos k
  have hδ_one : δ ≤ 1 := gaps.min'_le _ h_one
  have hδ_gap (k : Fin n) : δ ≤ gap k :=
    gaps.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap (Finset.mem_univ k)))
  refine ⟨δ / 2, by positivity, Set.infinite_of_forall_exists_gt ?_⟩
  intro B
  obtain ⟨q, hq, hreturn⟩ := simultaneous_return x (show 0 < δ / 2 by positivity) B
  have hL : 0 < q + 1 := Nat.succ_pos _
  refine ⟨q + 1, ⟨hL, ?_⟩, by omega⟩
  intro k l hl
  have hLreal : 0 < ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hL
  have hl₀ : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
  have hl₁ : (l : ℝ) ≤ q := by
    exact_mod_cast (show l ≤ q from (Finset.mem_Icc.mp hl).2)
  rw [div_le_iff₀ hLreal]
  suffices h : δ / 2 ≤ |x k * ((q : ℝ) + 1) - l| by
    refine h.trans_eq ?_
    have hscale : x k * ((q : ℝ) + 1) - l =
        (x k - (l : ℝ) / ↑(q + 1)) * ↑(q + 1) := by
      rw [sub_mul, div_mul_cancel₀ _ hLreal.ne', Nat.cast_add, Nat.cast_one]
    rw [hscale, abs_mul, abs_of_pos hLreal]
  by_cases h₀ : x k = 0
  · rw [h₀, zero_mul, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  by_cases h₁ : x k = 1
  · rw [h₁, one_mul]
    have := le_abs_self ((q : ℝ) + 1 - l)
    linarith
  have hgap := hδ_gap k
  simp only [gap, h₀, h₁, or_self, if_false, le_min_iff] at hgap
  obtain ⟨z, hz⟩ := hreturn k
  let t : ℤ := (l : ℤ) - z
  have heq : x k * ((q : ℝ) + 1) - l =
      (x k - (t : ℝ)) + ((q : ℝ) * x k - z) := by
    dsimp [t]
    push_cast
    ring
  rw [heq]
  rcases le_or_gt t 0 with ht | ht
  · have ht' : (t : ℝ) ≤ 0 := by exact_mod_cast ht
    have := le_abs_self (x k - (t : ℝ) + ((q : ℝ) * x k - z))
    linarith [(abs_lt.mp hz).1, hgap.1]
  · have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have := neg_le_abs (x k - (t : ℝ) + ((q : ℝ) * x k - z))
    linarith [(abs_lt.mp hz).2, hgap.2]
