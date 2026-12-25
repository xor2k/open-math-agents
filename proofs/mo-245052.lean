import OMAStatements.S_mo_245052

open OMA.S_mo_245052

theorem OMA.solution : type_of% @OMA.S_mo_245052.main := by
  intro p hp
  let C : Subring (ℕ → ℤ) :=
    { carrier := {φ | Compat p φ}
      zero_mem' := fun j => by simp
      one_mem' := fun j => by simp
      add_mem' := by
        intro φ ψ hφ hψ j
        have e : (φ + ψ) (j + 1) - (φ + ψ) j = (φ (j + 1) - φ j) + (ψ (j + 1) - ψ j) := by
          simp only [Pi.add_apply]
          ring
        rw [e]
        exact dvd_add (hφ j) (hψ j)
      neg_mem' := by
        intro φ hφ j
        have e : (-φ) (j + 1) - (-φ) j = -(φ (j + 1) - φ j) := by
          simp only [Pi.neg_apply]
          ring
        rw [e]
        exact dvd_neg.mpr (hφ j)
      mul_mem' := by
        intro φ ψ hφ hψ j
        have e : (φ * ψ) (j + 1) - (φ * ψ) j
            = φ (j + 1) * (ψ (j + 1) - ψ j) + (φ (j + 1) - φ j) * ψ j := by
          simp only [Pi.mul_apply]
          ring
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_right (hψ j) (φ (j + 1)))
          (dvd_mul_of_dvd_left (hφ j) (ψ j)) }
  have stab2 : ∀ φ ψ : ℕ → ℤ, Stable φ → Stable ψ →
      ∃ N, ∀ j, N ≤ j → φ j = φ N ∧ ψ j = ψ N := by
    rintro φ ψ ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun j hj => ⟨?_, ?_⟩⟩
    · rw [hN j (le_trans (le_max_left _ _) hj), hN _ (le_max_left _ _)]
    · rw [hM j (le_trans (le_max_right _ _) hj), hM _ (le_max_right _ _)]
  let F : Subring (ℕ → ℤ) :=
    { carrier := {φ | Compat p φ ∧ Stable φ}
      zero_mem' := ⟨C.zero_mem, 0, fun _ _ => rfl⟩
      one_mem' := ⟨C.one_mem, 0, fun _ _ => rfl⟩
      add_mem' := by
        rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
        obtain ⟨N, hN⟩ := stab2 φ ψ h2 h4
        refine ⟨C.add_mem h1 h3, N, fun j hj => ?_⟩
        simp only [Pi.add_apply, (hN j hj).1, (hN j hj).2]
      neg_mem' := by
        rintro φ ⟨h1, N, hN⟩
        refine ⟨C.neg_mem h1, N, fun j hj => ?_⟩
        simp only [Pi.neg_apply, hN j hj]
      mul_mem' := by
        rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
        obtain ⟨N, hN⟩ := stab2 φ ψ h2 h4
        refine ⟨C.mul_mem h1 h3, N, fun j hj => ?_⟩
        simp only [Pi.mul_apply, (hN j hj).1, (hN j hj).2] }
  have hp0 : ∀ k, (p : ℤ) ^ k ≠ 0 := fun k => pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
  refine ⟨C, F, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro φ hφ
    change Compat p φ at hφ
    choose c hc using hφ
    let a : ℕ → ℤ := fun k => Nat.casesOn k (φ 0) c
    have ha : ∀ j, φ j = ∑ k ∈ Finset.range (j + 1), a k * (p : ℤ) ^ k := by
      intro j
      induction j with
      | zero => simp [a]
      | succ j ih =>
          rw [Finset.sum_range_succ, ← ih]
          have := hc j
          change φ (j + 1) = φ j + c j * (p : ℤ) ^ (j + 1)
          rw [mul_comm, ← this]
          ring
    refine ⟨a, ha, fun b hb => ?_⟩
    funext k
    have key : ∀ j, b j * (p : ℤ) ^ j = a j * (p : ℤ) ^ j := by
      intro j
      cases j with
      | zero =>
          have h1 := hb 0
          have h2 := ha 0
          simp only [zero_add, Finset.sum_range_one] at h1 h2
          rw [← h1, ← h2]
      | succ j =>
          have h1 := hb (j + 1)
          have h2 := ha (j + 1)
          rw [Finset.sum_range_succ, ← hb j] at h1
          rw [Finset.sum_range_succ, ← ha j] at h2
          linarith
    exact mul_right_cancel₀ (hp0 k) (key k)
  · intro φ hφ N
    change Compat p φ at hφ
    refine ⟨fun j => φ (min j N), ⟨?_, N, ?_⟩, ?_⟩
    · intro j
      by_cases h : j < N
      · simp only [min_eq_left (le_of_lt h), min_eq_left (Nat.succ_le_of_lt h)]
        exact hφ j
      · have h1 : min j N = N := min_eq_right (by omega)
        have h2 : min (j + 1) N = N := min_eq_right (by omega)
        simp [h1, h2]
    · intro j hj
      simp only [min_eq_right hj, min_self]
    · intro j hj
      simp only [min_eq_left hj]
  · refine lt_of_le_of_ne (fun φ h => h.1) (fun h => ?_)
    let φ : ℕ → ℤ := fun j => ∑ k ∈ Finset.range (j + 1), (p : ℤ) ^ k
    have hstep : ∀ j, φ (j + 1) - φ j = (p : ℤ) ^ (j + 1) := by
      intro j
      simp only [φ]
      rw [Finset.sum_range_succ _ (j + 1)]
      ring
    have hC : φ ∈ C := fun j => by rw [hstep]
    rw [← h] at hC
    obtain ⟨_, N, hN⟩ := hC
    have := hstep N
    rw [hN (N + 1) (Nat.le_succ N), sub_self] at this
    exact hp0 _ this.symm
