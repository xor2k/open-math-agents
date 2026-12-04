import OMAStatements.S_mo_346395
open OMA.S_mo_346395

theorem OMA.solution : type_of% @OMA.S_mo_346395.main := by
  classical
  intro k A _ _ _ _ 𝒜 _ B m p h0 hm hmax hassoc hnd hp _ hright
  have hsup : (⨆ i, 𝒜 i) = ⊤ := by
    apply top_unique
    intro x _
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    exact Submodule.sum_mem _ fun i _ =>
      le_iSup 𝒜 i (((DirectSum.decompose 𝒜) x i).property)
  have hmul {i j : ℕ} {a b : A} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) :
      a * b ∈ 𝒜 (i + j) := by
    exact SetLike.mul_mem_graded ha hb
  have hone : (1 : A) ∈ 𝒜 0 := by
    rw [h0]
    exact Submodule.subset_span (by simp)
  have hp_ann {n : ℕ} (hn : 0 < n) {a : A} (ha : a ∈ 𝒜 n) : p * a = 0 := by
    have hpow (j : ℕ) : a ^ j ∈ 𝒜 (j * n) := by
      induction j with
      | zero => simpa using hone
      | succ j ih =>
        rw [pow_succ, Nat.succ_mul]
        exact hmul ih ha
    have hn' : m < (m + 1) * n := by
      exact lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ hn)
    have haz : a ^ (m + 1) = 0 := by
      have hh := hpow (m + 1)
      rw [hmax _ hn'] at hh
      simpa using hh
    obtain ⟨c, hc⟩ := hright a
    have he (j : ℕ) : p * a ^ j = c ^ j • p := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, ih, Algebra.smul_mul_assoc, hc, smul_smul, pow_succ]
    have hz := he (m + 1)
    rw [haz, mul_zero] at hz
    have hcz : c = 0 := by
      by_contra hc0
      exact hp ((smul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ hc0))
    simp [hc, hcz]
  obtain ⟨q, hq, hq0⟩ : ∃ q : A, q ∈ 𝒜 m ∧ q ≠ 0 := by
    exact Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hq_ann {n : ℕ} (hn : 0 < n) {a : A} (ha : a ∈ 𝒜 n) : q * a = 0 := by
    have hh := hmul hq ha
    rw [hmax _ (by omega)] at hh
    simpa using hh
  have aux (x : A) (hx : ∀ (n : ℕ), 0 < n → ∀ a ∈ 𝒜 n, x * a = 0)
      (hx0 : B x 1 = 0) : x = 0 := by
    apply hnd
    intro y
    have hle : (⨆ i, 𝒜 i) ≤ LinearMap.ker (B x) := by
      apply iSup_le
      intro i a ha
      apply LinearMap.mem_ker.mpr
      cases i with
      | zero =>
        rw [h0, Submodule.mem_span_singleton] at ha
        obtain ⟨d, rfl⟩ := ha
        simp [hx0]
      | succ i =>
        rw [← mul_one a, ← hassoc, hx _ (Nat.zero_lt_succ i) a ha]
        simp
    apply LinearMap.mem_ker.mp (hle _)
    rw [hsup]
    trivial
  have hqB : B q 1 ≠ 0 := by
    intro hz
    exact hq0 (aux q (fun _ hn _ ha => hq_ann hn ha) hz)
  let c : k := B p 1 / B q 1
  have heq : p - c • q = 0 := by
    apply aux
    · intro n hn a ha
      rw [sub_mul, Algebra.smul_mul_assoc, hp_ann hn ha, hq_ann hn ha]
      simp
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      apply sub_eq_zero.mpr
      dsimp [c]
      exact (div_mul_cancel₀ _ hqB).symm
  rw [sub_eq_zero.mp heq]
  exact Submodule.smul_mem _ _ hq
