import OMAStatements.S_mo_431909

/-!
# Proof: finite-dimensional Virasoro representations are trivial

Source: https://mathoverflow.net/questions/431909
Credit: @Kay0k1
-/

private lemma vir_trivial {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (L : ℤ → Module.End K V) (c : Module.End K V)
    (h : OMA.S_mo_431909.IsVirasoro L c) : (∀ n, L n = 0) ∧ c = 0 := by
  classical
  let ad : Module.End K (Module.End K V) :=
    LinearMap.mulLeft K (L 0) - LinearMap.mulRight K (L 0)
  have had : ∀ n : ℤ, n ≠ 0 → ad (L n) = (-(n : K)) • L n := by
    intro n hn
    have := h 0 n
    rw [zero_add, if_neg hn, add_zero] at this
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [this]
    congr 1
    push_cast
    ring
  let S : Set ℤ := {n | n ≠ 0 ∧ L n ≠ 0}
  have hS : S.Finite := by
    have hli : LinearIndependent K (fun n : S => L n.1) := by
      refine Module.End.eigenvectors_linearIndependent' ad (fun n : S => -(n.1 : K)) ?_ _ ?_
      · intro a b hab
        exact Subtype.ext (Int.cast_injective (neg_injective hab))
      · intro n
        refine ⟨?_, n.2.2⟩
        rw [Module.End.mem_eigenspace_iff]
        exact had n.1 n.2.1
    have : Finite S := hli.finite
    exact Set.toFinite S
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ S, n.natAbs ≤ N :=
    ⟨hS.toFinset.sup Int.natAbs, fun n hn => Finset.le_sup (hS.mem_toFinset.2 hn)⟩
  have large : ∀ n : ℤ, N < n.natAbs → L n = 0 := by
    intro n hn
    by_contra hne
    exact absurd (hN n ⟨by omega, hne⟩) (by omega)
  have nonzero : ∀ n : ℤ, n ≠ 0 → L n = 0 := by
    intro n hn
    set m : ℤ := (N : ℤ) + n.natAbs + 1 with hm
    have hLm : L m = 0 := large m (by omega)
    have hrel := h m (n - m)
    have e : m + (n - m) = n := by ring
    rw [e, if_neg hn, add_zero, hLm, zero_mul, mul_zero, sub_zero] at hrel
    have hcoef : ((m - (n - m) : ℤ) : K) ≠ 0 := by
      exact_mod_cast (show m - (n - m) ≠ 0 by omega)
    exact (smul_eq_zero.1 hrel.symm).resolve_left hcoef
  have h0 : L 0 = 0 := by
    have hrel := h 1 (-1)
    rw [nonzero 1 one_ne_zero, zero_mul, mul_zero, sub_zero] at hrel
    norm_num at hrel
    exact (smul_eq_zero.1 hrel.symm).resolve_left two_ne_zero
  have all : ∀ n, L n = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact h0
    · exact nonzero n hn
  refine ⟨all, ?_⟩
  have hrel := h 2 (-2)
  rw [all 2, zero_mul, mul_zero, sub_zero, all, smul_zero, zero_add, if_pos (by norm_num)] at hrel
  refine (smul_eq_zero.1 hrel.symm).resolve_left ?_
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_431909.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ _ _ L L' c c' h h'
    obtain ⟨a, b⟩ := vir_trivial L c h
    obtain ⟨a', b'⟩ := vir_trivial L' c' h'
    exact ⟨a, a', b, b', by rw [a, a', add_zero], by rw [a, a', sub_zero]⟩
  · intro K V _ _ _ L c h h0 n v hv
    have key : L 0 * L (-n) - L (-n) * L 0 = (n : K) • L (-n) := by
      have := h 0 (-n)
      rw [zero_add] at this
      rw [this]
      have e1 : (((0 - -n : ℤ)) : K) = (n : K) := by push_cast; ring
      have e2 : (if -n = 0 then ((((0 : ℤ) : K) ^ 3 - ((0 : ℤ) : K)) / 12) • c else 0) = 0 := by
        split_ifs <;> simp
      rw [e1, e2, add_zero]
    have := congrArg (fun f : Module.End K V => f v) key
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    rw [hv, map_smul, sub_eq_iff_eq_add] at this
    rw [this, ← add_smul, add_comm]
  · intro K _ _
    let L : ℤ → Module.End K (ℤ →₀ K) := fun n =>
      Finsupp.linearCombination K (fun j : ℤ => Finsupp.single (j + n) (-(j : K)))
    have hL : ∀ (n j : ℤ) (a : K), L n (Finsupp.single j a) = Finsupp.single (j + n) (a * -(j : K)) := by
      intro n j a
      simp only [L, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
    refine ⟨L, ?_, ?_, ?_⟩
    · intro m n
      rw [show (if m + n = 0 then (((m : K) ^ 3 - m) / 12) • (0 : Module.End K (ℤ →₀ K)) else 0) = 0
        by split_ifs <;> simp, add_zero]
      apply Finsupp.lhom_ext
      intro j a
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hL,
        Finsupp.smul_single, smul_eq_mul]
      rw [show j + n + m = j + (m + n) by ring, show j + m + n = j + (m + n) by ring,
        ← Finsupp.single_sub]
      congr 1
      push_cast
      ring
    · intro n h
      have := congrArg (fun f : Module.End K (ℤ →₀ K) => f (Finsupp.single 1 1) (1 + n)) h
      simp [hL] at this
    · intro j
      rw [hL, Finsupp.smul_single, add_zero, smul_eq_mul, one_mul, mul_one]
