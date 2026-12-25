import OMAStatements.S_mo_436902

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_436902.main := by
  intro K _ _ M _ _ _ D hD
  classical
  have hD0 : D 0 = 0 := by
    have h := hD 0 0
    simpa using h
  have comm : ∀ (a b : K[X]) (m : M), a • (b • m) = b • (a • m) := by
    intro a b m
    rw [smul_smul, mul_comm, ← smul_smul]
  have torD : ∀ t : M, (∃ b : K[X], b ≠ 0 ∧ b • t = 0) →
      (∃ b : K[X], b ≠ 0 ∧ b • D t = 0) := by
    rintro t ⟨b, hb, hbt⟩
    refine ⟨b * b, mul_ne_zero hb hb, ?_⟩
    have h1 := hD b t
    rw [hbt, hD0] at h1
    have h2 : b • (derivative b • t) = 0 := by rw [comm, hbt, smul_zero]
    calc (b * b) • D t = b • (b • D t) := mul_smul _ _ _
      _ = b • (derivative b • t + b • D t) - b • (derivative b • t) := by
          rw [smul_add]; abel
      _ = 0 := by rw [← h1, smul_zero, h2, sub_zero]
  have annD : ∀ a : K[X], (∀ t : M, (∃ b : K[X], b ≠ 0 ∧ b • t = 0) → a • t = 0) →
      (∀ t : M, (∃ b : K[X], b ≠ 0 ∧ b • t = 0) → derivative a • t = 0) := by
    intro a ha t ht
    have h1 := hD a t
    rw [ha t ht, hD0, ha (D t) (torD t ht), add_zero] at h1
    exact h1.symm
  -- a nonzero polynomial killing every torsion element
  have fin : ∀ s : Finset M, (∀ x ∈ s, ∃ b : K[X], b ≠ 0 ∧ b • x = 0) →
      ∃ q : K[X], q ≠ 0 ∧ ∀ t ∈ Submodule.span K[X] (s : Set M), q • t = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, one_ne_zero, ?_⟩
      intro t ht
      simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at ht
      simp [ht]
    | insert x s hxs ih =>
      intro hs
      obtain ⟨q, hq, hqs⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
      obtain ⟨b, hb, hbx⟩ := hs x (Finset.mem_insert_self x s)
      refine ⟨b * q, mul_ne_zero hb hq, ?_⟩
      intro t ht
      rw [Finset.coe_insert, Submodule.mem_span_insert] at ht
      obtain ⟨a, z, hz, rfl⟩ := ht
      have e1 : (b * q) • (a • x) = 0 := by
        have e : b * q * a = q * a * b := by ring
        rw [smul_smul, e, ← smul_smul, hbx, smul_zero]
      have e2 : (b * q) • z = 0 := by
        rw [mul_smul, hqs z hz, smul_zero]
      rw [smul_add, e1, e2, add_zero]
  have hT : (Submodule.torsion K[X] M).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := hT
  have hsT : ∀ x ∈ s, ∃ b : K[X], b ≠ 0 ∧ b • x = 0 := by
    intro x hx
    have hxT : x ∈ Submodule.torsion K[X] M := hs ▸ Submodule.subset_span hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hxT
    exact ⟨a, nonZeroDivisors.coe_ne_zero a, ha⟩
  obtain ⟨q0, hq0, hq0s⟩ := fin s hsT
  have hex : ∃ n : ℕ, ∃ q : K[X], q ≠ 0 ∧
      (∀ t : M, (∃ b : K[X], b ≠ 0 ∧ b • t = 0) → q • t = 0) ∧ q.natDegree = n := by
    refine ⟨q0.natDegree, q0, hq0, ?_, rfl⟩
    rintro t ⟨b, hb, hbt⟩
    apply hq0s
    rw [hs]
    exact (Submodule.mem_torsion_iff t).mpr ⟨⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩, hbt⟩
  obtain ⟨q, hq, hqa, hqn⟩ := Nat.find_spec hex
  have htf : ∀ (p : K[X]) (m : M), p ≠ 0 → p • m = 0 → m = 0 := by
    intro p m hp hpm
    by_cases hdeg : q.natDegree = 0
    · have hqC := eq_C_of_natDegree_eq_zero hdeg
      have hc : q.coeff 0 ≠ 0 := by
        intro h
        apply hq
        rw [hqC, h, C_0]
      have hqm : q • m = 0 := hqa m ⟨p, hp, hpm⟩
      calc m = (C (q.coeff 0)⁻¹ * q) • m := by
            rw [hqC, coeff_C_zero, ← C_mul, inv_mul_cancel₀ hc, C_1, one_smul]
        _ = 0 := by rw [mul_smul, hqm, smul_zero]
    · exfalso
      have hd0 : derivative q ≠ 0 := by
        intro h
        exact hdeg (derivative_eq_zero.mp h)
      have hlt : (derivative q).natDegree < Nat.find hex := by
        rw [← hqn]
        exact natDegree_derivative_lt hdeg
      exact Nat.find_min hex hlt ⟨derivative q, hd0, annD q hqa, rfl⟩
  refine ⟨htf, ?_⟩
  have : NoZeroSMulDivisors K[X] M := ⟨fun {c x} h => by
    by_cases hc : c = 0
    · exact Or.inl hc
    · exact Or.inr (htf c x hc h)⟩
  exact Module.free_of_finite_type_torsion_free'
