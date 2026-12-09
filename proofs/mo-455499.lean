import OMAStatements.S_mo_455499
import Mathlib

open LieModule OMA.S_mo_455499 in
theorem OMA.solution : type_of% @OMA.S_mo_455499.main := by
  intro K _ _ L _ _ V _ _ _ _ _ h e f t v μ hv hev hhv
  have P : t.HasPrimitiveVectorWith v μ := ⟨hv, hhv, hev⟩
  have hS : fOrbitSpan K L V f v = Submodule.span K (Set.range fun k : ℕ => ((toEnd K L V f) ^ k) v) := rfl
  have memw : ∀ k : ℕ, ((toEnd K L V f) ^ k) v ∈ fOrbitSpan K L V f v :=
    fun k => by rw [hS]; exact Submodule.subset_span ⟨k, rfl⟩
  have stab : ∀ x ∈ ({h, e, f} : Set L), ∀ k : ℕ,
      ⁅x, ((toEnd K L V f) ^ k) v⁆ ∈ fOrbitSpan K L V f v := by
    intro x hx k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx
    · rw [hx, P.lie_h_pow_toEnd_f]; exact Submodule.smul_mem _ _ (memw k)
    · rw [hx]
      cases k with
      | zero => simp [hev]
      | succ k => rw [P.lie_e_pow_succ_toEnd_f]; exact Submodule.smul_mem _ _ (memw k)
    · rw [hx, P.lie_f_pow_toEnd_f]; exact memw _
  have h1 : ∀ x ∈ ({h, e, f} : Set L), ∀ w ∈ fOrbitSpan K L V f v,
      ⁅x, w⁆ ∈ fOrbitSpan K L V f v := by
    intro x hx w hw
    have hw' : w ∈ Submodule.span K (Set.range fun k : ℕ => ((toEnd K L V f) ^ k) v) := hw
    refine Submodule.span_induction (p := fun w _ => ⁅x, w⁆ ∈ fOrbitSpan K L V f v)
      (fun y hy => ?_) (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hw'
    · obtain ⟨k, rfl⟩ := hy; exact stab x hx k
    · rw [lie_add]; exact add_mem ha hb
    · rw [lie_smul]; exact Submodule.smul_mem _ _ ha
  have h2 : ∀ U : Submodule K V, v ∈ U → (∀ x ∈ ({h, e, f} : Set L), ∀ u ∈ U, ⁅x, u⁆ ∈ U) →
      fOrbitSpan K L V f v ≤ U := by
    intro U hvU hU
    have hk : ∀ k : ℕ, ((toEnd K L V f) ^ k) v ∈ U := by
      intro k
      induction k with
      | zero => simpa using hvU
      | succ k ih => rw [← P.lie_f_pow_toEnd_f k]; exact hU f (by simp) _ ih
    rw [hS]
    exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hk k)
  refine ⟨h1, h2, ?_⟩
  intro U hne hUS hU
  refine le_antisymm hUS (h2 U ?_ hU)
  have key : ∀ k : ℕ, μ = k → ((toEnd K L V f) ^ (k + 1)) v = 0 := by
    intro k hk
    by_contra hne
    have P' : t.HasPrimitiveVectorWith (((toEnd K L V f) ^ (k + 1)) v) (μ - 2 * ((k + 1 : ℕ) : K)) :=
      ⟨hne, by exact P.lie_h_pow_toEnd_f (k + 1),
        by rw [P.lie_e_pow_succ_toEnd_f k, hk, sub_self, mul_zero, zero_smul]⟩
    obtain ⟨m, hm⟩ := P'.exists_nat
    have h0 : ((m + k + 2 : ℕ) : K) = 0 := by
      push_cast at hm ⊢
      linear_combination (-1) * hm + hk
    exact absurd (Nat.cast_eq_zero.1 h0) (by omega)
  have down : ∀ k : ℕ, ((toEnd K L V f) ^ k) v ∈ U → ((toEnd K L V f) ^ k) v ≠ 0 → v ∈ U := by
    intro k
    induction k with
    | zero => intro h _; simpa using h
    | succ k ih =>
      intro hk hne
      have hμ : μ - k ≠ 0 := fun h0 => hne (key k (sub_eq_zero.1 h0))
      have hmem : ⁅e, ((toEnd K L V f) ^ (k + 1)) v⁆ ∈ U := hU e (by simp) _ hk
      rw [P.lie_e_pow_succ_toEnd_f] at hmem
      have hc : ((k : K) + 1) * (μ - k) ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero k) hμ
      have hk' : ((toEnd K L V f) ^ k) v ∈ U := by
        have := U.smul_mem (((k : K) + 1) * (μ - k))⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      refine ih hk' (fun h0 => hne ?_)
      rw [← P.lie_f_pow_toEnd_f k, h0, lie_zero]
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have huS := hUS huU
  rw [hS] at huS
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 huS
  unfold Finsupp.sum at hc
  have hex : ∃ k ∈ c.support, c k • ((toEnd K L V f) ^ k) v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu0 (by rw [← hc]; exact Finset.sum_eq_zero hcon)
  obtain ⟨k, hkS, hk0⟩ := hex
  have hck : c k ≠ 0 := left_ne_zero_of_smul hk0
  have hwk : ((toEnd K L V f) ^ k) v ≠ 0 := right_ne_zero_of_smul hk0
  let T := toEnd K L V h
  have hE : ∀ (p : Polynomial K) (j : ℕ), Polynomial.aeval T p (((toEnd K L V f) ^ j) v)
      = p.eval (μ - 2 * (j : K)) • ((toEnd K L V f) ^ j) v := by
    intro p j
    by_cases z : ((toEnd K L V f) ^ j) v = 0
    · simp [z]
    · exact Module.End.aeval_apply_of_hasEigenvector
        ⟨(Module.End.mem_eigenspace_iff).2 (by rw [toEnd_apply_apply]; exact P.lie_h_pow_toEnd_f j), z⟩
  have hTpow : ∀ n : ℕ, ∀ w ∈ U, (T ^ n) w ∈ U := by
    intro n
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih =>
      intro w hw
      rw [pow_succ, Module.End.mul_apply]
      have : T w ∈ U := by
        show ⁅h, w⁆ ∈ U
        exact hU h (by simp) w hw
      exact ih _ this
  have hT : ∀ (p : Polynomial K), ∀ w ∈ U, Polynomial.aeval T p w ∈ U := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
    | monomial n a =>
      intro w hw
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
      exact U.smul_mem _ (hTpow n w hw)
  let p : Polynomial K := ∏ j ∈ c.support.erase k, (Polynomial.X - Polynomial.C (μ - 2 * (j : K)))
  have hp0 : ∀ j ∈ c.support, j ≠ k → p.eval (μ - 2 * (j : K)) = 0 := by
    intro j hj hjk
    simp only [p, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjk, hj⟩) (by simp)
  have hpk : p.eval (μ - 2 * (k : K)) ≠ 0 := by
    simp only [p, Polynomial.eval_prod]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hjk := (Finset.mem_erase.1 hj).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro h0
    have h3 : (2 : K) * ((j : K) - k) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact two_ne_zero h4
    · exact hjk (Nat.cast_injective (sub_eq_zero.1 h4))
  have hval : Polynomial.aeval T p u
      = (c k * p.eval (μ - 2 * (k : K))) • ((toEnd K L V f) ^ k) v := by
    rw [← hc, map_sum, Finset.sum_eq_single k]
    · rw [map_smul, hE, smul_smul]
    · intro b hb hbk
      rw [map_smul, hE, hp0 b hb hbk, zero_smul, smul_zero]
    · intro hk; exact absurd hkS hk
  have hmemU := hT p u huU
  rw [hval] at hmemU
  have hcoef : c k * p.eval (μ - 2 * (k : K)) ≠ 0 := mul_ne_zero hck hpk
  have hwU : ((toEnd K L V f) ^ k) v ∈ U := by
    have := U.smul_mem (c k * p.eval (μ - 2 * (k : K)))⁻¹ hmemU
    rwa [smul_smul, inv_mul_cancel₀ hcoef, one_smul] at this
  exact down k hwU hwk
