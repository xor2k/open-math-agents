import OMAStatements.S_mo_136823
import Mathlib

open OMA.S_mo_136823

theorem OMA.solution : type_of% @OMA.S_mo_136823.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K L _ _ _ x hx hx0
    let p : Polynomial K := minpoly K x
    have hmon : p.Monic := minpoly.monic hx
    have hroot : Polynomial.aeval x p = 0 := minpoly.aeval K x
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ p := by
        rw [show (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C 0 by simp,
          Polynomial.dvd_iff_isRoot]
        exact (Polynomial.coeff_zero_eq_eval_zero p).symm.trans h0
      obtain ⟨q, hq⟩ := hdvd
      have hqroot : Polynomial.aeval x q = 0 := by
        have := congrArg (Polynomial.aeval x) hq
        rw [hroot, map_mul, Polynomial.aeval_X] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hx0
      have hdeg_q : q.natDegree < p.natDegree := by
        have hpos : 0 < p.natDegree := minpoly.natDegree_pos hx
        have hq0 : q ≠ 0 := by
          intro h; rw [h, mul_zero] at hq; exact hmon.ne_zero hq
        rw [hq, Polynomial.natDegree_X_mul hq0]; omega
      have hdeg_q0 : q ≠ 0 := by
        intro h; rw [h, mul_zero] at hq; exact hmon.ne_zero hq
      have hle : p.natDegree ≤ q.natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hqroot) hdeg_q0
      omega
    have hpos : 0 < p.natDegree := minpoly.natDegree_pos hx
    let q : Polynomial K :=
      -(Polynomial.C (p.coeff 0)⁻¹ * ∑ i ∈ Finset.range p.natDegree,
        Polynomial.C (p.coeff (i + 1)) * Polynomial.X ^ i)
    have hmul_eq : x * Polynomial.aeval x q = 1 := by
      have hsum : Polynomial.aeval x p =
          algebraMap K L (p.coeff 0) +
          x * ∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff (i + 1)) * x ^ i := by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ']
        simp only [pow_zero, Algebra.smul_def, mul_one, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']; ring
      have h0' : algebraMap K L (p.coeff 0) +
          x * ∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff (i + 1)) * x ^ i = 0 :=
        hsum.symm.trans hroot
      have hinv : algebraMap K L (p.coeff 0)⁻¹ * algebraMap K L (p.coeff 0) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      have hqval : Polynomial.aeval x q =
          -(algebraMap K L (p.coeff 0)⁻¹ *
            ∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff (i + 1)) * x ^ i) := by
        simp only [q, map_neg, map_mul, Polynomial.aeval_C, map_sum, map_pow, Polynomial.aeval_X]
      rw [hqval]
      calc x * -(algebraMap K L (p.coeff 0)⁻¹ *
              ∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff (i + 1)) * x ^ i)
          = algebraMap K L (p.coeff 0)⁻¹ *
              -(x * ∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff (i + 1)) * x ^ i) := by ring
        _ = algebraMap K L (p.coeff 0)⁻¹ * algebraMap K L (p.coeff 0) := by
            congr 1; linear_combination -h0'
        _ = 1 := hinv
    have hxinv_eq : x⁻¹ = Polynomial.aeval x q :=
      mul_left_cancel₀ hx0 (by rw [mul_inv_cancel₀ hx0, hmul_eq])
    rw [hxinv_eq]
    have hx_sub : x ∈ integralClosure K L := hx
    rw [Polynomial.aeval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun i _ => by
      rw [Algebra.smul_def]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hx_sub i)
  · intro F _ n
    have hsurj : ∀ i : Fin n, Function.Surjective (Pi.evalRingHom (fun _ : Fin n => F) i) :=
      fun i c => ⟨fun _ => c, rfl⟩
    refine ⟨fun i => ?_, fun i j hij => ?_, fun P hP => ?_, ?_⟩
    · exact ⟨RingHom.ker_isMaximal_of_surjective _ (hsurj i),
        ⟨RingHom.quotientKerEquivOfSurjective (hsurj i)⟩⟩
    · by_contra hne
      have hmem : (Pi.single j (1 : F) : Fin n → F) ∈ compIdeal F n i := by
        change (Pi.single j (1 : F) : Fin n → F) i = 0
        exact Pi.single_eq_of_ne hne 1
      rw [hij] at hmem
      have h1 : (1 : F) = 0 := by simp [compIdeal] at hmem
      exact one_ne_zero h1
    · have hex : ∃ i : Fin n, ∀ f ∈ P, f i = 0 := by
        by_contra h
        push Not at h
        have hsing : ∀ i : Fin n, Pi.single i (1 : F) ∈ P := fun i => by
          obtain ⟨f, hfP, hfi⟩ := h i
          have hmul : Pi.single i (f i)⁻¹ * f = Pi.single i (1 : F) := by
            funext k
            by_cases hk : k = i
            · subst hk; simp [inv_mul_cancel₀ hfi]
            · simp [hk]
          rw [← hmul]
          exact P.mul_mem_left _ hfP
        have h1 : (1 : Fin n → F) ∈ P := by
          rw [show (1 : Fin n → F) = ∑ i : Fin n, Pi.single i (1 : F) by
            funext k; simp [Pi.single_apply]]
          exact P.sum_mem fun i _ => hsing i
        exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      obtain ⟨i, hi⟩ := hex
      have hPeq : P = compIdeal F n i := by
        apply le_antisymm
        · intro f hf; exact hi f hf
        · intro f hf
          change f i = 0 at hf
          have hprod : f * Pi.single i (1 : F) = 0 := by
            funext k
            by_cases hk : k = i
            · subst hk; simp [hf]
            · simp [hk]
          have hnot : Pi.single i (1 : F) ∉ P := fun hs => by
            have := hi _ hs; simp at this
          exact (hP.mem_or_mem (by rw [hprod]; exact P.zero_mem)).resolve_right hnot
      refine ⟨i, hPeq, fun j hj => ?_⟩
      by_contra hne
      have hmem : (Pi.single j (1 : F) : Fin n → F) ∈ compIdeal F n i := by
        change (Pi.single j (1 : F) : Fin n → F) i = 0
        exact Pi.single_eq_of_ne (Ne.symm hne) 1
      have hmem' : (Pi.single j (1 : F) : Fin n → F) ∈ compIdeal F n j := by rwa [← hPeq, hj] at hmem
      have h1 : (1 : F) = 0 := by simp [compIdeal] at hmem'
      exact one_ne_zero h1
    · funext k; simp [Pi.single_apply]
  · have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).natDegree = 2 := by
      compute_degree!
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have hsum : a.natDegree + b.natDegree = 2 := by
        have ha0 : a ≠ 0 := fun h => by
          rw [h, zero_mul] at hab
          have : (0 : ℕ) = 2 := by rw [← hdeg, hab, Polynomial.natDegree_zero]
          omega
        have hb0 : b ≠ 0 := fun h => by
          rw [h, mul_zero] at hab
          have : (0 : ℕ) = 2 := by rw [← hdeg, hab, Polynomial.natDegree_zero]
          omega
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have hnoroot : ∀ c : ZMod 3, (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).eval c ≠ 0 := by
        intro c
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        fin_cases c <;> decide
      by_cases ha : a.natDegree = 0
      · left
        have hne : a.coeff 0 ≠ 0 := by
          intro h0
          have : a = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]
          rw [this, zero_mul] at hab
          have : (0 : ℕ) = 2 := by rw [← hdeg, hab, Polynomial.natDegree_zero]
          omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        exact (isUnit_iff_ne_zero.mpr hne).map Polynomial.C
      · by_cases hb : b.natDegree = 0
        · right
          have hne : b.coeff 0 ≠ 0 := by
            intro h0
            have : b = 0 := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]
            rw [this, mul_zero] at hab
            have : (0 : ℕ) = 2 := by rw [← hdeg, hab, Polynomial.natDegree_zero]
            omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
          exact (isUnit_iff_ne_zero.mpr hne).map Polynomial.C
        · have ha1 : a.natDegree = 1 := by omega
          have hlin : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
          have hl1 : a.coeff 1 ≠ 0 := by
            intro h0
            rw [h0, map_zero, zero_mul, zero_add] at hlin
            have : a.natDegree = 0 := by rw [hlin, Polynomial.natDegree_C]
            omega
          let r : ZMod 3 := -(a.coeff 1)⁻¹ * a.coeff 0
          have har : a.eval r = 0 := by
            rw [hlin]; simp only [r, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
            field_simp [hl1]; ring
          have hpr : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).eval r = 0 := by
            rw [hab, Polynomial.eval_mul, har, zero_mul]
          exact absurd hpr (hnoroot r)
