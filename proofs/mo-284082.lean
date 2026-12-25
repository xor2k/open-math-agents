import OMAStatements.S_mo_284082
import Mathlib

open OMA.S_mo_284082

theorem OMA.solution : type_of% @OMA.S_mo_284082.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ r hr
    have hcomp : (normTrace k r).comp (scalarInc k r) = LinearMap.id := by
      apply LinearMap.ext; intro c
      change (r : k)⁻¹ * Matrix.trace (c • (1 : Matrix (Fin r) (Fin r) k)) = c
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        ← mul_assoc, mul_comm (r : k)⁻¹ c, mul_assoc, inv_mul_cancel₀ hr, mul_one]
    have hinj : Function.Injective (scalarInc k r) :=
      Function.LeftInverse.injective (g := normTrace k r) (fun c => LinearMap.congr_fun hcomp c)
    have hsurj : Function.Surjective (normTrace k r) :=
      Function.RightInverse.surjective (g := scalarInc k r) (fun c => LinearMap.congr_fun hcomp c)
    have hsplit : ∀ A : Matrix (Fin r) (Fin r) k,
        ∃ c : k, ∃ B ∈ slSub k r, A = scalarInc k r c + B := by
      intro A
      let c : k := normTrace k r A
      refine ⟨c, A - scalarInc k r c, ?_, by abel⟩
      rw [slSub, LinearMap.mem_ker, map_sub]
      have htr : Matrix.traceLinearMap (Fin r) k k (scalarInc k r c) = c * (r : k) := by
        change Matrix.trace (c • (1 : Matrix (Fin r) (Fin r) k)) = c * (r : k)
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      rw [htr]
      change Matrix.trace A - ((r : k)⁻¹ * Matrix.trace A) * (r : k) = 0
      rw [mul_assoc, mul_comm (Matrix.trace A) (r : k), ← mul_assoc,
        inv_mul_cancel₀ hr, one_mul, sub_self]
    have hdisj : LinearMap.range (scalarInc k r) ⊓ slSub k r = ⊥ := by
      rw [eq_bot_iff]
      rintro A ⟨⟨c, rfl⟩, htr⟩
      change Matrix.traceLinearMap (Fin r) k k (scalarInc k r c) = 0 at htr
      have h0 : normTrace k r (scalarInc k r c) = 0 := by
        change (r : k)⁻¹ * Matrix.traceLinearMap (Fin r) k k (scalarInc k r c) = 0
        rw [htr, mul_zero]
      have hc0 : c = 0 := by
        have := LinearMap.congr_fun hcomp c
        change normTrace k r (scalarInc k r c) = c at this
        exact this.symm.trans h0
      rw [hc0, map_zero]; rfl
    exact ⟨hcomp, hinj, hsurj, hsplit, hdisj⟩
  · intro k _ H M _ _ _ _ ι ρ hcomp hsub
    have hH : Subsingleton H := ⟨fun x y => by
      have hx : ρ (ι x) = x := LinearMap.congr_fun hcomp x
      have hy : ρ (ι y) = y := LinearMap.congr_fun hcomp y
      rw [← hx, ← hy, Subsingleton.elim (ι x) (ι y)]⟩
    exact ⟨hH, by have := hH; exact Module.finrank_zero_of_subsingleton⟩
  · intro q pg hq hpg; omega
  · intro D _ deg K hpos m hm
    rw [map_neg] at hpos
    have hKneg : deg K < 0 := by omega
    rw [map_nsmul, map_nsmul]
    exact ⟨by simp only [nsmul_eq_mul]; nlinarith, by simp only [nsmul_eq_mul]; omega⟩
  · intro R _ _ deg hmul s hs hsne hnodiv m hm t ht
    have hpow : ∀ n : ℕ, s ^ n ∈ deg (n : ℤ) → ∀ k : ℕ, s ^ (n + k) ∈ deg ((n + k : ℕ) : ℤ) := by
      intro n hn k; induction k with
      | zero => simpa using hn
      | succ k ih =>
        have h1 := hmul ((n + k : ℕ) : ℤ) 1 (s ^ (n + k)) ih s hs
        rw [← pow_succ, show n + k + 1 = n + (k + 1) by omega] at h1
        rwa [show ((n + k : ℕ) : ℤ) + 1 = ((n + (k + 1) : ℕ) : ℤ) by push_cast; ring] at h1
    have hsm : s ^ m ∈ deg (m : ℤ) := by
      have := hpow 1 (by simpa using hs) (m - 1)
      have heq : 1 + (m - 1) = m := by omega
      rwa [heq] at this
    have hprod_mem : s ^ m * t ∈ deg 0 := by
      have := hmul (m : ℤ) (-(m : ℤ)) _ hsm _ ht
      simpa using this
    have hdvd : s ∣ s ^ m * t := by
      refine ⟨s ^ (m - 1) * t, ?_⟩
      rw [← mul_assoc, ← pow_succ', show m - 1 + 1 = m by omega]
    have hzero : s ^ m * t = 0 := hnodiv _ hprod_mem hdvd
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero m hsne)
