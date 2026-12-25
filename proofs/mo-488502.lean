import OMAStatements.S_mo_488502
import Mathlib

open Polynomial

namespace OMA_Helpers

lemma inv_aeval {K : Type} [Field K] {n : ℕ} (g : Matrix (Fin n) (Fin n) K)
    (W : Submodule K (Fin n → K)) (h : ∀ v ∈ W, g.mulVec v ∈ W) (q : K[X]) :
    ∀ v ∈ W, (aeval g q).mulVec v ∈ W := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    intro v hv
    rw [map_add, Matrix.add_mulVec]
    exact W.add_mem (hp v hv) (hq v hv)
  | monomial k c =>
    intro v hv
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec]
    refine W.smul_mem _ ?_
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact h _ ih

lemma not_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ)
    (g : Matrix (Fin n) (Fin n) K) (a : K)
    (hg : g ^ p = a • (1 : Matrix (Fin n) (Fin n) K))
    (hs : ∀ b : K, g ≠ b • (1 : Matrix (Fin n) (Fin n) K))
    (hA : OMA.S_mo_488502.Anisotropic g) (b : K) : b ^ p ≠ a := by
  intro hb
  have h0 : (g - b • 1) ^ p = 0 := by
    have h1 : ((X : K[X]) - C b) ^ p = X ^ p - C a := by
      rw [sub_pow_char, ← C_pow, hb]
    have h2 := congrArg (aeval g) h1
    simpa [Algebra.algebraMap_eq_smul_one, hg] using h2
  have key := hA (LinearMap.ker (Matrix.mulVecLin (g - b • 1))) (by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hc : (g - b • 1) * g = g * (g - b • 1) := by
      simp [sub_mul, mul_sub]
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  rcases key with h | h
  · have hz : ∀ v : Fin n → K, (g - b • 1).mulVec v = 0 → v = 0 := by
      intro v hv
      have : v ∈ LinearMap.ker (Matrix.mulVecLin (g - b • 1)) := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact hv
      rw [h] at this
      simpa using this
    have hk : ∀ k : ℕ, ∀ v : Fin n → K, ((g - b • 1) ^ k).mulVec v = 0 → v = 0 := by
      intro k
      induction k with
      | zero => intro v hv; simpa using hv
      | succ k ih =>
        intro v hv
        rw [pow_succ', ← Matrix.mulVec_mulVec] at hv
        exact ih v (hz _ hv)
    have hall : ∀ v : Fin n → K, v = 0 := fun v => hk p v (by rw [h0, Matrix.zero_mulVec])
    apply hs b
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [hall (Pi.single i 1), Matrix.mulVec_zero, Matrix.mulVec_zero]
  · apply hs b
    rw [LinearMap.ker_eq_top] at h
    apply sub_eq_zero.mp
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    exact LinearMap.congr_fun h (Pi.single i 1)

lemma part1 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ)
    (g : Matrix (Fin n) (Fin n) K) (a : K)
    (hg : g ^ p = a • (1 : Matrix (Fin n) (Fin n) K))
    (hs : ∀ b : K, g ≠ b • (1 : Matrix (Fin n) (Fin n) K))
    (hA : OMA.S_mo_488502.Anisotropic g) :
    n = p ∧ (∀ b : K, b ^ p ≠ a) ∧
      ∃ (B : Module.Basis (Fin n) K (Fin n → K)) (σ : Equiv.Perm (Fin n)) (c : Fin n → K),
        ∀ i, g.mulVec (B i) = c i • B (σ i) := by
  have hp : p.Prime := Fact.out
  have hb := not_pow p n g a hg hs hA
  have hirr : Irreducible ((X : K[X]) ^ p - C a) := X_pow_sub_C_irreducible_of_prime hp hb
  have hn : n ≠ 0 := by
    rintro rfl
    exact hs 0 (Subsingleton.elim _ _)
  haveI : NeZero n := ⟨hn⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n → K, v ≠ 0 := exists_ne 0
  have hli : LinearIndependent K (fun i : Fin p => (g ^ (i : ℕ)).mulVec v) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    set q : K[X] := ∑ i : Fin p, C (f i) * X ^ (i : ℕ) with hq
    have hqv : (aeval g q).mulVec v = 0 := by
      rw [← hf, hq, map_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    have hdeg : q.degree < p := degree_sum_fin_lt f
    have hq0 : q = 0 := by
      by_contra hne
      have hnd : ¬ ((X : K[X]) ^ p - C a) ∣ q := by
        intro hd
        have := degree_le_of_dvd hd hne
        rw [degree_X_pow_sub_C hp.pos] at this
        exact absurd hdeg (not_lt.mpr this)
      obtain ⟨r, s, hrs⟩ := (hirr.coprime_iff_not_dvd).mpr hnd
      have h1 := congrArg (fun m => (aeval g m).mulVec v) hrs
      apply hv
      simp only [map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, hg,
        Algebra.algebraMap_eq_smul_one, sub_self, mul_zero, zero_add, map_one,
        Matrix.one_mulVec] at h1
      rw [← h1, ← Matrix.mulVec_mulVec, hqv, Matrix.mulVec_zero]
    intro i
    have h2 := congrArg (fun m => coeff m (i : ℕ)) hq0
    simp only [hq, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h2
    rw [Finset.sum_eq_single i] at h2
    · simpa using h2
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp
  have hinv : ∀ i : Fin p, g.mulVec ((g ^ (i : ℕ)).mulVec v) =
      (if (i : ℕ) + 1 = p then a else 1) • (g ^ (((finRotate p) i : Fin p) : ℕ)).mulVec v := by
    intro i
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [coe_finRotate]
    by_cases h : (i : ℕ) + 1 = m + 1
    · have h' : i = Fin.last m := Fin.ext (by simpa using h)
      rw [if_pos h, if_pos h', h, hg]
      simp [Matrix.smul_mulVec]
    · have h' : i ≠ Fin.last m := fun e => h (by rw [e]; simp)
      rw [if_neg h, if_neg h', one_smul]
  have hsp : Submodule.span K (Set.range fun i : Fin p => (g ^ (i : ℕ)).mulVec v) = ⊤ := by
    refine (hA _ ?_).resolve_left ?_
    · intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        simp only
        rw [hinv i]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
    · intro h
      have hm : v ∈ Submodule.span K (Set.range fun i : Fin p => (g ^ (i : ℕ)).mulVec v) :=
        Submodule.subset_span ⟨⟨0, hp.pos⟩, by simp⟩
      rw [h] at hm
      exact hv (by simpa using hm)
  let B := Module.Basis.mk hli hsp.ge
  have hnp : n = p := by
    have := Module.finrank_eq_card_basis B
    simpa using this
  subst hnp
  refine ⟨rfl, hb, B, finRotate n, fun i => if (i : ℕ) + 1 = n then a else 1, fun i => ?_⟩
  simp only [B, Module.Basis.mk_apply]
  exact hinv i

lemma part2 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : K)
    (hb : ∀ b : K, b ^ p ≠ a) :
    ∃ g : Matrix (Fin p) (Fin p) K,
        g ^ p = a • (1 : Matrix (Fin p) (Fin p) K) ∧
        (∀ b : K, g ≠ b • (1 : Matrix (Fin p) (Fin p) K)) ∧
        OMA.S_mo_488502.Anisotropic g := by
  have hp : p.Prime := Fact.out
  have hirr : Irreducible ((X : K[X]) ^ p - C a) := X_pow_sub_C_irreducible_of_prime hp hb
  haveI : Fact (Irreducible ((X : K[X]) ^ p - C a)) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hd : pb.dim = p := by
    simp [pb, AdjoinRoot.powerBasis_dim]
  let b := pb.basis.reindex (finCongr hd)
  let r := AdjoinRoot.root ((X : K[X]) ^ p - C a)
  have hr : r ^ p = algebraMap K _ a := by
    have h := AdjoinRoot.eval₂_root ((X : K[X]) ^ p - C a)
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
    exact sub_eq_zero.mp h
  refine ⟨Algebra.leftMulMatrix b r, ?_, ?_, ?_⟩
  · rw [← map_pow, hr, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  · intro c hc
    rw [← Algebra.algebraMap_eq_smul_one, ← AlgHom.commutes (Algebra.leftMulMatrix b)] at hc
    have h1 := Algebra.leftMulMatrix_injective b hc
    apply hb c
    apply (algebraMap K (AdjoinRoot ((X : K[X]) ^ p - C a))).injective
    rw [map_pow, ← h1, hr]
  · intro W hW
    by_cases h : W = ⊥
    · exact Or.inl h
    right
    obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp h
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := b.equivFun.surjective w
    obtain ⟨z, hz⟩ := b.equivFun.surjective y
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hw0 (by rw [← hx, map_zero])
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (z / x)
    have h2 := inv_aeval _ W hW q w hw
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, hq, ← hx] at h2
    have h3 := Algebra.leftMulMatrix_mulVec_repr b (z / x) x
    rw [div_mul_cancel₀ _ hx0] at h3
    rw [← hz]
    have h4 : b.equivFun z = (Algebra.leftMulMatrix b (z / x)).mulVec (b.equivFun x) := h3.symm
    rw [h4]
    exact h2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_488502.main := by
  exact ⟨fun K _ p _ _ n g a h1 h2 h3 => OMA_Helpers.part1 K p n g a h1 h2 h3,
    fun K _ p _ _ a h => OMA_Helpers.part2 K p a h⟩
