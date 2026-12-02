import OMAStatements.S_mo_480138
import Mathlib

namespace H480138
open MvPolynomial
abbrev P := MvPolynomial (Fin 2) ℂ
noncomputable def ev (p : P) : ℂ := constantCoeff p
noncomputable def Dx (p : P) : ℂ := constantCoeff (pderiv 0 p)
noncomputable def T (p : P) : Fin 4 → ℂ :=
  ![constantCoeff (pderiv 1 p), constantCoeff (pderiv 0 (pderiv 0 p)), constantCoeff (pderiv 0 (pderiv 1 p)),
    constantCoeff (pderiv 0 (pderiv 0 (pderiv 0 p)))]

theorem Dx_mul (p q : P) : Dx (p * q) = ev p * Dx q + ev q * Dx p := by
  simp [Dx, ev, Derivation.leibniz]

theorem T_mul (p q : P) (hp : Dx p = 0) (hq : Dx q = 0) : T (p * q) = ev p • T q + ev q • T p := by
  simp only [Dx] at hp hq
  funext i
  fin_cases i <;> simp [T, ev, Derivation.leibniz, hp, hq] <;> ring

theorem key (s : Set P) (hs : ∀ a ∈ s, Dx a = 0) (p : P) (hp : p ∈ Algebra.adjoin ℂ s) :
    Dx p = 0 ∧ T p ∈ Submodule.span ℂ (T '' s) := by
  induction hp using Algebra.adjoin_induction with
  | mem a ha => exact ⟨hs a ha, Submodule.subset_span ⟨a, ha, rfl⟩⟩
  | algebraMap c =>
    refine ⟨by simp [Dx], ?_⟩
    have : T (algebraMap ℂ P c) = 0 := by
      funext i; fin_cases i <;> simp [T]
    rw [this]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    refine ⟨by have h1 := ha.1; have h2 := hb.1; simp only [Dx] at h1 h2 ⊢; simp [h1, h2], ?_⟩
    have : T (a + b) = T a + T b := by
      funext i; fin_cases i <;> simp [T]
    rw [this]; exact Submodule.add_mem _ ha.2 hb.2
  | mul a b _ _ ha hb =>
    refine ⟨by rw [Dx_mul, ha.1, hb.1]; simp, ?_⟩
    rw [T_mul a b ha.1 hb.1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb.2) (Submodule.smul_mem _ _ ha.2)

noncomputable def ff : Fin 4 → P := ![X 1, X 0 ^ 2, X 0 * X 1, X 0 ^ 3]

theorem c2 : (2 : P) = C 2 := (map_ofNat C 2).symm
theorem c3 : (3 : P) = C 3 := (map_ofNat C 3).symm
theorem T_ff (j k : Fin 4) : T (ff j) k = if j = k then ![1, 2, 1, 6] j else 0 := by
  fin_cases j <;> fin_cases k <;> simp [T, ff, Derivation.leibniz, Derivation.leibniz_pow, c2, c3] <;> norm_num

theorem Dx_ff (j : Fin 4) : Dx (ff j) = 0 := by
  fin_cases j <;> simp [Dx, ff, Derivation.leibniz, Derivation.leibniz_pow]

theorem indep (j : Fin 4) : ff j ∉ Algebra.adjoin ℂ (ff '' {k | k ≠ j}) := by
  intro h
  have := (key _ (by rintro _ ⟨k, _, rfl⟩; exact Dx_ff k) _ h).2
  have hle : Submodule.span ℂ (T '' (ff '' {k | k ≠ j})) ≤ LinearMap.ker (LinearMap.proj j : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, T_ff]
    rw [if_neg hk]
  have h2 := hle this
  simp only [LinearMap.mem_ker, LinearMap.proj_apply, T_ff, if_pos] at h2
  fin_cases j <;> simp at h2

noncomputable abbrev S : Subalgebra ℂ P := Algebra.adjoin ℂ (Set.range ff)

theorem ffm (k : Fin 4) : ff k ∈ S := Algebra.subset_adjoin ⟨k, rfl⟩

theorem xpow (a : ℕ) (ha : 2 ≤ a) : (X 0 : P) ^ a ∈ S := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with h | h | h
    · subst h; exact ffm 1
    · subst h; exact ffm 3
    · have : (X 0 : P) ^ a = X 0 ^ (a - 2) * X 0 ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [this]; exact Subalgebra.mul_mem _ (ih _ (by omega) (by omega)) (ffm 1)

theorem mono (u : Fin 2 →₀ ℕ) (a : ℂ) (hu : u ≠ Finsupp.single 0 1) : monomial u a ∈ S := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) ?_
  have hy : ∀ b, (X 1 : P) ^ b ∈ S := fun b => Subalgebra.pow_mem _ (ffm 0) b
  rcases (by omega : u 0 = 0 ∨ u 0 = 1 ∨ 2 ≤ u 0) with h | h | h
  · rw [h, pow_zero, one_mul]; exact hy _
  · have h1 : u 1 ≠ 0 := by
      intro h1; apply hu; ext i; fin_cases i <;> simp [h, h1]
    rw [h, pow_one, (by rw [← pow_succ']; congr 1; omega : (X 1 : P) ^ u 1 = X 1 * X 1 ^ (u 1 - 1)), ← mul_assoc]
    exact Subalgebra.mul_mem _ (ffm 2) (hy _)
  · exact Subalgebra.mul_mem _ (xpow _ h) (hy _)

theorem decomp (p : P) : ∃ r ∈ S, ∃ c : ℂ, p = r + C c * X 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    by_cases hu : u = Finsupp.single 0 1
    · refine ⟨0, Subalgebra.zero_mem _, a, ?_⟩
      rw [hu, zero_add, X, C_mul_monomial, mul_one]
    · exact ⟨_, mono u a hu, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr, c, rfl⟩ := hp
    obtain ⟨r', hr', c', rfl⟩ := hq
    exact ⟨r + r', Subalgebra.add_mem _ hr hr', c + c', by rw [C_add]; ring⟩

theorem DxS (r : P) (hr : r ∈ S) : Dx r = 0 :=
  (key _ (by rintro _ ⟨k, rfl⟩; exact Dx_ff k) r hr).1

theorem DxX : Dx (X 0 : P) = 1 := by simp [Dx]

theorem Dx_dec (r : P) (hr : r ∈ S) (c : ℂ) : Dx (r + C c * X 0) = c := by
  have := DxS r hr
  simp only [Dx] at this ⊢
  simp [this, Derivation.leibniz]

end H480138

open H480138 MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480138.main) := by
  intro h
  have hS : S ≠ ⊤ := by
    intro htop
    have : (X 0 : P) ∈ S := htop ▸ Algebra.mem_top
    have := DxS _ this
    rw [DxX] at this; exact one_ne_zero this
  obtain ⟨g, hle, hne⟩ := h 2 le_rfl ff indep hS
  have hg : ∀ i, Dx (g i) = 0 := by
    intro i
    by_contra hd
    obtain ⟨r, hr, c, hrc⟩ := decomp (g i)
    have hc : c = Dx (g i) := by rw [hrc, Dx_dec r hr c]
    have hc0 : c ≠ 0 := hc ▸ hd
    have hx : (X 0 : P) ∈ Algebra.adjoin ℂ (Set.range g) := by
      have e : (X 0 : P) = C c⁻¹ * (g i - r) := by
        rw [hrc, add_sub_cancel_left, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
      rw [e]
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨i, rfl⟩) (hle hr))
    apply hne
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hx
    · exact hle (ffm 0)
  have hk := key (Set.range g) (by rintro _ ⟨i, rfl⟩; exact hg i)
  let V := Submodule.span ℂ (T '' Set.range g)
  have hV : V = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin 4)).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem := (hk _ (hle (ffm k))).2
    have e : (Pi.basisFun ℂ (Fin 4)) k = ((![1, 2, 1, 6] : Fin 4 → ℂ) k)⁻¹ • T (ff k) := by
      funext j
      rw [Pi.basisFun_apply, Pi.smul_apply, T_ff, smul_eq_mul]
      by_cases hkj : k = j
      · subst hkj; fin_cases k <;> simp
      · simp [hkj, Pi.single_apply, Ne.symm hkj]
    rw [e]; exact Submodule.smul_mem _ _ hmem
  have h3 : Module.finrank ℂ V ≤ 3 := by
    have : T '' Set.range g = Set.range (T ∘ g) := by rw [← Set.range_comp]
    show Module.finrank ℂ (Submodule.span ℂ (T '' Set.range g)) ≤ 3
    rw [this]
    have := finrank_range_le_card (R := ℂ) (T ∘ g)
    simpa [Set.finrank] using this
  rw [hV, finrank_top, Module.finrank_fin_fun] at h3
  omega
