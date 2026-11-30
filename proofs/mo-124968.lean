import OMAStatements.S_mo_124968
import Mathlib

namespace OMA.P_mo_124968

open scoped BigOperators
open OMA.S_mo_124968

/-- dual coordinates in the basis made of p and the monomials other than a0 -/
noncomputable def psi {n d : ℕ} (p : Poly n d) (a0 a : Exponent n d) : Poly n d →ₗ[ℚ] ℚ :=
  if a = a0 then (p a0)⁻¹ • LinearMap.proj a0
  else LinearMap.proj a - (p a * (p a0)⁻¹) • LinearMap.proj a0

lemma psi_self {n d : ℕ} (p : Poly n d) (a0 : Exponent n d) (q : Poly n d) :
    psi p a0 a0 q = (p a0)⁻¹ * q a0 := by
  simp [psi]

lemma psi_ne {n d : ℕ} (p : Poly n d) (a0 a : Exponent n d) (h : a ≠ a0) (q : Poly n d) :
    psi p a0 a q = q a - p a * (p a0)⁻¹ * q a0 := by
  simp [psi, h]

lemma psi_cont {n d : ℕ} (p : Poly n d) (a0 a : Exponent n d) :
    Continuous (fun q : Poly n d => psi p a0 a q) := by
  by_cases h : a = a0
  · subst h
    simp only [psi_self]
    fun_prop
  · simp only [psi_ne p a0 a h]
    fun_prop

lemma core (n d : ℕ) (p : Poly n d) (hp : p ∈ nonnegative n d) (a0 : Exponent n d)
    (h0 : p a0 ≠ 0) :
    ∃ Φ : Set (Poly n d →ₗ[ℚ] ℚ), Φ.Finite ∧
      (interior (nef n d Φ)).Nonempty ∧ p ∈ nef n d Φ ∧ nef n d Φ ⊆ nonnegative n d := by
  classical
  refine ⟨Set.range (psi p a0), Set.finite_range _, ?_, ?_, ?_⟩
  · -- interior
    let q0 : Poly n d := fun a => if a = a0 then p a0 else p a + 1
    have hopen : IsOpen {q : Poly n d | ∀ a, 0 < psi p a0 a q} := by
      have : {q : Poly n d | ∀ a, 0 < psi p a0 a q} = ⋂ a, {q : Poly n d | 0 < psi p a0 a q} := by
        ext q; simp
      rw [this]
      exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (psi_cont p a0 a)
    have hsub : {q : Poly n d | ∀ a, 0 < psi p a0 a q} ⊆ nef n d (Set.range (psi p a0)) := by
      rintro q hq φ ⟨a, rfl⟩
      exact (hq a).le
    refine ⟨q0, interior_maximal hsub hopen ?_⟩
    intro a
    by_cases h : a = a0
    · subst h
      rw [psi_self]
      simp [q0, h0]
    · rw [psi_ne p a0 a h]
      simp only [q0, if_neg h, if_true]
      have : p a * (p a0)⁻¹ * p a0 = p a := by field_simp
      rw [this]
      simp
  · rintro φ ⟨a, rfl⟩
    by_cases h : a = a0
    · subst h
      rw [psi_self]
      simp [h0]
    · rw [psi_ne p a0 a h]
      have : p a * (p a0)⁻¹ * p a0 = p a := by field_simp
      rw [this]
      simp
  · intro q hq
    have hc : 0 ≤ (p a0)⁻¹ * q a0 := by
      have := hq (psi p a0 a0) ⟨a0, rfl⟩
      rwa [psi_self] at this
    have hr : ∀ a, 0 ≤ q a - (p a0)⁻¹ * q a0 * p a := by
      intro a
      by_cases h : a = a0
      · subst h
        have : (p a)⁻¹ * q a * p a = q a := by field_simp
        rw [this]
        simp
      · have := hq (psi p a0 a) ⟨a, rfl⟩
        rw [psi_ne p a0 a h] at this
        linarith
    change ∀ x : Fin n → ℕ,
      0 ≤ ∑ a : Exponent n d, q a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val)
    intro x
    have hpx : 0 ≤ ∑ a : Exponent n d, p a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val) := hp x
    have hm : ∀ a : Exponent n d, 0 ≤ ∏ i : Fin n, (x i : ℚ) ^ (a.val i).val :=
      fun a => Finset.prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
    have e : ∑ a : Exponent n d, q a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val)
        = (p a0)⁻¹ * q a0 * ∑ a : Exponent n d, p a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val)
          + ∑ a : Exponent n d, (q a - (p a0)⁻¹ * q a0 * p a)
              * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e]
    exact add_nonneg (mul_nonneg hc hpx)
      (Finset.sum_nonneg fun a _ => mul_nonneg (hr a) (hm a))

theorem key : type_of% @OMA.S_mo_124968.main := by
  classical
  intro n d p hp
  by_cases hz : ∃ a0, p a0 ≠ 0
  · obtain ⟨a0, h0⟩ := hz
    exact core n d p hp a0 h0
  · have hp0 : p = 0 := by
      funext a
      by_contra h
      exact hz ⟨a, h⟩
    -- use the constant polynomial one
    let z : Exponent n d := ⟨fun _ => 0, by simp⟩
    let u : Poly n d := fun a => if a = z then 1 else 0
    have hu : u ∈ nonnegative n d := by
      change ∀ x : Fin n → ℕ,
        0 ≤ ∑ a : Exponent n d, u a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val)
      intro x
      refine Finset.sum_nonneg fun a _ => mul_nonneg ?_
        (Finset.prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)
      simp only [u]
      split_ifs <;> norm_num
    obtain ⟨Φ, h1, h2, -, h4⟩ := core n d u hu z (by simp [u])
    refine ⟨Φ, h1, h2, ?_, h4⟩
    intro φ _
    rw [hp0]
    simp

end OMA.P_mo_124968

theorem OMA.solution : type_of% @OMA.S_mo_124968.main := OMA.P_mo_124968.key
