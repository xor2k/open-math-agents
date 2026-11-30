import OMAStatements.S_mo_168241
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_168241.main := by
  classical
  intro F K _ _ _ _ _ _ hr
  have hfin : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  -- the good functions
  let good : (K → K) → Prop := fun f =>
    (∀ a : F, ∀ x, f (a • x) = a • f x) ∧ (∀ x, Algebra.trace F K (x * f x) = 0)
  let P : Finset (K × K) := univ.filter (fun p : K × K => p.1 ≠ p.2)
  -- count of the kernel
  have hker : ∀ s : Finset (K × K),
      (((univ : Finset (K → K)).filter
        (fun f => good f ∧ ∀ p ∈ s, f p.1 = f p.2)).card : ℤ)
      = (Fintype.card F : ℤ) ^ (3 * Fintype.card K -
          Module.finrank F (OMA.S_mo_168241.equations F K s).range) := by
    intro s
    set E := OMA.S_mo_168241.equations F K s with hE
    have hmem : ∀ f : K → K, f ∈ LinearMap.ker E ↔ good f ∧ ∀ p ∈ s, f p.1 = f p.2 := by
      intro f
      rw [LinearMap.mem_ker, hE]
      simp only [OMA.S_mo_168241.equations, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
        funext_iff, Pi.zero_apply, sub_eq_zero]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨fun a x => h1 (a, x), h2⟩, fun p hp => h3 ⟨p, hp⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun p => h1 p.1 p.2, h2, fun p => h3 p.1 p.2⟩
    have hcard : ((univ : Finset (K → K)).filter
        (fun f => good f ∧ ∀ p ∈ s, f p.1 = f p.2)).card = Nat.card (LinearMap.ker E) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext f
      simp only [mem_filter, mem_univ, true_and]
      exact (hmem f).symm
    have hrn := LinearMap.finrank_range_add_finrank_ker E
    have hdim : Module.finrank F (K → K) = 3 * Fintype.card K := by
      rw [Module.finrank_pi_fintype]
      simp [hr, mul_comm]
    have hk : Module.finrank F (LinearMap.ker E) = 3 * Fintype.card K -
        Module.finrank F E.range := by omega
    rw [hcard, Module.natCard_eq_pow_finrank (K := F), hk]
    simp [Nat.card_eq_fintype_card]
  -- the indicator expansion
  have hind : ∀ f : K → K, (if (Function.Bijective f ∧ good f) then (1 : ℤ) else 0)
      = ∑ s ∈ P.powerset, (-1 : ℤ) ^ s.card *
          (if (good f ∧ ∀ p ∈ s, f p.1 = f p.2) then 1 else 0) := by
    intro f
    have hb : Function.Bijective f ↔ ∀ p ∈ P, f p.1 ≠ f p.2 := by
      rw [← Finite.injective_iff_bijective]
      constructor
      · intro h p hp hcon
        simp only [P, mem_filter, mem_univ, true_and] at hp
        exact hp (h hcon)
      · intro h x y hxy
        by_contra hne
        exact h (x, y) (by simp [P, hne]) hxy
    have hprod : ∏ p ∈ P, (1 + (-(if f p.1 = f p.2 then (1 : ℤ) else 0)))
        = if (∀ p ∈ P, f p.1 ≠ f p.2) then 1 else 0 := by
      by_cases h : ∀ p ∈ P, f p.1 ≠ f p.2
      · rw [if_pos h]
        refine Finset.prod_eq_one fun p hp => ?_
        simp [h p hp]
      · rw [if_neg h]
        push Not at h
        obtain ⟨p, hp, hpe⟩ := h
        exact Finset.prod_eq_zero hp (by simp [hpe])
    rw [Finset.prod_one_add] at hprod
    have hsum : ∀ s ∈ P.powerset, ∏ p ∈ s, (-(if f p.1 = f p.2 then (1 : ℤ) else 0))
        = (-1 : ℤ) ^ s.card * (if (∀ p ∈ s, f p.1 = f p.2) then 1 else 0) := by
      intro s _
      rw [Finset.prod_neg]
      congr 1
      by_cases h : ∀ p ∈ s, f p.1 = f p.2
      · rw [if_pos h]
        exact Finset.prod_eq_one fun p hp => by simp [h p hp]
      · rw [if_neg h]
        push Not at h
        obtain ⟨p, hp, hpe⟩ := h
        exact Finset.prod_eq_zero hp (by simp [hpe])
    rw [Finset.sum_congr rfl hsum] at hprod
    by_cases hg : good f
    · have e1 : (if (Function.Bijective f ∧ good f) then (1 : ℤ) else 0)
          = if (∀ p ∈ P, f p.1 ≠ f p.2) then 1 else 0 := by
        simp only [hg, and_true]
        exact if_congr hb rfl rfl
      rw [e1, ← hprod]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [hg]
    · simp [hg]
  have hcount : Nat.card {f : K → K // Function.Bijective f ∧
      (∀ a : F, ∀ x, f (a • x) = a • f x) ∧ (∀ x, Algebra.trace F K (x * f x) = 0)}
      = ((univ : Finset (K → K)).filter (fun f => Function.Bijective f ∧ good f)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcount, Finset.card_filter]
  push_cast
  simp_rw [hind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hker s, ← Finset.mul_sum, Finset.card_filter]
  push_cast
  rfl
