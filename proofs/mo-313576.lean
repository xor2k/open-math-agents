import OMAStatements.S_mo_313576
import Mathlib

open Polynomial in
private lemma upper (d : ℕ) (hd : 2 ≤ d) (z y : ℂ) (hz : z ≠ 0) :
    {x : ℂ | z * x ^ d + x = y}.ncard ≤ d := by
  set p : ℂ[X] := C z * X ^ d + (X - C y) with hp
  have hdeg : p.natDegree = d := by
    have h1 : (X - C y : ℂ[X]).natDegree ≤ 1 := natDegree_X_sub_C_le y
    rw [hp, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow d z hz]
    rw [natDegree_C_mul_X_pow d z hz]; omega
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg; omega
  have hsub : {x : ℂ | z * x ^ d + x = y} ⊆ (p.roots.toFinset : Set ℂ) := by
    intro x hx
    have hx' : z * x ^ d + x = y := hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0]
    simp [hp, IsRoot, hx']
    linear_combination hx'
  calc _ ≤ (p.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ d := hdeg ▸ card_roots' p

private lemma exact (d : ℕ) (hd : 2 ≤ d) (z : ℂ) (hz : z ≠ 0) :
    {x : ℂ | z * x ^ d + x = 0}.ncard = d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 0 < n := by omega
  set c : ℂ := -z⁻¹
  have hset : {x : ℂ | z * x ^ (n+1) + x = 0} =
      ↑(insert (0:ℂ) (Polynomial.nthRoots n c).toFinset) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    constructor
    · intro h
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have : x * (z * x ^ n + 1) = 0 := by linear_combination h
        have h2 := (mul_eq_zero.mp this).resolve_left hx
        have : x ^ n = c := by
          simp only [c]; field_simp; linear_combination h2
        exact this
    · rintro (rfl | h)
      · simp
      · have : x ^ n = c := h
        rw [pow_succ, this]; simp only [c]; field_simp; ring
  have hcne : c ≠ 0 := by simp [c, hz]
  have hcard : Multiset.card (Polynomial.nthRoots n c) = n := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c hn
    rw [(Complex.isPrimitiveRoot_exp n hn.ne').card_nthRoots, if_pos ⟨y, hy⟩]
  have hnd : (Polynomial.nthRoots n c).Nodup :=
    (Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_nodup (a := c) hcne
  have h0 : (0:ℂ) ∉ (Polynomial.nthRoots n c).toFinset := by
    simp [Polynomial.mem_nthRoots hn, hn.ne', hcne.symm]
  rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem h0,
    Multiset.toFinset_card_of_nodup hnd, hcard]

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  refine ⟨⟨?_, ?_⟩, fun z hz => ⟨fun y => upper d hd z y hz, exact d hd z hz⟩⟩
  · intro a b h; simpa using h
  · intro y; exact ⟨y, by simp⟩
