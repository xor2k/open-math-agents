import OMAStatements.S_mo_247188
import Mathlib

namespace OMA.P247188

open TrivSqZeroExt

/-- The abelian group `⨁ i, ℤ/2^i`: every element is killed by a power of `2`, but no
nonzero integer kills the whole group. -/
abbrev N : Type := Π₀ i : ℕ, ZMod (2 ^ i)

instance : Module ℤᵐᵒᵖ N :=
  Module.compHom N ((RingHom.id ℤ).fromOpposite (fun x y => mul_comm x y))

instance : IsCentralScalar ℤ N := ⟨fun _ _ => rfl⟩

/-- The idealization `ℤ ⋉ N`. -/
abbrev A : Type := TrivSqZeroExt ℤ N

theorem pow_two_smul (y : N) : ∃ n : ℕ, ((2 : ℤ) ^ n) • y = 0 := by
  induction y using DFinsupp.induction with
  | h0 => exact ⟨0, smul_zero _⟩
  | ha i b f _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨i + n, ?_⟩
    have h1 : ((2 : ℤ) ^ i) • (DFinsupp.single i b : N) = 0 := by
      rw [← DFinsupp.single_smul]
      have : ((2 : ℤ) ^ i) • b = 0 := by
        rw [zsmul_eq_mul]
        have h2 : (((2 : ℤ) ^ i : ℤ) : ZMod (2 ^ i)) = 0 := by
          have := ZMod.natCast_self (2 ^ i)
          push_cast at this ⊢
          exact this
        rw [h2, zero_mul]
      rw [this, DFinsupp.single_zero]
    have e1 : ((2 : ℤ) ^ (i + n)) • (DFinsupp.single i b : N) = 0 := by
      rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
    have e2 : ((2 : ℤ) ^ (i + n)) • f = 0 := by
      rw [pow_add, mul_smul, hn, smul_zero]
    rw [smul_add, e1, e2, add_zero]

theorem faithful (z : ℤ) (h : ∀ i : ℕ, z • (DFinsupp.single i 1 : N) = 0) : z = 0 := by
  have h1 := h z.natAbs
  rw [← DFinsupp.single_smul] at h1
  have h2 : z • (1 : ZMod (2 ^ z.natAbs)) = 0 := by
    have := DFunLike.congr_fun h1 z.natAbs
    simpa using this
  rw [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 ?_
  have : z.natAbs < 2 ^ z.natAbs := Nat.lt_two_pow_self
  simpa [Int.natAbs_pow] using this

/-- The prime ideal `0 ⋉ N`. -/
def P : Ideal A := RingHom.ker (fstHom ℤ ℤ N : A →ₐ[ℤ] ℤ).toRingHom

theorem mem_P (r : A) : r ∈ P ↔ r.fst = 0 := by
  simp [P, RingHom.mem_ker]

instance : P.IsPrime := RingHom.ker_isPrime _

theorem inl_mul_eq_zero (z : ℤ) (y : N) (h : z • y = 0) : (inl z : A) * inr y = 0 := by
  ext
  · simp
  · simp [h]

/-- The torsion of `A` with respect to `(2)` is `0 ⋉ N`. -/
theorem mem_torsion (r : A) :
    r ∈ OMA.S_mo_247188.torsion (Ideal.span {(inl 2 : A)}) A ↔ r.fst = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have h := hn ((inl 2 : A) ^ n) (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n)
    have h' := congrArg fst h
    rw [smul_eq_mul, fst_mul, fst_pow, fst_inl, fst_zero] at h'
    rcases mul_eq_zero.1 h' with h2 | h2
    · exact absurd h2 (pow_ne_zero n two_ne_zero)
    · exact h2
  · intro hr
    obtain ⟨n, hn⟩ := pow_two_smul r.snd
    refine ⟨n, fun s hs => ?_⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    have hr' : r = inr r.snd := by
      ext
      · simp [hr]
      · simp
    rw [smul_eq_mul, hr', mul_comm ((inl 2 : A) ^ n) c, mul_assoc, inl_pow,
      inl_mul_eq_zero _ _ hn, mul_zero]

theorem P_mem_quot : P ∈ OMA.S_mo_247188.Ass A
    (A ⧸ OMA.S_mo_247188.torsion (Ideal.span {(inl 2 : A)}) A) := by
  refine ⟨inferInstance, Submodule.Quotient.mk 1, fun r => ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one,
    mem_torsion, mem_P]

theorem P_not_mem : P ∉ OMA.S_mo_247188.Ass A A := by
  rintro ⟨_, x, hx⟩
  have hfst : x.fst = 0 := by
    apply faithful
    intro i
    have h1 : (inr (DFinsupp.single i 1) : A) ∈ P := by rw [mem_P]; simp
    have h2 := congrArg snd ((hx _).1 h1)
    simpa using h2
  obtain ⟨n, hn⟩ := pow_two_smul x.snd
  have hx' : x = inr x.snd := by
    ext
    · simp [hfst]
    · simp
  have h3 : (inl ((2 : ℤ) ^ n) : A) ∈ P := by
    rw [hx, smul_eq_mul, hx']
    exact inl_mul_eq_zero _ _ hn
  rw [mem_P, fst_inl] at h3
  exact pow_ne_zero n two_ne_zero h3

end OMA.P247188

open OMA.P247188 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247188.main) := by
  intro H
  have h := H A (Ideal.span {(TrivSqZeroExt.inl 2 : A)}) A ⟨{TrivSqZeroExt.inl 2}, by simp⟩
  have h2 := P_mem_quot
  rw [← h] at h2
  exact P_not_mem h2.1
