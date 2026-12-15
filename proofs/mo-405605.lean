import OMAStatements.S_mo_405605

open CategoryTheory OMA.S_mo_405605

namespace OMA_Helpers

variable (p : ℕ) (A : Type*) [AddCommGroup A]

def shift (x : cover p A) : cover p A :=
  ⟨fun n => x.val (n + 1), fun n => x.property (n + 1)⟩

theorem unit_p :
    IsUnit (algebraMap ℤ (Module.End ℤ (cover p A)) (p : ℤ)) := by
  rw [Module.End.isUnit_iff, Function.bijective_iff_has_inverse]
  refine ⟨shift p A, ?_, ?_⟩
  · intro x
    rw [Module.algebraMap_end_apply, Nat.cast_smul_eq_nsmul]
    apply Subtype.ext
    funext n
    exact x.property n
  · intro x
    rw [Module.algebraMap_end_apply, Nat.cast_smul_eq_nsmul]
    apply Subtype.ext
    funext n
    exact x.property n

theorem localized (h : ∀ a : A, ∃ k : ℕ, p ^ k • a = 0) :
    IsLocalizedModule (Submonoid.powers (p : ℤ)) (tate p A).subtype := by
  constructor
  · rintro ⟨s, k, rfl⟩
    change IsUnit (algebraMap ℤ (Module.End ℤ (cover p A)) ((p : ℤ) ^ k))
    rw [map_pow]
    exact (unit_p p A).pow k
  · intro x
    obtain ⟨k, hk⟩ := h (x.val 0)
    let s : Submonoid.powers (p : ℤ) := ⟨(p : ℤ) ^ k, k, rfl⟩
    have hs : s • x ∈ tate p A := by
      change (p : ℤ) ^ k • x.val 0 = 0
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      exact hk
    exact ⟨(⟨s • x, hs⟩, s), rfl⟩
  · intro x y he
    exact ⟨1, congrArg (fun z : tate p A => (1 : Submonoid.powers (p : ℤ)) • z)
      (Subtype.ext he)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_405605.main := by
  intro p _ G hG R
  have torsion (S : CommRingCat) (hS : IsNilpotent (p : S)) (a : G.obj S) :
      ∃ k : ℕ, p ^ k • a = 0 := by
    obtain ⟨L, _, kill, exhaust⟩ := hG S hS
    obtain ⟨k, hk⟩ := exhaust a
    exact ⟨k, kill k a hk⟩
  constructor
  · intro _ x n
    let I := Ideal.span {(p : R)} ^ n
    have hn : IsNilpotent (p : R ⧸ I) := by
      refine ⟨n, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
    let f := (reduction p G R n).hom
    obtain ⟨k, hk⟩ := torsion (CommRingCat.of (R ⧸ I)) hn (f x)
    refine Filter.eventually_atTop.2 ⟨k, ?_⟩
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    change f (p ^ (k + d) • x) = 0
    rw [map_nsmul, add_comm k d, pow_add, mul_smul, hk, smul_zero]
  · intro hR
    exact OMA_Helpers.localized p (G.obj R) (torsion R hR)
