import OMAStatements.S_mo_431960

namespace OMA.Mo431960

open OMA.S_mo_431960

private theorem two_mul_two : (2 : A) * 2 = 0 := by decide

private def evalTwo : B →ₐ[A] A :=
  TrivSqZeroExt.liftEquivOfComm
    ⟨LinearMap.toSpanSingleton A A (2 : A), by
      intro x y
      change (x * 2) * (y * 2) = 0
      calc
        (x * 2) * (y * 2) = (x * y) * (2 * 2) := by ring
        _ = 0 := by rw [two_mul_two, mul_zero]⟩

private theorem evalTwo_apply (x : B) : evalTwo x = x.fst + x.snd * 2 := rfl

end OMA.Mo431960

open OMA.S_mo_431960 OMA.Mo431960 in
theorem OMA.solution : type_of% @OMA.S_mo_431960.main := by
  refine ⟨evalTwo, TrivSqZeroExt.fstHom A A A, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨TrivSqZeroExt.inl a, (evalTwo.commutes a).trans rfl⟩
  · exact TrivSqZeroExt.fst_surjective
  · intro p hp
    have hmem : (2 : A) ∈ p :=
      (hp.mem_or_mem_of_mul_eq_zero two_mul_two).elim id id
    have hzero : Ideal.Quotient.mk p (2 : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    apply RingHom.ext
    intro x
    change Ideal.Quotient.mk p (evalTwo x) = Ideal.Quotient.mk p x.fst
    rw [evalTwo_apply, map_add, map_mul, hzero, mul_zero, add_zero]
  · rintro ⟨h, heq⟩
    have hz : h 0 = evalTwo (TrivSqZeroExt.inr 1) :=
      AlgHom.congr_fun heq (TrivSqZeroExt.inr 1)
    rw [map_zero, evalTwo_apply] at hz
    change (0 : A) = 0 + 1 * 2 at hz
    have hne : (0 : A) ≠ 2 := by decide
    exact hne (by simpa only [zero_add, one_mul] using hz)
