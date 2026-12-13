import OMAStatements.S_mo_198920
import Mathlib.GroupTheory.Perm.Basic

open OMA.S_mo_198920

namespace FastSequence

theorem fast (A B C : Type) [Group A] [Group B] [Group C] [Subsingleton C]
    (α : A →* B) (β : B →* C) : IsFast α β ↔ ∀ a : A, α a = 1 := by
  unfold IsFast
  constructor
  · intro h a
    apply MonoidHom.mem_ker.mp
    rw [← h]
    exact MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  · intro h
    apply Subgroup.ext
    intro a
    exact iff_of_true (MonoidHom.mem_ker.mpr (Subsingleton.elim _ _))
      (MonoidHom.mem_ker.mpr (h a))

end FastSequence

theorem OMA.solution : type_of% @OMA.S_mo_198920.main := by
  refine ⟨FastSequence.fast, ?_, ?_⟩
  · intro A B C _ _ _ _ α β
    unfold IsSlow
    constructor
    · intro h b
      have hb : β b ∈ β.range := MonoidHom.mem_range.mpr ⟨b, rfl⟩
      rw [← h] at hb
      obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hb
      rw [← ha, Subsingleton.elim a 1, map_one]
    · intro h
      apply Subgroup.ext
      intro c
      rw [MonoidHom.mem_range, MonoidHom.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨α a, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨1, (map_one _).trans (h b).symm⟩
  · let B := Equiv.Perm ℕ
    let K := (Abelianization.of (G := B)).ker
    refine ⟨K, B, inferInstance, inferInstance, K.subtype, ?_, ?_⟩
    · apply (FastSequence.fast _ _ _ _ _).mpr
      intro z
      refine QuotientGroup.induction_on z ?_
      intro k
      exact MonoidHom.mem_ker.mp k.property
    · intro h
      let x : B := Equiv.swap 0 1
      let y : B := Equiv.swap 1 2
      have hk : x * y * (y * x)⁻¹ ∈ K := by
        apply MonoidHom.mem_ker.mpr
        rw [map_mul, map_inv, map_mul, map_mul, mul_comm (Abelianization.of x),
          mul_inv_cancel]
      have he : x * y * (y * x)⁻¹ = 1 :=
        (FastSequence.fast _ _ _ _ _).mp h ⟨_, hk⟩
      have e : x * y = y * x := mul_inv_eq_one.mp he
      exact (by decide : (1 : ℕ) ≠ 2) (congrArg (fun p : B => p 0) e)
