import OMAStatements.S_mo_10125
import Mathlib

open TrivSqZeroExt

noncomputable section

namespace OMA_Helpers

instance instOpMod : Module ℤ_[2]ᵐᵒᵖ ℚ_[2] :=
  Module.compHom ℚ_[2] (RingEquiv.toOpposite ℤ_[2]).symm.toRingHom

instance : IsCentralScalar ℤ_[2] ℚ_[2] :=
  ⟨fun r m => by
    show ((RingEquiv.toOpposite ℤ_[2]).symm (MulOpposite.op r)) • m = r • m
    rfl⟩

abbrev T := TrivSqZeroExt ℤ_[2] ℚ_[2]

instance : IsLocalRing T :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst]
    simpa using IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst)

def gg : T →+* T := (inlHom ℤ_[2] ℚ_[2]).comp (fstHom ℤ_[2] ℤ_[2] ℚ_[2]).toRingHom

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_10125.main := by
  refine ⟨CommRingCat.of OMA_Helpers.T, CommRingCat.of OMA_Helpers.T, inferInstance, inferInstance, RingHom.id _, OMA_Helpers.gg, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun F : OMA_Helpers.T →+* OMA_Helpers.T => (F (inr (1 : ℚ_[2]))).snd) h
    simp [OMA_Helpers.gg] at this
  · exact inferInstance
  · constructor
    intro a ha
    rw [isUnit_iff_isUnit_fst] at ha ⊢
    simpa [OMA_Helpers.gg] using ha
  · intro R φ hφ
    have key : ∀ b : ℚ_[2], φ (inr b) = 0 := by
      intro b
      have h2 : (inl (2 : ℤ_[2]) : OMA_Helpers.T) ∈ IsLocalRing.maximalIdeal (CommRingCat.of OMA_Helpers.T) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]
        simpa using PadicInt.p_nonunit (p := 2)
      obtain ⟨N, hN⟩ := hφ _ h2
      have e : (inl (2:ℤ_[2]) : OMA_Helpers.T)^N = inl (2^N) :=
        (map_pow (inlHom ℤ_[2] ℚ_[2]) 2 N).symm
      have c2 : (((2 : ℤ_[2]) : ℚ_[2])) = 2 := PadicInt.coe_natCast (p := 2) 2
      have : (inr b : OMA_Helpers.T) = (inl (2 : ℤ_[2]))^N * inr (b / (2:ℚ_[2])^N) := by
        rw [e, inl_mul_inr]
        congr 1
        simp [Algebra.smul_def]
        field_simp
        rw [c2]
      rw [this, map_mul, map_pow, hN, zero_mul]
    ext x
    have hx := inl_fst_add_inr_snd_eq x
    simp only [RingHom.comp_apply]
    conv_lhs => rw [← hx]
    simp [OMA_Helpers.gg, key]
