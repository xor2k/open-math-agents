import OMAStatements.S_mo_202688

open OMA.S_mo_202688

namespace OMA.Mo202688

variable {k : Type} [Field k]

private lemma mulEps_eq (z : DualNumber k) :
    mulEps k z = TrivSqZeroExt.inr z.fst := by
  apply TrivSqZeroExt.ext
  · exact zero_mul z.fst
  · change 0 * z.snd + 1 * z.fst = z.fst
    rw [zero_mul, zero_add, one_mul]

private lemma mem_range_iff (z : DualNumber k) :
    z ∈ LinearMap.range (mulEps k) ↔ z.fst = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [mulEps_eq]
    rfl
  · intro hz
    refine ⟨TrivSqZeroExt.inl z.snd, ?_⟩
    rw [mulEps_eq]
    exact TrivSqZeroExt.ext hz.symm rfl

private lemma mulEps_zero_iff (z : DualNumber k) :
    mulEps k z = 0 ↔ z.fst = 0 := by
  rw [mulEps_eq]
  exact ⟨fun h => congrArg TrivSqZeroExt.snd h,
    fun h => by rw [h, TrivSqZeroExt.inr_zero]⟩

private lemma eps_smul_zero (x : TrivialMod k) :
    (DualNumber.eps : DualNumber k) • x = 0 :=
  congrArg TrivialMod.mk (zero_mul x.val)

private def homEquiv (k : Type) [Field k] :
    (DualNumber k →ₗ[DualNumber k] TrivialMod k) ≃ k where
  toFun f := (f 1).val
  invFun c := LinearMap.toSpanSingleton (DualNumber k) (TrivialMod k) ⟨c⟩
  left_inv f := by
    apply LinearMap.ext_ring
    exact LinearMap.toSpanSingleton_apply_one _ _ (f 1)
  right_inv c := by
    exact one_mul c

end OMA.Mo202688

open OMA.Mo202688

theorem OMA.solution : type_of% @OMA.S_mo_202688.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ⟨homEquiv k⟩, ?_⟩
  · ext z
    rw [mem_range_iff, LinearMap.mem_ker, mulEps_zero_iff]
  · ext z
    rw [mem_range_iff, LinearMap.mem_ker]
    exact ⟨fun h => congrArg TrivialMod.mk h, fun h => congrArg TrivialMod.val h⟩
  · rintro ⟨c⟩
    exact ⟨TrivSqZeroExt.inl c, rfl⟩
  · intro f
    apply LinearMap.ext
    intro z
    change f ((DualNumber.eps : DualNumber k) • z) = 0
    rw [map_smul, eps_smul_zero]
  · rintro ⟨s, hs⟩
    have h : mulEps k (s ⟨1⟩) = 0 := by
      change (DualNumber.eps : DualNumber k) • s ⟨1⟩ = 0
      rw [← s.map_smul, eps_smul_zero, map_zero]
    have h1 : (s ⟨1⟩).fst = 1 := congrArg TrivialMod.val (hs ⟨1⟩)
    exact one_ne_zero (h1.symm.trans ((mulEps_zero_iff _).mp h))
