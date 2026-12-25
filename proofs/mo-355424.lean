import OMAStatements.S_mo_355424
import Mathlib

open Cardinal Ordinal OMA.S_mo_355424

namespace OMA_Helpers

lemma inj {ι : Type} [LinearOrder ι] (f : ι → W → W) (h : StrongChain f)
    (A : Set W) (hA : A.Infinite) :
    Function.Injective (fun (i : ι) (a : A) => f i a) := by
  have key : ∀ i j, i < j → (fun a : A => f i a) ≠ (fun a : A => f j a) := by
    intro i j hij e
    refine hA ((h i j hij).subset ?_)
    intro x hx
    have e' : f i x = f j x := congrFun e ⟨x, hx⟩
    simp [e']
  intro i j e
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd e (key i j hij)
  · exact hij
  · exact absurd e.symm (key j i hij)

lemma card_W : Cardinal.mk W = aleph 1 := by
  simp [W]

lemma bound {ι : Type} [LinearOrder ι] (f : ι → W → W) (h : StrongChain f) :
    Cardinal.mk ι ≤ continuum := by
  have hW : ℵ₀ ≤ Cardinal.mk W := by
    rw [card_W]
    exact aleph0_le_aleph 1
  obtain ⟨A, hA⟩ := Cardinal.le_mk_iff_exists_set.mp hW
  have hinf : A.Infinite := by
    rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, hA]
  have h1 := Cardinal.mk_le_of_injective (inj f h A hinf)
  have h2 : Cardinal.mk (A → W) = aleph 1 ^ ℵ₀ := by
    rw [← Cardinal.power_def, hA, card_W]
  rw [h2] at h1
  calc Cardinal.mk ι ≤ aleph 1 ^ ℵ₀ := h1
    _ ≤ continuum ^ ℵ₀ := Cardinal.power_le_power_right aleph_one_le_continuum
    _ = continuum := continuum_power_aleph0

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_355424.main := by
  refine ⟨fun ι _ f h => ⟨OMA_Helpers.inj f h, OMA_Helpers.bound f h⟩, fun f h => ?_,
    ⟨fun i _ => i, fun i j hij => ?_⟩⟩
  · have := OMA_Helpers.bound f h
    rwa [Cardinal.mk_ord_toType] at this
  · simp [hij]
