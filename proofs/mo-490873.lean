import OMAStatements.S_mo_490873
import Mathlib

namespace OMA.H490873


lemma conv (G : Type) [Group G] [Fintype G] (f g : MonoidAlgebra ℤ G) (x : G) :
    (f * g).coeff x = ∑ y : G, f.coeff y * g.coeff (y⁻¹ * x) := by
  rw [MonoidAlgebra.mul_apply_left]
  exact Finsupp.sum_fintype _ _ (by intro i; simp)

lemma p1 (G : Type) [Group G] [Fintype G] (a : MulAut G) (f g : MonoidAlgebra ℤ G)
   (hf : ∀ x, f.coeff (a x) = f.coeff x) (hg : ∀ x, g.coeff (a x) = g.coeff x) (x : G) :
   (f * g).coeff (a x) = (f * g).coeff x := by
  rw [conv, conv]
  symm
  refine (Fintype.sum_equiv (MulAut.toPerm G a) _ _ (fun y => ?_))
  have e : (a y)⁻¹ * a x = a (y⁻¹ * x) := by rw [map_mul, map_inv]
  show _ = f.coeff (a y) * g.coeff ((a y)⁻¹ * a x)
  rw [e, hf, hg]

lemma p2 (G : Type) [Group G] [Fintype G] (H : Subgroup G) (f g : MonoidAlgebra ℤ G)
   (hf : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x, f.coeff (h₁ * x * h₂) = f.coeff x)
   (hg : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x, g.coeff (h₁ * x * h₂) = g.coeff x)
   (h₁ : G) (h₁m : h₁ ∈ H) (h₂ : G) (h₂m : h₂ ∈ H) (x : G) :
   (f * g).coeff (h₁ * x * h₂) = (f * g).coeff x := by
  rw [conv, conv]
  have key : ∀ y : G, g.coeff (y⁻¹ * (h₁ * x * h₂)) = g.coeff (y⁻¹ * (h₁ * x)) := by
    intro y
    have := hg 1 H.one_mem h₂ h₂m (y⁻¹ * (h₁ * x))
    simpa [mul_assoc] using this
  simp_rw [key]
  symm
  refine (Fintype.sum_equiv (Equiv.mulLeft h₁) _ _ (fun y => ?_))
  show f.coeff y * g.coeff (y⁻¹ * x) = f.coeff (h₁ * y) * g.coeff ((h₁ * y)⁻¹ * (h₁ * x))
  have e1 : f.coeff (h₁ * y) = f.coeff y := by
    simpa using hf h₁ h₁m 1 H.one_mem y
  have e2 : (h₁ * y)⁻¹ * (h₁ * x) = y⁻¹ * x := by group
  rw [e1, e2]

end OMA.H490873

theorem OMA.solution : type_of% @OMA.S_mo_490873.main := by
  intro G _ _
  exact ⟨fun A f g hf hg a ha x => OMA.H490873.p1 G a f g (hf a ha) (hg a ha) x,
    fun H f g hf hg h₁ h₁m h₂ h₂m x => OMA.H490873.p2 G H f g hf hg h₁ h₁m h₂ h₂m x⟩
