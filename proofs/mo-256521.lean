import OMAStatements.S_mo_256521
import Mathlib

open OMA.S_mo_256521

theorem OMA.solution : type_of% @OMA.S_mo_256521.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Heegaard splitting Euler characteristic = 0
    intro g; omega
  · -- (2) Compression body Euler characteristic identity
    intro h k; push_cast; ring
  · -- (3) Stabilizer isomorphism under f |-> g2 * f * g1
    intro M _ S1 S2 f g1 g2 hg1 hg2
    dsimp only
    let stab : M → Subgroup M := fun x => S1 ⊓ S2.map (MulEquiv.toMonoidHom (MulAut.conj x⁻¹))
    have hmem : ∀ x y : M, y ∈ stab x ↔ y ∈ S1 ∧ x * y * x⁻¹ ∈ S2 := by
      intro x y
      simp only [stab, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨hy1, z, hz2, hzy⟩
        refine ⟨hy1, ?_⟩
        have : x * y * x⁻¹ = z := by rw [← hzy]; group
        rwa [this]
      · rintro ⟨hy1, hxy⟩
        exact ⟨hy1, x * y * x⁻¹, hxy, by group⟩
    have hfwd : ∀ y : M, y ∈ stab f → g1⁻¹ * y * g1 ∈ stab (g2 * f * g1) := by
      intro y hy
      rw [hmem] at hy ⊢
      refine ⟨S1.mul_mem (S1.mul_mem (S1.inv_mem hg1) hy.1) hg1, ?_⟩
      have heq : (g2 * f * g1) * (g1⁻¹ * y * g1) * (g2 * f * g1)⁻¹ = g2 * (f * y * f⁻¹) * g2⁻¹ := by
        group
      rw [heq]
      exact S2.mul_mem (S2.mul_mem hg2 hy.2) (S2.inv_mem hg2)
    have hbwd : ∀ z : M, z ∈ stab (g2 * f * g1) → g1 * z * g1⁻¹ ∈ stab f := by
      intro z hz
      rw [hmem] at hz ⊢
      refine ⟨S1.mul_mem (S1.mul_mem hg1 hz.1) (S1.inv_mem hg1), ?_⟩
      have heq : f * (g1 * z * g1⁻¹) * f⁻¹ =
          g2⁻¹ * ((g2 * f * g1) * z * (g2 * f * g1)⁻¹) * g2 := by group
      rw [heq]
      exact S2.mul_mem (S2.mul_mem (S2.inv_mem hg2) hz.2) hg2
    refine ⟨{
      toFun := fun y => ⟨g1⁻¹ * y.1 * g1, hfwd y.1 y.2⟩
      invFun := fun z => ⟨g1 * z.1 * g1⁻¹, hbwd z.1 z.2⟩
      left_inv := fun y => Subtype.ext (by group)
      right_inv := fun z => Subtype.ext (by group)
      map_mul' := fun y₁ y₂ => Subtype.ext (by change g1⁻¹ * (y₁.1 * y₂.1) * g1 = (g1⁻¹ * y₁.1 * g1) * (g1⁻¹ * y₂.1 * g1); group)
    }⟩
  · -- (4) Hempel distance >= 4 implies disjoint and no distance-1 bridge
    intro C _ A B hdist
    refine ⟨Set.disjoint_left.mpr fun a ha hb => ?_, fun a ha b hb c ⟨hac, hcb⟩ => ?_⟩
    · have h := hdist a ha a hb
      rw [dist_self] at h
      linarith
    · have h := hdist a ha b hb
      have htri := dist_triangle a c b
      linarith
