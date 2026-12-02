import OMAStatements.S_mo_251956
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.IntegralDomain

open Module Matrix

private theorem exists_common_eigenvector {ι : Type*} (s : Finset ι) :
    ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (f : ι → End ℂ V), (∀ i j, Commute (f i) (f j)) →
        ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, ∃ c : ℂ, f i v = c • v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro V _ _ _ _ f hf
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, by simp⟩
  | @insert a s _ ih =>
      intro V _ _ _ _ f hf
      obtain ⟨μ, hμ⟩ := (f a).exists_eigenvalue
      let W := (f a).eigenspace μ
      let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hμ
      let g (i : ι) : End ℂ W :=
        (f i).restrict (End.mapsTo_genEigenspace_of_comm (hf a i) μ 1)
      have hg (i j : ι) : Commute (g i) (g j) := by
        change g i * g j = g j * g i
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact LinearMap.congr_fun (hf i j).eq (x : V)
      obtain ⟨v, hv, heig⟩ := ih g hg
      refine ⟨(v : V), fun h => hv (Subtype.ext h), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨μ, End.mem_eigenspace_iff.mp v.property⟩
      · obtain ⟨c, hc⟩ := heig i hi
        exact ⟨c, congrArg (fun w : W => (w : V)) hc⟩

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  classical
  intro n hn G hfin hcomm hfree
  let : Fintype G := Fintype.ofFinite G
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ρ : G →* End ℂ (Fin n → ℂ) :=
    toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp G.subtype)
  have hρ (a b : G) : Commute (ρ a) (ρ b) :=
    (show Commute a b from Subtype.ext (hcomm a a.property b b.property)).map ρ
  obtain ⟨v, hv, heig⟩ := exists_common_eigenvector Finset.univ ρ hρ
  choose χ hχ using fun a => heig a (Finset.mem_univ a)
  let φ : G →* ℂ :=
    { toFun := χ
      map_one' := by
        apply smul_left_injective ℂ hv
        change χ 1 • v = (1 : ℂ) • v
        rw [← hχ 1, map_one, End.one_apply, one_smul]
      map_mul' := fun a b => by
        apply smul_left_injective ℂ hv
        change χ (a * b) • v = (χ a * χ b) • v
        rw [← hχ (a * b), map_mul, End.mul_apply, hχ b, map_smul, hχ a, smul_smul, mul_comm] }
  apply isCyclic_of_injective_ringHom φ
  apply (injective_iff_map_eq_one φ).mpr
  intro a ha
  by_contra hne
  have hu := hfree a a.property (fun h => hne (Subtype.ext h))
  have hfix : (a.val : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = v := by
    change ρ a v = v
    change χ a = 1 at ha
    rw [hχ, ha, one_smul]
  apply hv (Matrix.mulVec_injective_of_isUnit hu ?_)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self, Matrix.mulVec_zero]
