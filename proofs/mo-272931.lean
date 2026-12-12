import OMAStatements.S_mo_272931
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Function

namespace OMA.Mo272931Proof

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {h : ℕ} {Γ : Submodule K H}

private def contract (b : Fin h → H)
    (ω : AlternatingMap K H K (Fin (h + 1))) : H →ₗ[K] K where
  toFun w := ω (Fin.snoc b w)
  map_add' x y := ω.toMultilinearMap.snoc_add b x y
  map_smul' c x := ω.toMultilinearMap.snoc_smul b c x

private theorem contract_vanishes (b : Module.Basis (Fin h) K Γ)
    (ω : AlternatingMap K H K (Fin (h + 1))) :
    Γ ≤ LinearMap.ker (contract (fun i => (b i : H)) ω) := by
  have he : (contract (fun i => (b i : H)) ω).comp Γ.subtype = 0 := by
    apply b.ext
    intro i
    change ω (Fin.snoc (fun j => (b j : H)) (b i : H)) = 0
    apply ω.map_eq_zero_of_eq _ (i := i.castSucc) (j := Fin.last h)
    · simp
    · exact Fin.castSucc_ne_last i
  intro w hw
  exact LinearMap.congr_fun he ⟨w, hw⟩

private noncomputable def descend (b : Module.Basis (Fin h) K Γ) :
    AlternatingMap K H K (Fin (h + 1)) →ₗ[K] ((H ⧸ Γ) →ₗ[K] K) where
  toFun ω := Γ.liftQ (contract (fun i => (b i : H)) ω) (contract_vanishes b ω)
  map_add' _ω _η := Γ.quot_hom_ext _ _ fun _w => rfl
  map_smul' _c _ω := Γ.quot_hom_ext _ _ fun _w => rfl

end OMA.Mo272931Proof

theorem OMA.solution : type_of% @OMA.S_mo_272931.main := by
  intro K H _ _ _ _ h hdim Γ b
  classical
  let a : Fin h → H := fun i => (b i : H)
  have ha : LinearIndependent K a :=
    b.linearIndependent.map' Γ.subtype (Submodule.ker_subtype Γ)
  obtain ⟨v, hv⟩ := exists_linearIndependent_snoc_of_lt_finrank ha (by omega)
  let B : Module.Basis (Fin (h + 1)) K H :=
    basisOfLinearIndependentOfCardEqFinrank' (Fin.snoc a v) hv (by simp [hdim])
  have hB : (B : Fin (h + 1) → H) = Fin.snoc a v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  let f := OMA.Mo272931Proof.descend b
  have hf (ω : AlternatingMap K H K (Fin (h + 1))) (w : H) :
      f ω (Submodule.Quotient.mk w) = ω (Fin.snoc a w) := rfl
  have hdet : f B.det (Submodule.Quotient.mk v) = 1 := by
    rw [hf, ← hB, B.det_self]
  have hinj : Injective f := by
    intro ω η he
    have hh : ω B = η B := by
      rw [hB, ← hf, ← hf, he]
    rw [ω.eq_smul_basis_det B, η.eq_smul_basis_det B, hh]
  have hsurj : Surjective f := by
    intro g
    refine ⟨g (Submodule.Quotient.mk v) • B.det, ?_⟩
    let ω := g (Submodule.Quotient.mk v) • B.det
    change f ω = g
    have hcomp : (f ω).comp Γ.mkQ = g.comp Γ.mkQ := by
      apply B.ext
      intro i
      change f ω (Submodule.Quotient.mk (B i)) = g (Submodule.Quotient.mk (B i))
      have hi := congrFun hB i
      simp only [hi]
      induction i using Fin.lastCases with
      | cast j =>
          rw [Fin.snoc_castSucc]
          have hz : (Submodule.Quotient.mk (a j) : H ⧸ Γ) = 0 := by
            change a j ∈ LinearMap.ker Γ.mkQ
            rw [Submodule.ker_mkQ]
            exact (b j).property
          rw [hz, map_zero, map_zero]
      | last =>
          rw [Fin.snoc_last]
          simp [ω, map_smul, hdet]
    exact Γ.quot_hom_ext _ _ (LinearMap.congr_fun hcomp)
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩
