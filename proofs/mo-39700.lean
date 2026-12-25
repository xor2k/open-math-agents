import OMAStatements.S_mo_39700

open OMA.S_mo_39700

namespace OMA.P_mo_39700

noncomputable def posRealHomeomorph : PosReal ≃ₜ ℝ :=
  Real.expPartialHomeomorph.toHomeomorphSourceTarget.symm.trans (Homeomorph.Set.univ ℝ)

def splitPairs (n : ℕ) :
    (Fin n → ℝ × ℝ) ≃ₜ (Fin n → ℝ) × (Fin n → ℝ) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv f := by funext i; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def reindex {X : Type*} [TopologicalSpace X] {m n : ℕ} (h : m = n) :
    (Fin m → X) ≃ₜ (Fin n → X) :=
  Homeomorph.piCongrLeft (Y := fun _ => X) (finCongr h)

noncomputable def realBall (n : ℕ) :
    (Fin n → ℝ) ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.trans Homeomorph.unitBall

end OMA.P_mo_39700

open OMA.P_mo_39700

theorem OMA.solution : type_of% @OMA.S_mo_39700.main := by
  intro g s r hg
  let d := 6 * g + 2 * s + 4 * r - 6
  let a := 3 * g + s + r - 3
  let e := 6 * g + 3 * s + 4 * r - 6
  have hb : (a + r) + (a + r) = d := by dsimp [a, d]; omega
  have hd : e = d + s := by dsimp [d, e]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    exact ⟨by omega, by omega⟩
  · intro E F hF hEuler
    push_cast at hEuler
    exact ⟨by omega, by omega, by omega⟩
  · let p := posRealHomeomorph.prodCongr (Homeomorph.refl ℝ)
    exact ⟨(Fin.appendHomeomorph a r).trans
      ((Homeomorph.piCongrRight (fun _ => p)).trans
      ((splitPairs (a + r)).trans ((Fin.appendHomeomorph _ _).trans
        ((reindex hb).trans (realBall d)))))⟩
  · exact ⟨(reindex hd).trans ((Fin.appendHomeomorph d s).symm.trans
      (((Homeomorph.piCongrRight (fun _ => posRealHomeomorph)).trans
        (realBall d)).prodCongr (Homeomorph.refl (Fin s → PosReal))))⟩
  · exact ⟨(reindex hd).trans
      ((Homeomorph.piCongrRight (fun _ => posRealHomeomorph)).trans (realBall (d + s)))⟩
