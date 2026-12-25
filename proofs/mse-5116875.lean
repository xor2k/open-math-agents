import OMAStatements.S_mse_5116875

open OMA.S_mse_5116875
open Manifold
open scoped Manifold ContDiff BigOperators

namespace OMA.P_mse_5116875

private theorem rpPoint (P : ↥(RP 0)) : P.val = fun _ _ => 1 := by
  obtain ⟨v, hv, hP⟩ := P.property
  rw [hP]
  funext i j
  change (∑ k : Fin 1, v k ^ 2) = 1 at hv
  change Fin 1 at i j
  have hs : v 0 ^ 2 = 1 := by simpa only [Fin.sum_univ_one] using hv
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← pow_two, hs]

private theorem cpPoint (P : ↥(CP 0)) : P.val = fun _ _ => 1 := by
  obtain ⟨v, hv, hP⟩ := P.property
  rw [hP]
  funext i j
  change (∑ k : Fin 1, ‖v k‖ ^ 2) = 1 at hv
  change Fin 1 at i j
  have hs : ‖v 0‖ ^ 2 = 1 := by simpa only [Fin.sum_univ_one] using hv
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Complex.star_def, Complex.mul_conj']
  exact_mod_cast hs

private theorem pointDiffeomorph (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [Subsingleton M] (x : M) :
    Nonempty (Diffeomorph (𝓡 0) (𝓡 0) M (EuclideanSpace ℝ (Fin 0)) ∞) :=
  ⟨{ toEquiv := equivOfSubsingletonOfSubsingleton (fun _ => 0) (fun _ => x)
     contMDiff_toFun := contMDiff_const
     contMDiff_invFun := contMDiff_const }⟩

private theorem pointDimension (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [Subsingleton M] (x : M) : d = 0 := by
  by_contra h
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
  letI : PerfectSpace (EuclideanSpace ℝ (Fin d)) := perfectSpace_of_module ℝ _
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x
  have hx : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have he : e.target = {e x} := by
    apply Set.Subset.antisymm
    · intro y hy
      exact Set.mem_singleton_iff.mpr
        ((e.right_inv hy).symm.trans (congrArg e (Subsingleton.elim (e.symm y) x)))
    · exact Set.singleton_subset_iff.mpr hx
  exact not_isOpen_singleton (e x) (he ▸ e.open_target)

private theorem pointHomotopy (M Y : Type) [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [Subsingleton Y] (y : Y)
    (e : ContinuousMap.HomotopyEquiv M Y) :
    Nonempty (Diffeomorph (𝓡 0) (𝓡 0) M (EuclideanSpace ℝ (Fin 0)) ∞) := by
  letI : DiscreteTopology (EuclideanSpace ℝ (Fin 0)) :=
    discreteTopology_iff_isOpen_singleton.mpr fun p => by
      have hp : ({p} : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ :=
        Set.eq_univ_of_forall fun q => Set.mem_singleton_iff.mpr (Subsingleton.elim q p)
      rw [hp]
      exact isOpen_univ
  letI : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  obtain ⟨H⟩ := e.left_inv
  have he (x : M) : e.invFun (e.toFun x) = x := by
    let p := H.evalAt x
    exact p.source.symm.trans
      ((TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1).trans p.target)
  letI : Subsingleton M := ⟨fun a b =>
    (he a).symm.trans ((congrArg e.invFun (Subsingleton.elim (e.toFun a) (e.toFun b))).trans (he b))⟩
  exact pointDiffeomorph M (e.invFun y)

private theorem pointHomeomorph (d : ℕ) (M Y : Type) [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [Subsingleton Y] (y : Y)
    (e : M ≃ₜ Y) :
    d = 0 ∧ Nonempty (Diffeomorph (𝓡 d) (𝓡 0) M (EuclideanSpace ℝ (Fin 0)) ∞) := by
  letI : Subsingleton M := ⟨fun a b => e.injective (Subsingleton.elim (e a) (e b))⟩
  have hd := pointDimension d M (e.symm y)
  subst d
  exact ⟨rfl, pointDiffeomorph M (e.symm y)⟩

end OMA.P_mse_5116875

open OMA.P_mse_5116875

theorem OMA.solution : type_of% @OMA.S_mse_5116875.main := by
  letI : Subsingleton ↥(RP 0) :=
    ⟨fun a b => Subtype.ext ((rpPoint a).trans (rpPoint b).symm)⟩
  letI : Subsingleton ↥(CP 0) :=
    ⟨fun a b => Subtype.ext ((cpPoint a).trans (cpPoint b).symm)⟩
  have r : ↥(RP 0) := ⟨fun _ _ => 1, ⟨fun _ => 1, by simp, by simp⟩⟩
  have c : ↥(CP 0) := ⟨fun _ _ => 1, ⟨fun _ => 1, by simp, by simp⟩⟩
  constructor
  · intro d M _ _ _ h
    rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact pointHomeomorph d M _ r e
    · exact pointHomeomorph d M _ c e
  · intro M _ _ _ h
    rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact pointHomotopy M _ r e
    · exact pointHomotopy M _ c e
