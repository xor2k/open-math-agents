import OMAStatements.S_mo_287648

namespace OMA.P_mo_287648

open Function MeasureTheory Set TopologicalSpace
open scoped CompactlySupported

/-- A compactly supported continuous real function on Baire space vanishes everywhere. -/
private theorem compactlySupported_eq_zero (f : C_c(ℕ → ℕ, ℝ)) :
    (f : (ℕ → ℕ) → ℝ) = 0 := by
  classical
  funext x
  by_contra hx
  obtain ⟨_, ⟨y, n, rfl⟩, _, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
      (show x ∈ support f from hx) f.continuous.isOpen_support
  -- The cylinder fixes only coordinates below `n`, so its projection at `n` is all of `ℕ`.
  have hfinite := (f.hasCompactSupport.image (continuous_apply n)).finite_of_discrete
  have huniv : (univ : Set ℕ) ⊆ (fun z : ℕ → ℕ => z n) '' tsupport f := by
    intro k _
    exact ⟨update y n k, subset_tsupport f (hsub (PiNat.update_mem_cylinder y n k)),
      update_self n k y⟩
  exact infinite_univ (hfinite.subset huniv)

end OMA.P_mo_287648

open MeasureTheory TopologicalSpace OMA.S_mo_287648

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287648.main) := by
  intro h
  have hvague : vagueTopology (ℕ → ℕ) = ⊤ := by
    simp only [vagueTopology, OMA.P_mo_287648.compactlySupported_eq_zero, Pi.zero_apply,
      integral_zero, induced_const, iInf_top]
  let : TopologicalSpace (LocallyFiniteMeasure (ℕ → ℕ)) := vagueTopology (ℕ → ℕ)
  have : PolishSpace (LocallyFiniteMeasure (ℕ → ℕ)) := h (ℕ → ℕ)
  let μ : LocallyFiniteMeasure (ℕ → ℕ) := ⟨Measure.dirac (fun _ => 0), inferInstance⟩
  let ν : LocallyFiniteMeasure (ℕ → ℕ) := ⟨Measure.dirac (fun _ => 1), inferInstance⟩
  have hnhds : nhds μ = nhds ν := by
    change @nhds _ (vagueTopology (ℕ → ℕ)) μ = @nhds _ (vagueTopology (ℕ → ℕ)) ν
    rw [hvague, nhds_top, nhds_top]
  have hdirac : Measure.dirac (fun _ : ℕ => 0) = Measure.dirac (fun _ : ℕ => 1) :=
    congrArg Subtype.val (nhds_injective hnhds)
  exact Nat.zero_ne_one (congrFun (injective_dirac hdirac) 0)
