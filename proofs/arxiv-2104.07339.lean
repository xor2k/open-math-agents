import OMAStatements.S_arxiv_2104_07339

namespace OMA
open MvPolynomial

private noncomputable def evaluationRow {s : ℕ} (Q : Fin s → MvPolynomial (Fin 2) ℚ)
    (p : ℕ × ℕ) (i : Fin s) : ℚ :=
  eval ![(p.1 : ℚ), (p.2 : ℚ)] (Q i)

private theorem eq_zero_of_nat_grid {P : MvPolynomial (Fin 2) ℚ}
    (h : ∀ x y : ℕ, eval ![(x : ℚ), (y : ℚ)] P = 0) : P = 0 := by
  let N : Set ℚ := Set.range fun n : ℕ => (n : ℚ)
  have hN : N.Infinite := Set.infinite_range_of_injective Nat.cast_injective
  apply MvPolynomial.funext_set (fun _ => N) (fun _ => hN)
  intro w hw
  obtain ⟨x, hx⟩ := hw 0 (Set.mem_univ _)
  obtain ⟨y, hy⟩ := hw 1 (Set.mem_univ _)
  have he : ![(x : ℚ), (y : ℚ)] = w := by
    funext j
    fin_cases j
    · exact hx
    · exact hy
  rw [← he, h, map_zero]

/-- The rational evaluation rows span the whole coordinate space.
adapted from `range_dotMap_eq_top` in proofs/Arxiv.0805.3777.isMaxRank_three_three_five_bounds.lean. -/
private theorem span_evaluationRows {s : ℕ}
    (Q : Fin s → MvPolynomial (Fin 2) ℚ) (hQ : LinearIndependent ℚ Q) :
    Submodule.span ℚ (Set.range (evaluationRow Q)) = ⊤ := by
  classical
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro ψ hψ
  rw [Submodule.mem_dualAnnihilator] at hψ
  rw [Submodule.mem_bot]
  let c : Fin s → ℚ := fun i => ψ (fun j => if i = j then 1 else 0)
  have hc (v : Fin s → ℚ) : ψ v = ∑ i, v i * c i := by
    rw [LinearMap.pi_apply_eq_sum_univ ψ v]
    rfl
  have hsum : ∑ i, c i • Q i = 0 := by
    apply eq_zero_of_nat_grid
    intro x y
    have hz := hψ (evaluationRow Q (x, y)) (Submodule.subset_span ⟨(x, y), rfl⟩)
    rw [hc] at hz
    rw [map_sum]
    simp only [smul_eval]
    simpa only [evaluationRow, mul_comm] using hz
  have hc0 : ∀ i, c i = 0 := (Fintype.linearIndependent_iff.mp hQ) c hsum
  refine LinearMap.ext fun v => ?_
  simp [hc, hc0]

private theorem cast_evaluation (Q : MvPolynomial (Fin 2) ℚ) (x y : ℕ) :
    ((eval ![(x : ℚ), (y : ℚ)] Q : ℚ) : ℝ) =
      aeval ![(x : ℝ), (y : ℝ)] Q := by
  rw [aeval_def]
  change (algebraMap ℚ ℝ) (Q.eval₂ (RingHom.id ℚ) ![(x : ℚ), (y : ℚ)]) = _
  rw [hom_eval₂, RingHom.comp_id]
  congr 1
  funext j
  fin_cases j <;> simp

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main := by
  intro s a Q _ hQ hvalues i
  classical
  let F : (Fin s → ℚ) →ₗ[ℚ] ℝ :=
    ∑ j, (LinearMap.proj j).smulRight (a j)
  have hF (v : Fin s → ℚ) : F v = ∑ j, a j * (v j : ℝ) := by
    simp only [F, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let R : Submodule ℚ ℝ := LinearMap.range (Algebra.linearMap ℚ ℝ)
  have hrows : Submodule.span ℚ (Set.range (evaluationRow Q)) ≤ R.comap F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change F (evaluationRow Q (x, y)) ∈ R
    obtain ⟨r, hr⟩ := hvalues x y
    refine ⟨r, ?_⟩
    change (r : ℝ) = F (evaluationRow Q (x, y))
    rw [hF]
    simpa only [evaluationRow, cast_evaluation] using hr.symm
  rw [span_evaluationRows Q hQ] at hrows
  let e : Fin s → ℚ := Pi.single i 1
  have he : F e ∈ R := hrows (Submodule.mem_top (x := e))
  have hFe : F e = a i := by
    rw [hF]
    simp [e, Pi.single_apply, apply_ite]
  rw [hFe] at he
  obtain ⟨r, hr⟩ := he
  exact ⟨r, hr.symm⟩
