import OMAStatements.S_arxiv_2212_08797

open OMA.S_arxiv_2212_08797
open scoped InnerProductSpace

lemma pseudoinverse_apply_map_orthogonal {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (z : A.kerᗮ) :
    pseudoinverse A (A z) = (z : E) := by
  classical
  have hp : A.range.starProjection (A z) = A z := by
    have hm : A z ∈ A.range := ⟨z, rfl⟩
    rwa [Submodule.starProjection_eq_self_iff]
  have hi : Function.Injective (fun w : A.kerᗮ => A w) := by
    intro u v huv
    have hk : (u : E) - (v : E) ∈ A.ker := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact huv
    have ho : (u : E) - (v : E) ∈ A.kerᗮ :=
      Submodule.sub_mem _ u.property v.property
    have hz : (u : E) - (v : E) = 0 := by
      have hh : ⟪(u : E) - (v : E), (u : E) - (v : E)⟫_ℝ = 0 := by
        exact ho _ hk
      simpa using hh
    exact Subtype.ext (sub_eq_zero.mp hz)
  unfold pseudoinverse
  rw [hp, Function.leftInverse_invFun hi z]

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_08797.main := by
  classical
  intro E F _ _ _ _ _ _ A b x solution hb
  let e := x - solution
  let p := A.ker.starProjection e
  have hp : p ∈ A.ker := by
    exact Submodule.starProjection_apply_mem A.ker e
  have hz : e - p ∈ A.kerᗮ := by
    exact Submodule.sub_starProjection_mem_orthogonal e
  let z : A.kerᗮ := ⟨e - p, hz⟩
  have hAp : A p = 0 := LinearMap.mem_ker.mp hp
  have hAz : A (z : E) = A e := by
    change A (e - p) = A e
    rw [map_sub, hAp, sub_zero]
  have hneg : b - A x = A (↑(-z) : E) := by
    rw [Submodule.coe_neg, map_neg, hAz]
    simp [e, hb]
  rw [hneg, pseudoinverse_apply_map_orthogonal, Submodule.coe_neg]
  change ‖x + -(z : E) - solution‖ ^ 2 =
    ‖e‖ ^ 2 - ‖pseudoinverse A (A e)‖ ^ 2
  rw [← hAz, pseudoinverse_apply_map_orthogonal]
  have hupdate : x + -(z : E) - solution = p := by
    change x + -(x - solution - p) - solution = p
    abel
  have he : e = p + (z : E) := by
    change e = p + (e - p)
    abel
  have horth : ⟪p, (z : E)⟫_ℝ = 0 := hz p hp
  have hnorm : ‖p + (z : E)‖ ^ 2 = ‖p‖ ^ 2 + ‖(z : E)‖ ^ 2 := by
    rw [norm_add_sq_real, horth]
    ring
  rw [hupdate, he, hnorm]
  ring
