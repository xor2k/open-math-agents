import OMAStatements.S_mo_244205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244205.main := by
  intro K V ι _ _ _ Δ ev
  dsimp only
  have hstab : ∀ T : V →ₗ[K] V, (∀ i : ι, T.comp (Δ i) = (Δ i).comp T) →
      ∀ v : V, v ∈ (⨅ i : ι, LinearMap.ker (Δ i - ev i • LinearMap.id)) →
      T v ∈ (⨅ i : ι, LinearMap.ker (Δ i - ev i • LinearMap.id)) := by
    intro T hcomm v hv
    rw [Submodule.mem_iInf] at hv ⊢
    intro i
    have hvi : Δ i v = ev i • v := by
      have := hv i
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] at this
      exact this
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    have hc := congrArg (fun f : V →ₗ[K] V ↦ f v) (hcomm i)
    change T (Δ i v) = Δ i (T v) at hc
    rw [← hc, hvi, map_smul]
  refine ⟨hstab, fun hcomm j v hv ↦ hstab (Δ j) (fun i ↦ hcomm j i) v hv, ?_⟩
  intro B ev' hsym hne u v hu hv
  rw [Submodule.mem_iInf] at hu hv
  have hex : ∃ i : ι, ev i ≠ ev' i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hui : Δ i u = ev i • u := by
    have := hu i
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at this
    exact this
  have hvi : Δ i v = ev' i • v := by
    have := hv i
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at this
    exact this
  have h1 : B (Δ i u) v = ev i * B u v := by rw [hui, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 : B u (Δ i v) = ev' i * B u v := by rw [hvi, map_smul, smul_eq_mul]
  have heq : (ev i - ev' i) * B u v = 0 := by linear_combination h1.symm.trans ((hsym i u v).trans h2)
  exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hi)
