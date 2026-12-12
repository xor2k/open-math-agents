import OMAStatements.S_mo_333717
import Mathlib.Topology.Algebra.Indicator

theorem OMA.solution : type_of% @OMA.S_mo_333717.main := by
  intro X _ R _ _ _ _ h
  obtain ⟨u, v, hu, _, ⟨x, hx⟩, ⟨y, hy⟩, hd, _⟩ :=
    isClopen_univ.not_isPreconnected_iff.mp h
  let e : C(X, R) :=
    ⟨u.indicator (fun _ => (1 : R)), hu.continuous_indicator continuous_const⟩
  have he (z : X) (hz : z ∈ u) : e z = 1 := Set.indicator_of_mem hz (fun _ => (1 : R))
  have he' (z : X) (hz : z ∉ u) : e z = 0 := Set.indicator_of_notMem hz (fun _ => (1 : R))
  refine ⟨e, ?_, ?_, ?_⟩
  · ext z
    rw [ContinuousMap.mul_apply]
    by_cases hz : z ∈ u
    · rw [he z hz, one_mul]
    · rw [he' z hz, zero_mul]
  · intro k _ hk
    have H := congrArg (fun f : C(X, R) => f x) hk
    simp only [ContinuousMap.pow_apply, he x hx, one_pow, ContinuousMap.zero_apply] at H
    exact one_ne_zero H
  · rintro ⟨r, hr⟩
    have hy' : y ∉ u := fun hmem => Set.disjoint_left.mp hd hmem hy
    exact one_ne_zero (show (1 : R) = 0 from calc
      1 = e x := (he x hx).symm
      _ = e y := by rw [hr]; rfl
      _ = 0 := he' y hy')
