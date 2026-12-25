import OMAStatements.S_mo_452839

/-!
Source: https://mathoverflow.net/questions/452839
Credit: @Kay0k1

Linear-algebraic compatibility lemma for symplectic complex structures on
a tangent space (V, omega): if phi intertwines J0 and J1 and preserves omega,
then phi is an isometry of the induced metrics g_J(u, v) = omega(u, J v), and
J0 preserves omega.
-/

open OMA.S_mo_452839

theorem OMA.solution : type_of% @OMA.S_mo_452839.main := by
  intro V _ _ ω hskew J₀ J₁ φ hJ₀ hsym₀ hφJ hφω
  constructor
  · intro u v
    unfold inducedMetric
    rw [← hφJ v, hφω u (J₀ v)]
  · intro u v
    have h1 : inducedMetric ω J₀ (J₀ u) v = inducedMetric ω J₀ v (J₀ u) := hsym₀ (J₀ u) v
    unfold inducedMetric at h1
    rw [hJ₀ u, map_neg] at h1
    exact h1.trans (hskew u v).symm
