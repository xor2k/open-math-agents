import OMAStatements.S_mo_247632

/-!
Source: https://mathoverflow.net/questions/247632
Credit: @Kay0k1

Spectral cancellation for the two by two product Dirac blocks with base mode a and vertical mode b. A quarter turn pairs opposite eigenvectors. Under a paired indexing the signed eta sum vanishes. No spectral decomposition, continuation or claim for twisted sphere bundles.
-/

open OMA.S_mo_247632

theorem OMA.solution : type_of% @OMA.S_mo_247632.main := by
  constructor
  · intro a b x y t h k nz
    refine ⟨by linarith, by linarith, ?_⟩
    simpa [or_comm] using nz
  · intro I e vals pair s
    let w := fun i => vals i / |vals i| ^ (s+1)
    have neg (i : I) : w (e i) = -w i := by
      simp [w, pair, neg_div]
    have h := e.tsum_eq w
    simp_rw [neg] at h
    rw [tsum_neg] at h
    change (∑' i, w i) = 0
    linarith
