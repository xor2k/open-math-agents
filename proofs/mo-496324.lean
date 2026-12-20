import OMAStatements.S_mo_496324

theorem OMA.solution : type_of% @OMA.S_mo_496324.main := by
  intro T A B U V Y X p q hq hz hadd hsub hL hD hbr hpar hsm
  have hH : ∀ x, X.H (q x) = q (Y.H x) := by
    intro x
    apply X.project
    · rw [← hL, Y.harm, hz]
    · exact ⟨q (Y.G x), by rw [← hL, Y.split, hsub]⟩
  have hG : ∀ x, q (Y.G x) = X.G (q x) := by
    intro x
    apply X.uniqueG
    · rw [← hL, Y.split, hsub, X.split, hH]
    · rw [hH, Y.normG, hz]
    · exact X.normG _
  have hsol : ∀ t, X.sol t = p (Y.sol t) := by
    intro t
    apply X.unique t _ (hsm _ (Y.inBall t))
    have e := congrArg p (Y.fix t)
    rw [hadd, hD, hG, hbr, hpar] at e
    exact e
  have h1 : ∀ s t, OMA.S_mo_496324.quad X s t = q (OMA.S_mo_496324.quad Y s t) := by
    intro s t
    unfold OMA.S_mo_496324.quad
    rw [← hpar, ← hpar, ← hbr, hH]
  have h2 : ∀ t, OMA.S_mo_496324.kur X t = q (OMA.S_mo_496324.kur Y t) := by
    intro t
    unfold OMA.S_mo_496324.kur
    rw [hsol, ← hbr, hH]
  refine ⟨h1, h2, ?_, ?_⟩
  · intro t
    rw [h2, ← hz]
    exact ⟨hq _ _, fun h => by rw [h]⟩
  · intro t
    rw [h1, ← hz]
    exact ⟨hq _ _, fun h => by rw [h]⟩
