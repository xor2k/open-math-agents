import OMAStatements.S_mo_158533

theorem OMA.solution : type_of% @OMA.S_mo_158533.main := by
  intro E _ _ _ _ P Q hPQ hQP hfix hrange hopen d
  have hQQ (x : E) : Q (Q x) = Q x := hfix _ (hPQ x)
  let A : E →L[ℝ] E := P + Q
  have hA (x : E) : A x = P x + Q x := rfl
  have hker (x : E) (hx : A x = 0) : x = 0 := by
    have hq := congrArg Q hx
    rw [hA, map_add, hQP, zero_add, hQQ, map_zero] at hq
    have hp := hx
    rw [hA, hq, add_zero] at hp
    exact (hfix x hp).symm.trans hq
  have hinj : Function.Injective A := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hxy, sub_self]
  have hsurj : Function.Surjective A := by
    intro y
    have hy : Q (y - Q y) = 0 := by rw [map_sub, hQQ, sub_self]
    obtain ⟨x, hx⟩ := hrange _ hy
    refine ⟨x - Q x + Q y, ?_⟩
    rw [hA, map_add, map_sub, hPQ, sub_zero, hPQ, add_zero,
      map_add, map_sub, hQQ, sub_self, zero_add, hQQ, hx, sub_add_cancel]
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩
  have he (x : E) : e x = A x := rfl
  have hcont : Continuous e.symm := by
    apply continuous_def.2
    intro s hs
    have hsets : e.symm ⁻¹' s = A '' s := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy, (he _).symm.trans (e.apply_symm_apply y)⟩
      · rintro ⟨x, hx, rfl⟩
        change e.symm (A x) ∈ s
        rwa [← he, e.symm_apply_apply]
    rw [hsets]
    exact hopen s hs
  let B : E →L[ℝ] E := ⟨e.symm.toLinearMap, hcont⟩
  have hB (y : E) : B y = e.symm y := rfl
  have hBA (x : E) : B (A x) = x := by rw [hB, ← he, e.symm_apply_apply]
  have hBP (x : E) : B (P x) = x - Q x := by
    have h : A (x - Q x) = P x := by
      rw [hA, map_sub, hPQ, sub_zero, map_sub, hQQ, sub_self, add_zero]
    rw [← h, hBA]
  let G : E →L[ℝ] ℝ := (d - d.comp Q).comp B
  have hG (x : E) : G (P x) = d x - d (Q x) := by
    change d (B (P x)) - d (Q (B (P x))) = _
    rw [hBP, map_sub Q, hQQ, sub_self, map_zero, sub_zero, map_sub]
  have hnorm (x : E) (hx : P x = 0) : G x = 0 := by
    have h : A x = x := by rw [hA, hx, zero_add, hfix x hx]
    have hBx := hBA x
    rw [h] at hBx
    change d (B x) - d (Q (B x)) = 0
    rw [hBx, hfix x hx, sub_self]
  constructor
  · refine ⟨G, ⟨hG, hnorm⟩, ?_⟩
    intro F hF
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hA, map_add, map_add, hF.1, hG, hF.2 _ (hPQ x), hnorm _ (hPQ x)]
  · intro c
    constructor
    · rintro ⟨F, hF⟩ x hx
      have h := hF x
      rw [hx, map_zero] at h
      exact sub_eq_zero.mp h.symm
    · intro hc
      refine ⟨(d - c).comp B, ?_⟩
      intro x
      change d (B (P x)) - c (B (P x)) = _
      rw [hBP, map_sub, map_sub, hc _ (hPQ x)]
      ring
