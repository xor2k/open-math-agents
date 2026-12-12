import OMAStatements.S_mo_280136

theorem OMA.solution : type_of% @OMA.S_mo_280136.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k M Y _ _ _ _ _ dM dY hdM hdY
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro σ f m
      simp [map_sub, map_zsmul, hdY, hdM]
    · intro f
      simp [sub_eq_zero]
    · intro f g h
      simp [sub_neg_eq_add]
  · intro X A M T _ _ _ _ dX εX dA εA dM actR actL ten hεX hdX hdεX hdM hdactR hεactR hdactL
    dsimp only
    refine ⟨?_, ?_⟩
    · intro x m
      simp [hdX, hdεX, hdM, hεX]
    · intro x a m
      simp only [hdactR, hεactR, hdactL, map_add, AddMonoidHom.add_apply,
        sub_eq_add_neg, neg_add, add_assoc]
      ac_rfl
  · intro I J A _ B _ X _ M _ Y _ dX εX dM dY actX actML actMR actY
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Φ hΦ
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b x α m; exact hΦ.1 a a' b x α m
      · intro a b b' x m β; exact hΦ.2.1 a b b' x m β
      · intro a b x m
        exact eq_sub_iff_add_eq.mpr (hΦ.2.2 a b x m).symm
    · intro Ψ hΨ
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b x α m; exact hΨ.1 a a' b x α m
      · intro a b b' x m β; exact hΨ.2.1 a b b' x m β
      · intro a b x m
        exact (eq_sub_iff_add_eq.mp (hΨ.2.2 a b x m)).symm
    · intro Φ; rfl
    · intro Ψ; rfl
  · intro I J a₀ A _ B _ M _ Y _ idA compA dA εA dM dY actML actMR actY
      hcomp hid hact hcomm hdA hεA hdM
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Φ hΦ
      refine ⟨?_, ?_⟩
      · intro b b' m β; exact hΦ.2.1 a₀ b b' (idA a₀) m β
      · intro b m
        have h := hΦ.2.2 a₀ b (idA a₀) m
        simpa [hdA, hεA] using h
    · intro g hg
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b α γ m; simp [hact]
      · intro a b b' α m β; simp [hcomm, hg.1]
      · intro a b α m; simp [hg.2, hdM]
    · intro Φ hΦ
      funext a b
      ext α m
      have h := hΦ.1 a a₀ b (idA a₀) α m
      rw [hcomp] at h
      exact h.symm
    · intro g
      funext b
      ext m
      simp [hid]
  · intro k M Y Z _ _ _ _ _ _ _ dM dY dZ p hp
    dsimp only
    intro σ f m
    simp [hp, map_sub, map_zsmul]
  · intro E F _ _ dE dF P hdE hdF hP hsurj hker
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨e₀, he₀⟩ := hsurj z
      have hde : dE (dE e₀) = 0 := hdE e₀
      have hPe : P (dE e₀) = 0 := by rw [← hP, he₀, hz]
      obtain ⟨e', hPe', hde'⟩ := hker (dE e₀) hde hPe
      refine ⟨e₀ - e', ?_, ?_⟩
      · simp [hde']
      · simp [he₀, hPe']
    · intro e he ⟨w, hw⟩
      obtain ⟨w', hw'⟩ := hsurj w
      have hPe : P (e - dE w') = 0 := by
        simp [← hP, hw', hw]
      have hde : dE (e - dE w') = 0 := by
        simp [he, hdE]
      obtain ⟨e', _, hde'⟩ := hker (e - dE w') hde hPe
      refine ⟨e' + w', ?_⟩
      have hsub : e - dE w' = dE e' := hde'.symm
      rw [map_add, ← hsub, sub_add_cancel]
