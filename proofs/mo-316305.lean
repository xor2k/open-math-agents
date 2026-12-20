import OMAStatements.S_mo_316305

theorem OMA.solution : type_of% @OMA.S_mo_316305.main := by
  intro X Y V W T U _ _ _ _ _ _ g regular closed curve pull complement P Q deg H
    hfinite hclosed hcurve hsep hpair hzero hpos hdim
  have hinj : Function.Injective pull := by
    intro a b hab
    apply hsep
    intro t
    rw [← hpair a t, ← hpair b t, hab]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨a, ha⟩ := hsurj H
  apply hfinite
  intro y
  by_contra hinf
  obtain ⟨D, hD, hsub⟩ := hcurve _ (hclosed y) hinf
  have hz := hzero a D hD y (fun x hx => hsub hx)
  rw [ha] at hz
  exact (ne_of_gt (hpos D hD)) hz
