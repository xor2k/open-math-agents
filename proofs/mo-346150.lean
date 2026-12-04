import OMAStatements.S_mo_346150
open OMA.S_mo_346150

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346150.main) := by
  intro h
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  obtain ⟨u, hu⟩ := h Set.univ isOpen_univ isConnected_univ f
  let g : ℝ → ℝ := deriv u
  have hd (x : ℝ) : HasDerivAt g (f x) x :=
    (hu x (Set.mem_univ x)).2
  have hc : Continuous g :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have heq (a b : ℝ) (hab : a < b) (hzero : (0 : ℝ) ∉ Set.Ioo a b) :
      g b = g a := by
    obtain ⟨c, hmem, hs⟩ := exists_hasDerivAt_eq_slope g f hab hc.continuousOn
      (fun x _ => hd x)
    have hne : c ≠ 0 := by
      intro he
      subst c
      exact hzero hmem
    have hs' : (g b - g a) / (b - a) = 0 := by
      simpa [f, hne] using hs.symm
    have hsub := (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hs'
    exact sub_eq_zero.mp (by simpa using hsub)
  have hg (x : ℝ) : g x = g 0 := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact (heq x 0 hx (fun hz => (lt_irrefl 0) hz.2)).symm
    · rw [hx]
    · exact heq 0 x hx (fun hz => (lt_irrefl 0) hz.1)
  have hfun : g = fun _ => g 0 := funext hg
  have h1 : HasDerivAt g 1 0 := by
    simpa [f] using hd 0
  have h0 : HasDerivAt g 0 0 := by
    rw [hfun]
    exact hasDerivAt_const _ _
  exact one_ne_zero (h1.unique h0)
