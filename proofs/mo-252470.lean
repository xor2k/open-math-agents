import OMAStatements.S_mo_252470

theorem OMA.solution : type_of% @OMA.S_mo_252470.main := by
  intro X T _ _ J g F hJ hg hiso hpos halt htype a
  constructor
  · intro h x u hu
    rw [h x u (J x u), hiso x u u]
    exact (mul_div_cancel_right₀ a (hpos x u hu).ne')
  · intro h x u v
    have hdiag (w : T x) : F x w (J x w) = a * g x w w := by
      by_cases hw : w = 0
      · subst w
        simp
      · exact (div_eq_iff (hpos x w hw).ne').mp (h x w hw)
    have hsymm (s t : T x) : F x s (J x t) = F x t (J x s) := by
      calc
        F x s (J x t) = F x (J x s) (J x (J x t)) := (htype x s (J x t)).symm
        _ = F x t (J x s) := by rw [hJ, map_neg, halt x (J x s) t, neg_neg]
    have hmetric : LinearMap.BilinForm.IsSymm (g x) := ⟨hg x⟩
    have hforms : (F x).compl₂ (J x) = a • g x :=
      LinearMap.BilinForm.ext_of_isSymm ⟨hsymm⟩ (hmetric.smul a) hdiag
    have hJinv : J x (-(J x v)) = v := by rw [map_neg, hJ, neg_neg]
    calc
      F x u v = F x u (J x (-(J x v))) := by rw [hJinv]
      _ = a * g x u (-(J x v)) :=
        congrArg (fun B : LinearMap.BilinForm ℝ (T x) => B u (-(J x v))) hforms
      _ = a * g x (J x u) v := by
        simpa only [hJinv] using congrArg (a * ·) (hiso x u (-(J x v))).symm
