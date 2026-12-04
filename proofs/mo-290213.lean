import OMAStatements.S_mo_290213

open OMA.S_mo_290213

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290213.main) := by
  intro h
  let F : ℝ → ℝ → P := fun _ _ => 0
  let X : P → P := fun p => (p.1 ^ 2, 0)
  have hF : ContDiff ℝ ⊤ (Function.uncurry F) := by
    exact contDiff_const
  have hX : ContDiff ℝ ⊤ X := by
    dsimp [X]
    fun_prop
  have hg : ∀ s t, deriv (deriv (F s)) t = 0 := by
    intro s t
    simp [F, deriv_const]
  have hv : ∀ t, deriv (fun s => F s t) 0 = X (F 0 t) := by
    intro t
    simp [F, X, deriv_const] <;> rfl
  let e : P := (1, 0)
  have he (a b : ℝ) : X (0 + a • e + b • e) = ((a + b) ^ 2, 0) := by
    simp [X, e, smul_eq_mul]
  have hi (a : ℝ) :
      deriv (fun b : ℝ => X (0 + a • e + b • e)) 0 = (2 * a, 0) := by
    simp only [he]
    have hd : HasDerivAt (fun b : ℝ => (a + b) ^ 2) (2 * a) 0 := by
      change HasDerivAt (((fun _ : ℝ => a) + id) ^ 2) (2 * a) 0
      simpa using (((hasDerivAt_const (0 : ℝ) a).add (hasDerivAt_id (0 : ℝ))).pow 2)
    exact (hd.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).deriv
  have ho : deriv (fun a : ℝ => ((2 * a, 0) : P)) 0 = (2, 0) := by
    have hd : HasDerivAt (fun a : ℝ => 2 * a) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    exact (hd.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).deriv
  have hh := h F X hF hX hg hv 0 e e
  rw [show (fun a : ℝ => deriv (fun b : ℝ => X (0 + a • e + b • e)) 0) =
    (fun a : ℝ => ((2 * a, 0) : P)) from funext hi, ho] at hh
  have hc := congrArg Prod.fst hh
  norm_num at hc
