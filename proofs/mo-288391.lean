import OMAStatements.S_mo_288391

open OMA.S_mo_288391

theorem OMA.solution : type_of% @OMA.S_mo_288391.main := by
  intro V x z hV hpos hx hz hspeed hrayx hrayz s n
  let p : ℝ × ℝ := (x s, z s)
  let v := V p
  let a := deriv x s
  let b := deriv z s
  let ax := deriv (deriv x) s
  let az := deriv (deriv z) s
  have hv : v ≠ 0 := (hpos p).ne'
  have hdx : HasDerivAt x a s := (hx.differentiable (by norm_num) s).hasDerivAt
  have hdz : HasDerivAt z b s := (hz.differentiable (by norm_num) s).hasDerivAt
  have hdax : HasDerivAt (deriv x) ax s := (hx.differentiable_deriv_two s).hasDerivAt
  have hdaz : HasDerivAt (deriv z) az s := (hz.differentiable_deriv_two s).hasDerivAt
  have hFx_s : deriv (fun t => Fx x z t n) s = a - n * az :=
    (hdx.sub (hdaz.const_mul n)).deriv
  have hFz_s : deriv (fun t => Fz x z t n) s = b + n * ax :=
    (hdz.add (hdax.const_mul n)).deriv
  have hFx_n (m : ℝ) : HasDerivAt (Fx x z s) (-b) m := by
    change HasDerivAt (fun t => x s - t * b) (-b) m
    simpa only [id_eq, one_mul, zero_sub] using!
      (hasDerivAt_const m (x s)).fun_sub ((hasDerivAt_id m).mul_const b)
  have hFz_n (m : ℝ) : HasDerivAt (Fz x z s) a m := by
    change HasDerivAt (fun t => z s + t * a) a m
    simpa only [id_eq, one_mul, zero_add] using!
      (hasDerivAt_const m (z s)).fun_add ((hasDerivAt_id m).mul_const a)
  -- The derivative of the unit tangent is normal, with signed curvature κ.
  have hunit : a ^ 2 + b ^ 2 = 1 := hspeed s
  have horth : a * ax + b * az = 0 := by
    have heq : (fun t => deriv x t ^ 2 + deriv z t ^ 2) = fun _ => (1 : ℝ) := funext hspeed
    have hder := ((hdax.fun_pow 2).fun_add (hdaz.fun_pow 2)).deriv
    rw [heq, deriv_const] at hder
    norm_num at hder
    nlinarith only [hder]
  let κ := a * az - b * ax
  have hax : ax = -κ * b := by
    dsimp only [κ]
    linear_combination a * horth - ax * hunit
  have haz : az = κ * a := by
    dsimp only [κ]
    linear_combination b * horth - az * hunit
  have hVdiff : DifferentiableAt ℝ V p := hV.differentiable one_ne_zero p
  let W : ℝ × ℝ → ℝ := fun q => (V q)⁻¹
  let L := fderiv ℝ W p
  have hWdiff : DifferentiableAt ℝ W p := hVdiff.inv hv
  have hWray : HasDerivAt (fun t => W (x t, z t)) (L (a, b)) s := by
    have hWf : HasFDerivAt W L (x s, z s) := hWdiff.hasFDerivAt
    exact hWf.comp_hasDerivAt s (hdx.prodMk hdz)
  have hrx : L (a, b) * a + v⁻¹ * ax = L (1, 0) :=
    (hWray.mul hdax).deriv.symm.trans (hrayx s)
  have hrz : L (a, b) * b + v⁻¹ * az = L (0, 1) :=
    (hWray.mul hdaz).deriv.symm.trans (hrayz s)
  -- Projecting the ray equations onto the unit normal cancels the tangential term.
  have hnormal : v⁻¹ * κ = L (-b, a) := by
    have hdecomp : (-b, a) = (-b) • ((1, 0) : ℝ × ℝ) + a • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    dsimp only [κ]
    linear_combination (-b) * hrx + a * hrz
  have hp : p = (Fx x z s 0, Fz x z s 0) := by simp [p, Fx, Fz]
  -- adapted from `partialX_eq_fderiv` in proofs/mo-288487.lean
  have alongNormal (U : ℝ × ℝ → ℝ) (hU : DifferentiableAt ℝ U p) :
      HasDerivAt (fun m => U (Fx x z s m, Fz x z s m)) (fderiv ℝ U p (-b, a)) 0 :=
    hU.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hFx_n 0).prodMk (hFz_n 0)) hp
  let vn := deriv (fun m => V (Fx x z s m, Fz x z s m)) 0
  have hVnormal : HasDerivAt (fun m => V (Fx x z s m, Fz x z s m)) vn 0 :=
    (alongNormal V hVdiff).differentiableAt.hasDerivAt
  have hWnormal : L (-b, a) = -vn / v ^ 2 := by
    have hzero : V (Fx x z s 0, Fz x z s 0) ≠ 0 := by rw [← hp]; exact hv
    calc
      _ = deriv (fun m => W (Fx x z s m, Fz x z s m)) 0 := (alongNormal W hWdiff).deriv.symm
      _ = _ := by
        have hInv := (hVnormal.inv hzero).deriv
        rw [← hp] at hInv
        exact hInv
  have hκ : κ = -(vn / v) := by
    calc
      κ = v * (v⁻¹ * κ) := by rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
      _ = -(vn / v) := by
        rw [hnormal, hWnormal]
        field_simp [hv]
  -- The coordinate derivatives are the scaled tangent and the unit normal.
  have hsx : deriv (fun t => Fx x z t n) s = (1 + n / v * vn) * a := by
    rw [hFx_s, haz, hκ]
    ring
  have hsz : deriv (fun t => Fz x z t n) s = (1 + n / v * vn) * b := by
    rw [hFz_s, hax, hκ]
    ring
  dsimp only
  rw [hsx, hsz, (hFx_n n).deriv, (hFz_n n).deriv]
  refine ⟨?_, by ring, ?_⟩
  · calc
      _ = (1 + n / v * vn) ^ 2 * (a ^ 2 + b ^ 2) := by ring
      _ = _ := by rw [hunit, mul_one]
  · simpa only [neg_sq, add_comm] using hunit
