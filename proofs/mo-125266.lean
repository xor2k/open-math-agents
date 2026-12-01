import OMAStatements.S_mo_125266

open OMA.S_mo_125266

private lemma dotProduct_e (x : V) (i : Fin 2) : dotProduct x (e i) = x i := by
  have he : e i = Pi.single i (1 : ℝ) := by
    funext j
    simp [e, Pi.single_apply]
  rw [he, dotProduct_single_one]

private lemma basis_expansion (x : V) : x = x 0 • e 0 + x 1 • e 1 := by
  funext i
  fin_cases i <;> simp [e]

private lemma curvature_area (C : Curvature) (u v w : V) (i : Fin 2) :
    C.R u v w i = area u v * C.R (e 0) (e 1) w i := by
  have h := C.alternate ((1 : ℝ) • e 0 + (1 : ℝ) • e 1) w
  rw [C.linear₁, C.linear₂, C.linear₂, C.alternate, C.alternate] at h
  have hi := congrFun h i
  simp only [one_smul, zero_add, add_zero, Pi.add_apply, Pi.zero_apply] at hi
  have hswap : C.R (e 1) (e 0) w i = -C.R (e 0) (e 1) w i := by
    linarith only [hi]
  calc
    C.R u v w i = C.R (u 0 • e 0 + u 1 • e 1) (v 0 • e 0 + v 1 • e 1) w i :=
      congrArg₂ (fun x y => C.R x y w i) (basis_expansion u) (basis_expansion v)
    _ = _ := by
      rw [C.linear₁, C.linear₂, C.linear₂, C.alternate, C.alternate]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hswap, area]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_125266.main := by
  intro C u v
  have htranspose : pairingMatrix C u v = (outputMatrix C u v).transpose := by
    apply Matrix.ext
    intro i j
    exact dotProduct_e (C.R u v (e i)) j
  have hskew (i j : Fin 2) : outputMatrix C u v j i = -outputMatrix C u v i j := by
    simpa only [outputMatrix, dotProduct_e] using C.skew u v (e i) (e j)
  have hneg : pairingMatrix C u v = -outputMatrix C u v := by
    rw [htranspose]
    exact Matrix.ext hskew
  have h01 : outputMatrix C u v 0 1 = area u v * gaussian C :=
    curvature_area C u v (e 1) 0
  refine ⟨htranspose, hneg, ?_⟩
  rw [hneg]
  constructor <;>
    simp only [pf, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, hskew 0 1, h01,
      div_eq_mul_inv] <;>
    ring
