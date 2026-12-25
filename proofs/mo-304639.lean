import OMAStatements.S_mo_304639

open OMA.S_mo_304639

private theorem twist_formula (v x : ℤ × ℤ) :
    act2 (dehn v) x = (x.1 + symp v x * v.1, x.2 + symp v x * v.2) := by
  apply Prod.ext <;> simp [act2, dehn, symp] <;> ring

private theorem twist_det (v : ℤ × ℤ) : (dehn v).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [dehn]
  ring

private theorem twist_equiv (g : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ)
    (h : g.det = 1) : dehn (act2 g v) * g = g * dehn v := by
  simp only [Matrix.det_fin_two] at h
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [dehn, act2]
  · linear_combination -(g 0 0 * v.1 + g 0 1 * v.2) * v.2 * h
  · linear_combination (g 0 0 * v.1 + g 0 1 * v.2) * v.1 * h
  · linear_combination -(g 1 0 * v.1 + g 1 1 * v.2) * v.2 * h
  · linear_combination (g 1 0 * v.1 + g 1 1 * v.2) * v.1 * h

private theorem twist_prim (u v : ℤ × ℤ) (h : isPrim v) :
    isPrim (act2 (dehn u) v) := by
  let w := act2 (dehn u) v
  change Int.gcd w.1 w.2 = 1
  have hs : symp u w = symp u v := by
    dsimp [w]
    rw [twist_formula]
    simp [symp]
    ring
  have h₁ : v.1 = w.1 - symp u w * u.1 := by
    rw [hs]
    dsimp [w]
    rw [twist_formula]
    simp
  have h₂ : v.2 = w.2 - symp u w * u.2 := by
    rw [hs]
    dsimp [w]
    rw [twist_formula]
    simp
  have d₁ := Int.gcd_dvd_left w.1 w.2
  have d₂ := Int.gcd_dvd_right w.1 w.2
  have ds : (Int.gcd w.1 w.2 : ℤ) ∣ symp u w :=
    dvd_sub (dvd_mul_of_dvd_right d₂ _) (dvd_mul_of_dvd_right d₁ _)
  have hd := Int.dvd_gcd (h₁ ▸ dvd_sub d₁ (dvd_mul_of_dvd_left ds u.1))
    (h₂ ▸ dvd_sub d₂ (dvd_mul_of_dvd_left ds u.2))
  unfold isPrim at h
  rw [h] at hd
  exact Nat.dvd_one.mp (by exact_mod_cast hd)

private theorem twist_braid (u v w : ℤ × ℤ) :
    sigma1 (sigma2 (sigma1 (u, v, w))) = sigma2 (sigma1 (sigma2 (u, v, w))) := by
  simp only [sigma1, sigma2, hurwitz, twist_formula, symp]
  congr 2 <;> ring

private theorem twists_cube :
    (dehn e1 * dehn e2) ^ 3 = -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply];
     norm_num [dehn, e1, e2, Matrix.one_apply])

private theorem twists_six : (dehn e1 * dehn e2) ^ 6 = 1 := by
  change (dehn e1 * dehn e2) ^ (3 * 2) = 1
  rw [pow_mul, twists_cube]
  simp

private theorem twists_twelve : (dehn e1 * dehn e2) ^ 12 = 1 := by
  change (dehn e1 * dehn e2) ^ (6 * 2) = 1
  rw [pow_mul, twists_six]
  simp

private theorem cycles_prod (n : ℕ) :
    monoProd (List.replicate n [e1, e2]).flatten = (dehn e1 * dehn e2) ^ n := by
  induction n with
  | zero => simp [monoProd]
  | succ n ih =>
    simpa [List.replicate_succ, monoProd, pow_succ', mul_assoc] using
      congrArg (fun M => dehn e1 * (dehn e2 * M)) ih

theorem OMA.solution : type_of% @OMA.S_mo_304639.main := by
  refine ⟨?_, ?_, twist_equiv, ?_, twist_prim, ?_,
    ⟨twists_cube, twists_six, twists_twelve⟩, ?_, ?_⟩
  · intro v
    refine ⟨twist_det v, ?_, ?_, ?_⟩
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, dehn] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.zero_apply];
         simp [Matrix.one_apply, dehn] <;> ring)
    · rw [twist_formula]
      simp [symp, mul_comm v.1 v.2]
  · intro v x y
    refine ⟨twist_formula v x, ?_⟩
    simp only [twist_formula, symp]
    ring
  · intro u v
    exact twist_equiv (dehn u) v (twist_det u)
  · rintro ⟨u, v, w⟩
    exact twist_braid u v w
  · refine ⟨by rfl, ?_, (cycles_prod 12).trans twists_twelve⟩
    intro v hv
    have hm : v = e1 ∨ v = e2 := by
      simpa [k3Cycles, or_assoc, or_left_comm, or_comm] using hv
    rcases hm with rfl | rfl <;> rfl
  · intro u v x
    simp only [hurwitz, twist_formula]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨b, a - b * symp u v, by apply Prod.ext <;> dsimp <;> ring⟩
    · rintro ⟨c, d, rfl⟩
      exact ⟨c * symp u v + d, c, by apply Prod.ext <;> dsimp <;> ring⟩
