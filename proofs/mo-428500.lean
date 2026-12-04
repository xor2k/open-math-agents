import OMAStatements.S_mo_428500
open OMA.S_mo_428500

lemma mo428500_det_mul_comm {n : ℕ} (a d : Mat n) (z : ℂ) :
    (z • (1 : Mat n) - a * d).det = (z • (1 : Mat n) - d * a).det := by
  have hz : Matrix.scalar (Fin n) z = z • (1 : Mat n) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar, h]
  simpa only [Matrix.eval_charpoly, hz] using
    congrArg (Polynomial.eval z) (Matrix.charpoly_mul_comm a d)

lemma mo428500_a_unit {q : ℂ} {n : ℕ} (hq : ‖q ^ 2‖ < 1) (x : Rep q n) :
    IsUnit x.a := by
  classical
  let p := x.b * x.c
  let f : ℂ → ℂ := fun t => (1 - t • p).det
  have hs (t : ℂ) : f t = f (t * q ^ 2) := by
    have htrans (m : Mat n) :
        (1 - t) • (1 : Mat n) - (-t) • (1 - m) = 1 - t • m := by
      rw [sub_smul, one_smul, neg_smul, smul_sub]
      abel
    have h := mo428500_det_mul_comm ((-t) • x.d) x.a (1 - t)
    rw [smul_mul_assoc, mul_smul_comm, x.da, x.ad, htrans, htrans, smul_smul] at h
    exact h
  have hc : Continuous f := by
    change Continuous fun t : ℂ => (1 - t • p).det
    simp only [Matrix.det_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hp : Filter.Tendsto (fun k : ℕ => (q ^ 2) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hlim : Filter.Tendsto (fun k : ℕ => f ((q ^ 2) ^ k)) Filter.atTop (nhds (f 0)) :=
    hc.continuousAt.tendsto.comp hp
  have hf (k : ℕ) : f ((q ^ 2) ^ k) = f 1 := by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [pow_succ, ← hs, ih]
  have hconst : Filter.Tendsto (fun k : ℕ => f ((q ^ 2) ^ k)) Filter.atTop (nhds (f 1)) := by
    simpa only [hf] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => f 1) Filter.atTop (nhds (f 1)))
  have hdet : (x.d * x.a).det = 1 := by
    rw [x.da]
    have he := tendsto_nhds_unique hconst hlim
    simpa [f, p] using he
  have hd : IsUnit (x.d * x.a).det := hdet ▸ isUnit_one
  have hu : IsUnit (x.d * x.a) :=
    ⟨⟨x.d * x.a, (x.d * x.a)⁻¹, Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd⟩, rfl⟩
  exact isUnit_of_mul_isUnit_right hu

lemma mo428500_rep_ext {q : ℂ} {n : ℕ} (x y : Rep q n)
    (ha : x.a = y.a) (hd : x.d = y.d) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  cases ha
  cases hd
  cases hb
  cases hc
  rfl

lemma mo428500_data_ext {q : ℂ} {n : ℕ} (x y : Data q n)
    (ha : (x.a : Mat n) = (y.a : Mat n)) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  have ha' : x.a = y.a := Units.ext ha
  cases x
  cases y
  cases ha'
  cases hb
  cases hc
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_428500.main := by
  classical
  intro r _ hr n
  let q : ℂ := r
  change ∃ e : Rep q n ≃ Data q n, _
  have hq : ‖q ^ 2‖ < 1 := by
    change ‖(r : ℂ) ^ 2‖ < 1
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_lt_one₀ (abs_nonneg _) hr (by decide)
  have hu (x : Rep q n) : IsUnit x.a := mo428500_a_unit hq x
  let f (x : Rep q n) : Data q n :=
    ⟨(hu x).unit, x.b, x.c, x.bc,
      by simpa only [(hu x).unit_spec] using x.ab,
      by simpa only [(hu x).unit_spec] using x.ac⟩
  have hfa (x : Rep q n) : ((f x).a : Mat n) = x.a := (hu x).unit_spec
  let g (x : Data q n) : Rep q n := by
    let A : Mat n := x.a
    let U : Mat n := ↑(x.a⁻¹)
    have hAU : A * U = 1 := x.a.val_inv
    have hUA : U * A = 1 := x.a.inv_val
    have hU (t : Mat n) (ht : A * t = q • (t * A)) : t * U = q • (U * t) := by
      calc
        t * U = U * (A * t) * U := by rw [← mul_assoc U A t, hUA, one_mul]
        _ = q • (U * t) := by
          simp only [ht, mul_smul_comm, smul_mul_assoc, mul_assoc, hAU, mul_one]
    have hD (t : Mat n) (ht : A * t = q • (t * A))
        (hp : t * (x.b * x.c) = (x.b * x.c) * t) :
        t * ((1 - x.b * x.c) * U) = q • (((1 - x.b * x.c) * U) * t) := by
      have hh : t * (1 - x.b * x.c) = (1 - x.b * x.c) * t := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hp]
      calc
        t * ((1 - x.b * x.c) * U) = (t * (1 - x.b * x.c)) * U := (mul_assoc _ _ _).symm
        _ = ((1 - x.b * x.c) * t) * U := by rw [hh]
        _ = q • (((1 - x.b * x.c) * U) * t) := by
          simp only [mul_assoc, hU t ht, mul_smul_comm]
    have hp : A * (x.b * x.c) = q ^ 2 • ((x.b * x.c) * A) := by
      calc
        A * (x.b * x.c) = (A * x.b) * x.c := (mul_assoc _ _ _).symm
        _ = q • (x.b * (A * x.c)) := by rw [x.ab, smul_mul_assoc, mul_assoc]
        _ = q ^ 2 • ((x.b * x.c) * A) := by rw [x.ac, mul_smul_comm, smul_smul, pow_two, mul_assoc]
    refine ⟨A, (1 - x.b * x.c) * U, x.b, x.c, x.bc, x.ab, x.ac, ?_, ?_, ?_, ?_⟩
    · apply hD x.b x.ab
      rw [mul_assoc, x.bc]
    · apply hD x.c x.ac
      rw [← mul_assoc, ← x.bc, mul_assoc]
    · rw [mul_assoc, hUA, mul_one]
    · calc
        A * ((1 - x.b * x.c) * U) = (A - A * (x.b * x.c)) * U := by
          rw [← mul_assoc, mul_sub, mul_one]
        _ = 1 - q ^ 2 • (x.b * x.c) := by
          rw [hp, sub_mul, smul_mul_assoc, mul_assoc, hAU, mul_one]
  let e : Rep q n ≃ Data q n := {
    toFun := f
    invFun := g
    left_inv := by
      intro x
      refine mo428500_rep_ext (g (f x)) x (hfa x) ?_ rfl rfl
      change (1 - x.b * x.c) * (↑((f x).a⁻¹) : Mat n) = x.d
      have hm : ((f x).a : Mat n) * (↑((f x).a⁻¹) : Mat n) = 1 := (f x).a.val_inv
      rw [← x.da, mul_assoc, ← hfa x, hm, mul_one]
    right_inv := by
      intro x
      exact mo428500_data_ext _ _ (hfa (g x)) rfl rfl
  }
  have hea (x : Rep q n) : ((e x).a : Mat n) = x.a := hfa x
  have heb (x : Rep q n) : (e x).b = x.b := rfl
  have hec (x : Rep q n) : (e x).c = x.c := rfl
  refine ⟨e, fun x => ⟨hea x, heb x, hec x⟩, ?_⟩
  intro x y
  simp only [hea, heb, hec]
  constructor
  · rintro ⟨s, ha, _, hb, hc⟩
    exact ⟨s, ha, hb, hc⟩
  · rintro ⟨s, ha, hb, hc⟩
    refine ⟨s, ha, ?_, hb, hc⟩
    have hp : (s : Mat n) * (x.b * x.c) = (y.b * y.c) * (s : Mat n) := by
      rw [← mul_assoc, hb, mul_assoc, hc, ← mul_assoc]
    have hd : ((s : Mat n) * x.d) * x.a = (y.d * (s : Mat n)) * x.a := by
      calc
        _ = (s : Mat n) * (1 - x.b * x.c) := by rw [mul_assoc, x.da]
        _ = (1 - y.b * y.c) * (s : Mat n) := by rw [mul_sub, sub_mul, mul_one, one_mul, hp]
        _ = _ := by rw [mul_assoc, ha, ← mul_assoc, y.da]
    have hcancel := congrArg (fun m : Mat n => m * (↑((f x).a⁻¹) : Mat n)) hd
    change (((s : Mat n) * x.d) * x.a) * (↑((f x).a⁻¹) : Mat n) =
      ((y.d * (s : Mat n)) * x.a) * (↑((f x).a⁻¹) : Mat n) at hcancel
    rw [← hfa x] at hcancel
    have hm : ((f x).a : Mat n) * (↑((f x).a⁻¹) : Mat n) = 1 := (f x).a.val_inv
    simpa only [mul_assoc, hm, mul_one] using hcancel
