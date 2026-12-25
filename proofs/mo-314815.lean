import OMAStatements.S_mo_314815

open OMA.S_mo_314815

theorem OMA.solution : type_of% @OMA.S_mo_314815.main := by
  intro R _ V _ _ e f h hhe hhf hef C2
  have hfe : f * e = e * f - h := by
    have := eq_add_of_sub_eq hef; rw [add_comm] at this
    exact (eq_sub_of_add_eq this.symm)
  have heh : e * h = h * e - (2 : R) • e := by
    have := eq_add_of_sub_eq hhe; rw [add_comm] at this
    exact eq_sub_of_add_eq this.symm
  have hfh : f * h = h * f + (2 : R) • f := by
    have := eq_add_of_sub_eq hhf
    have h2 : f * h = h * f - (-(2 : R) • f) := by
      rw [this]; abel
    simpa [sub_neg_eq_add] using h2
  have hC2_alt : C2 = (4 : R) • (f * e) + h * h + (2 : R) • h := by
    have hef_eq : e * f = f * e + h := by rw [add_comm]; exact eq_add_of_sub_eq hef
    change (2 : R) • (e * f + f * e) + h * h = _
    rw [hef_eq]
    have h1 : (2 : R) • (f * e + h + f * e) = (4 : R) • (f * e) + (2 : R) • h := by
      have : f * e + h + f * e = (2 : R) • (f * e) + h := by
        rw [two_smul]; abel
      rw [this, smul_add, smul_smul]
      norm_num
    rw [h1]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: C2 commutes with e
    have hC2_e : C2 * e - e * C2 = 0 := by
      rw [hC2_alt]
      have h1 : h * h * e - e * (h * h) = (2 : R) • (h * e + e * h) := by
        calc
          h * h * e - e * (h * h) = h * (h * e - e * h) + (h * e - e * h) * h := by noncomm_ring
          _ = h * ((2 : R) • e) + ((2 : R) • e) * h := by rw [hhe]
          _ = (2 : R) • (h * e + e * h) := by simp [smul_add]
      have h2 : (4 : R) • (f * e) * e - e * ((4 : R) • (f * e)) = -(4 : R) • (h * e) := by
        calc
          (4 : R) • (f * e) * e - e * ((4 : R) • (f * e))
              = (4 : R) • ((f * e - e * f) * e) := by
                  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
                  rw [← smul_sub]; congr 1
          _ = (4 : R) • ((-h) * e) := by
                  congr 1; rw [show f * e - e * f = -(e * f - f * e) by abel, hef]
          _ = -(4 : R) • (h * e) := by simp [neg_smul]
      have h3 : (2 : R) • h * e - e * ((2 : R) • h) = (4 : R) • e := by
        calc
          (2 : R) • h * e - e * ((2 : R) • h)
              = (2 : R) • (h * e - e * h) := by
                  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
          _ = (2 : R) • ((2 : R) • e) := by rw [hhe]
          _ = (4 : R) • e := by rw [smul_smul]; norm_num
      calc
        ((4 : R) • (f * e) + h * h + (2 : R) • h) * e - e * ((4 : R) • (f * e) + h * h + (2 : R) • h)
            = ((4 : R) • (f * e) * e - e * ((4 : R) • (f * e)))
              + (h * h * e - e * (h * h))
              + ((2 : R) • h * e - e * ((2 : R) • h)) := by noncomm_ring
        _ = -(4 : R) • (h * e) + (2 : R) • (h * e + e * h) + (4 : R) • e := by rw [h1, h2, h3]
        _ = -(4 : R) • (h * e) + (2 : R) • (h * e + (h * e - (2 : R) • e)) + (4 : R) • e := by rw [heh]
        _ = 0 := by
              rw [show h * e + (h * e - (2 : R) • e) = (2 : R) • (h * e) - (2 : R) • e by
                rw [two_smul (R := R) (h * e)]; abel]
              rw [smul_sub, smul_smul, smul_smul]
              norm_num
              abel
    exact sub_eq_zero.mp hC2_e
  · -- Part 2: C2 commutes with f
    have hC2_f : C2 * f - f * C2 = 0 := by
      rw [hC2_alt]
      have h1 : h * h * f - f * (h * h) = -(2 : R) • (h * f + f * h) := by
        calc
          h * h * f - f * (h * h) = h * (h * f - f * h) + (h * f - f * h) * h := by noncomm_ring
          _ = h * (-(2 : R) • f) + (-(2 : R) • f) * h := by rw [hhf]
          _ = -(2 : R) • (h * f + f * h) := by simp [smul_add, neg_smul]
      have h2 : (4 : R) • (f * e) * f - f * ((4 : R) • (f * e)) = (4 : R) • (f * h) := by
        calc
          (4 : R) • (f * e) * f - f * ((4 : R) • (f * e))
              = (4 : R) • (f * (e * f - f * e)) := by
                  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
                  rw [← smul_sub]; congr 1; noncomm_ring
          _ = (4 : R) • (f * h) := by rw [hef]
      have h3 : (2 : R) • h * f - f * ((2 : R) • h) = -(4 : R) • f := by
        calc
          (2 : R) • h * f - f * ((2 : R) • h)
              = (2 : R) • (h * f - f * h) := by
                  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
          _ = (2 : R) • (-(2 : R) • f) := by rw [hhf]
          _ = -(4 : R) • f := by rw [smul_smul]; norm_num
      have hhf_eq : h * f = f * h - (2 : R) • f := eq_sub_of_add_eq hfh.symm
      calc
        ((4 : R) • (f * e) + h * h + (2 : R) • h) * f - f * ((4 : R) • (f * e) + h * h + (2 : R) • h)
            = ((4 : R) • (f * e) * f - f * ((4 : R) • (f * e)))
              + (h * h * f - f * (h * h))
              + ((2 : R) • h * f - f * ((2 : R) • h)) := by noncomm_ring
        _ = (4 : R) • (f * h) + -(2 : R) • (h * f + f * h) + -(4 : R) • f := by rw [h1, h2, h3]
        _ = (4 : R) • (f * h) + -(2 : R) • (f * h - (2 : R) • f + f * h) + -(4 : R) • f := by rw [hhf_eq]
        _ = 0 := by
              rw [show f * h - (2 : R) • f + f * h = (2 : R) • (f * h) - (2 : R) • f by
                rw [two_smul (R := R) (f * h)]; abel]
              rw [neg_smul, smul_sub, smul_smul, smul_smul]
              norm_num
    exact sub_eq_zero.mp hC2_f
  · -- Part 3: C2 commutes with h
    have hC2_h : C2 * h - h * C2 = 0 := by
      rw [hC2_alt]
      have hfe_h : f * e * h = h * (f * e) := by
        have : (f * e) * h - h * (f * e) = f * (e * h - h * e) + (f * h - h * f) * e := by noncomm_ring
        have h1 : e * h - h * e = -(2 : R) • e := by
          rw [show e * h - h * e = -(h * e - e * h) by abel, hhe, neg_smul]
        have h2 : f * h - h * f = (2 : R) • f := by
          rw [show f * h - h * f = -(h * f - f * h) by abel, hhf]; simp
        rw [h1, h2] at this
        simp at this
        exact sub_eq_zero.mp this
      have : ((4 : R) • (f * e) + h * h + (2 : R) • h) * h - h * ((4 : R) • (f * e) + h * h + (2 : R) • h)
          = (4 : R) • (f * e * h - h * (f * e)) := by
            simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
            rw [mul_assoc h h h]
            abel
      rw [this, hfe_h, sub_self, smul_zero]
    exact sub_eq_zero.mp hC2_h
  · -- Part 4: highest-weight eigenvalue
    intro v lam hev hhv
    rw [hC2_alt]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hev, map_zero,
      smul_zero, zero_add, hhv, map_smul, smul_smul]
    rw [← add_smul]
    congr 1
    ring
  · -- Part 5: raising and lowering weight shifts
    intro v lam hhv
    constructor
    · have := LinearMap.ext_iff.mp hhe v
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hhv, map_smul] at this
      have := eq_add_of_sub_eq this
      rw [this, ← add_smul, add_comm]
    · have := LinearMap.ext_iff.mp hhf v
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hhv, map_smul] at this
      have := eq_add_of_sub_eq this
      rw [this, sub_eq_add_neg, add_smul, add_comm, neg_smul]
  · -- Part 6: Weyl symmetry
    intro lam; ring
