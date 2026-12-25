import OMAStatements.S_mo_207673

open OMA.S_mo_207673

namespace O259W207673

theorem toR2_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    toR2 (A * B) = toR2 A * toR2 B := by
  ext i j
  simp [toR2, Matrix.mul_apply, Fin.sum_univ_two]

theorem embed_mul (m n : Matrix (Fin 2) (Fin 2) ℝ) : embed (m * n) = embed m * embed n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

theorem det2 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
  have h := γ.2
  rw [Matrix.det_fin_two] at h
  exact h

theorem restrict_inv (F : Matrix (Fin 3) (Fin 3) ℝ → ℂ)
    (hF : ∀ (γ : Matrix.SpecialLinearGroup (Fin 3) ℤ) m, F (toR3 γ * m) = F m)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : Matrix (Fin 2) (Fin 2) ℝ) :
    F (embed (toR2 γ * m)) = F (embed m) := by
  let E3 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    ⟨!![(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, 0;
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1, 0; 0, 0, 1], by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.tail_cons, Matrix.head_fin_const]
      linear_combination det2 γ⟩
  have e : embed (toR2 γ) = toR3 E3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embed, toR2, toR3, E3]
  rw [embed_mul, e, hF]

theorem gamma1_shift (N : ℕ) [NeZero N] (F : Matrix (Fin 3) (Fin 3) ℝ → ℂ)
    (hF : ∀ (γ : Matrix.SpecialLinearGroup (Fin 3) ℤ) m, F (toR3 γ * m) = F m)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma1 N)
    (m : Matrix (Fin 2) (Fin 2) ℝ) :
    F (eta N * embed (toR2 γ * m)) = F (eta N * embed m) := by
  obtain ⟨-, hd, hc⟩ := (CongruenceSubgroup.Gamma1_mem N γ).mp hγ
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hc
  obtain ⟨d', hd'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) N).mp (by rw [Int.cast_one]; exact hd.symm)
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hcR : (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) = (N : ℝ) * (c' : ℝ) := by
    exact_mod_cast hc'
  have hdR : (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) - 1 = (N : ℝ) * (d' : ℝ) := by
    exact_mod_cast hd'
  let M3 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    ⟨!![(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, 0;
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1, 0; c', d', 1], by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.tail_cons, Matrix.head_fin_const]
      linear_combination det2 γ⟩
  have key : eta N * embed (toR2 γ) = toR3 M3 * eta N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eta, embed, toR2, toR3, M3, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try field_simp) <;> linarith [hcR, hdR]
  rw [embed_mul, ← Matrix.mul_assoc, key, Matrix.mul_assoc, hF]

theorem reps (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      γ ∈ CongruenceSubgroup.Gamma0 N ∧ dmod N γ = u := by
  have hcop : Nat.Coprime (u : ZMod N).val N := ZMod.val_coe_unit_coprime u
  have hb := Nat.gcd_eq_gcd_ab (u : ZMod N).val N
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at hb
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![Nat.gcdA (u : ZMod N).val N, -Nat.gcdB (u : ZMod N).val N;
        (N : ℤ), ((u : ZMod N).val : ℤ)], by
      rw [Matrix.det_fin_two_of]
      linear_combination (-1 : ℤ) * hb⟩
  refine ⟨γ, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem]
    simp [γ]
  · simp [dmod, γ]

theorem gamma0_unit (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) : IsUnit (dmod N γ) := by
  have h := congrArg (fun z : ℤ => (z : ZMod N)) (det2 γ)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at h
  rw [CongruenceSubgroup.Gamma0_mem.mp hγ, mul_zero, sub_zero] at h
  exact IsUnit.of_mul_eq_one_right _ h

end O259W207673

open O259W207673 in
theorem OMA.solution : type_of% @OMA.S_mo_207673.main := by
  intro N _ χ
  refine ⟨reps N, ?_⟩
  intro F g hF hg
  have hg1 : ∀ γ ∈ CongruenceSubgroup.Gamma1 N, ∀ m, g (toR2 γ * m) = g m := by
    intro γ hγ m
    have h0 := CongruenceSubgroup.Gamma1_in_Gamma0 N hγ
    have hd : dmod N γ = 1 := ((CongruenceSubgroup.Gamma1_mem N γ).mp hγ).2.1
    rw [hg γ h0, hd, map_one, one_mul]
  refine ⟨restrict_inv F hF, hg1, ?_, ?_, gamma1_shift N F hF, ?_⟩
  · intro hχ m h
    obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
    obtain ⟨γ, hγ0, hγd⟩ := reps N u
    have e := h γ hγ0
    rw [restrict_inv F hF, hg γ hγ0, hγd] at e
    have e2 : F (embed m) * g m * (χ (u : ZMod N) - 1) = 0 := by linear_combination e
    exact (mul_eq_zero.mp e2).resolve_right (sub_ne_zero.mpr hu)
  · intro hχ I hI
    obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
    obtain ⟨γ, hγ0, hγd⟩ := reps N u
    have hφ : ∀ γ ∈ CongruenceSubgroup.Gamma1 N, ∀ m,
        (fun m => F (embed m) * g m) (toR2 γ * m) = (fun m => F (embed m) * g m) m := by
      intro γ' hγ' m
      simp only
      rw [restrict_inv F hF, hg1 γ' hγ' m]
    have e := hI (fun m => F (embed m) * g m) hφ γ hγ0
    have hfun : (fun m => (fun m => F (embed m) * g m) (toR2 γ * m)) =
        χ (u : ZMod N) • (fun m => F (embed m) * g m) := by
      funext m
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [restrict_inv F hF, hg γ hγ0, hγd]
      ring
    rw [hfun, map_smul, smul_eq_mul] at e
    have e2 : I (fun m => F (embed m) * g m) * (χ (u : ZMod N) - 1) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp e2).resolve_right (sub_ne_zero.mpr hu)
  · intro rep hrep γ hγ m
    set w := (gamma0_unit N γ hγ).unit with hwdef
    have hw : (w : ZMod N) = dmod N γ := IsUnit.unit_spec _
    have stepA : ∀ u : (ZMod N)ˣ, F (eta N * embed (toR2 (rep u) * (toR2 γ * m))) =
        F (eta N * embed (toR2 (rep (u * w)) * m)) := by
      intro u
      let A0 : CongruenceSubgroup.Gamma0 N := ⟨rep u, (hrep u).1⟩
      let G0 : CongruenceSubgroup.Gamma0 N := ⟨γ, hγ⟩
      let B0 : CongruenceSubgroup.Gamma0 N := ⟨rep (u * w), (hrep (u * w)).1⟩
      have hA : CongruenceSubgroup.Gamma0Map N A0 = (u : ZMod N) := (hrep u).2
      have hB : CongruenceSubgroup.Gamma0Map N B0 = ((u * w : (ZMod N)ˣ) : ZMod N) :=
        (hrep (u * w)).2
      have hG : CongruenceSubgroup.Gamma0Map N G0 = (w : ZMod N) := hw.symm
      have hBinv : CongruenceSubgroup.Gamma0Map N B0⁻¹ * ((u * w : (ZMod N)ˣ) : ZMod N) = 1 := by
        rw [← hB, ← map_mul, inv_mul_cancel, map_one]
      have hmap : CongruenceSubgroup.Gamma0Map N (A0 * G0 * B0⁻¹) = 1 := by
        rw [map_mul, map_mul, hA, hG, ← Units.val_mul, mul_comm]
        exact hBinv
      have hδ : ((A0 * G0 * B0⁻¹ : CongruenceSubgroup.Gamma0 N) :
          Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ CongruenceSubgroup.Gamma1 N := by
        rw [CongruenceSubgroup.Gamma1_mem]
        exact (CongruenceSubgroup.Gamma1_to_Gamma0_mem (A0 * G0 * B0⁻¹)).mp hmap
      have hprod : rep u * γ = ((A0 * G0 * B0⁻¹ : CongruenceSubgroup.Gamma0 N) :
          Matrix.SpecialLinearGroup (Fin 2) ℤ) * rep (u * w) := by
        have : ((A0 * G0 * B0⁻¹ : CongruenceSubgroup.Gamma0 N) :
            Matrix.SpecialLinearGroup (Fin 2) ℤ) = rep u * γ * (rep (u * w))⁻¹ := rfl
        rw [this, inv_mul_cancel_right]
      rw [← Matrix.mul_assoc, ← toR2_mul, hprod, toR2_mul, Matrix.mul_assoc]
      exact gamma1_shift N F hF _ hδ _
    have stepB : twisted N χ F rep (toR2 γ * m) =
        χ ((w⁻¹ : (ZMod N)ˣ) : ZMod N) * twisted N χ F rep m := by
      unfold twisted
      simp_rw [stepA]
      rw [Finset.mul_sum]
      calc ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * F (eta N * embed (toR2 (rep (u * w)) * m))
          = ∑ u : (ZMod N)ˣ, χ ((w⁻¹ : (ZMod N)ˣ) : ZMod N) *
              (χ ((u * w : (ZMod N)ˣ) : ZMod N) * F (eta N * embed (toR2 (rep (u * w)) * m))) := by
            apply Finset.sum_congr rfl
            intro u _
            rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_comm u w, ← mul_assoc,
              inv_mul_cancel, one_mul]
        _ = ∑ v : (ZMod N)ˣ, χ ((w⁻¹ : (ZMod N)ˣ) : ZMod N) *
              (χ (v : ZMod N) * F (eta N * embed (toR2 (rep v) * m))) :=
            Equiv.sum_comp (Equiv.mulRight w) (fun v => χ ((w⁻¹ : (ZMod N)ˣ) : ZMod N) *
              (χ (v : ZMod N) * F (eta N * embed (toR2 (rep v) * m))))
    rw [stepB, hg γ hγ m, ← hw]
    have hc : χ ((w⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (w : ZMod N) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    linear_combination (twisted N χ F rep m * g m) * hc
