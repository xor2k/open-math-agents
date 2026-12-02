import OMAStatements.S_mo_376523

open OMA.S_mo_376523

namespace OMA.Proof_mo_376523

private noncomputable def sgnZ2 (x : ℝˣ) : ZMod 2 :=
  if (x : ℝ) < 0 then 1 else 0

private lemma sgnZ2_mul (a b : ℝˣ) : sgnZ2 (a * b) = sgnZ2 a + sgnZ2 b := by
  simp only [sgnZ2, Units.val_mul]
  rcases lt_trichotomy (a : ℝ) 0 with ha | ha | ha <;>
    rcases lt_trichotomy (b : ℝ) 0 with hb | hb | hb
  · have hab : ¬ (a : ℝ) * (b : ℝ) < 0 := not_lt.mpr (mul_pos_of_neg_of_neg ha hb).le
    simp [ha, hb, hab]
    decide
  · exact absurd hb b.ne_zero
  · have hab : (a : ℝ) * (b : ℝ) < 0 := mul_neg_of_neg_of_pos ha hb
    simp [ha, not_lt.mpr hb.le, hab]
  · exact absurd ha a.ne_zero
  · exact absurd ha a.ne_zero
  · exact absurd ha a.ne_zero
  · have hab : (a : ℝ) * (b : ℝ) < 0 := mul_neg_of_pos_of_neg ha hb
    simp [not_lt.mpr ha.le, hb, hab]
  · exact absurd hb b.ne_zero
  · have hab : ¬ (a : ℝ) * (b : ℝ) < 0 := not_lt.mpr (mul_nonneg ha.le hb.le)
    simp [not_lt.mpr ha.le, not_lt.mpr hb.le, hab]

private noncomputable def signHom (n : ℕ) : Words n ℝ →+ ZMod 2 :=
  FreeAbelianGroup.lift (fun v => ∏ i : Fin n, sgnZ2 (v i))

private lemma signHom_relation (n : ℕ) {w : Words n ℝ} (hw : Relation n ℝ w) :
    signHom n w = 0 := by
  cases hw with
  | multilinear v i a b =>
    simp [signHom]
    have hupd (x : ℝˣ) :
        (∏ j : Fin n, sgnZ2 (Function.update v i x j)) =
          (∏ j ∈ Finset.univ.erase i, sgnZ2 (v j)) * sgnZ2 x := by
      rw [← Finset.prod_erase_mul Finset.univ (fun j => sgnZ2 (Function.update v i x j))
        (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hupd (a * b), hupd a, hupd b, sgnZ2_mul]
    ring
  | steinberg v i j h hs =>
    simp [signHom]
    have hnot : ¬ (v i : ℝ) < 0 ∨ ¬ (v j : ℝ) < 0 := by
      by_contra hcon
      push Not at hcon
      linarith
    rcases hnot with hi | hj
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [sgnZ2, hi]
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [sgnZ2, hj]

private lemma classOf_neg_one_ne_zero (n : ℕ) :
    classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) ≠ 0 := by
  intro hzero
  have hmem : FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ)) ∈ relations n ℝ :=
    (QuotientAddGroup.eq_zero_iff _).mp hzero
  have hle : relations n ℝ ≤ (signHom n).ker :=
    (AddSubgroup.closure_le _).mpr fun _ hw => signHom_relation n hw
  have hval : signHom n (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) = 0 := hle hmem
  have hneg : sgnZ2 (-1 : ℝˣ) = 1 := by
    simp [sgnZ2]
  simp [signHom, hneg] at hval

private lemma classOf_update_mul {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) (a b : Kˣ) :
    classOf (FreeAbelianGroup.of (Function.update v i (a * b))) =
      classOf (FreeAbelianGroup.of (Function.update v i a)) +
        classOf (FreeAbelianGroup.of (Function.update v i b)) := by
  have hmem :
      FreeAbelianGroup.of (Function.update v i (a * b))
        - FreeAbelianGroup.of (Function.update v i a)
        - FreeAbelianGroup.of (Function.update v i b) ∈ relations n K :=
    AddSubgroup.subset_closure (Relation.multilinear v i a b)
  have hq :
      classOf (FreeAbelianGroup.of (Function.update v i (a * b)))
        - classOf (FreeAbelianGroup.of (Function.update v i a))
        - classOf (FreeAbelianGroup.of (Function.update v i b)) = 0 := by
    rw [← map_sub, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hmem
  rw [sub_sub, sub_eq_zero] at hq
  exact hq

private lemma classOf_update_one {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) :
    classOf (FreeAbelianGroup.of (Function.update v i 1)) = 0 := by
  have h := classOf_update_mul v i 1 1
  rw [mul_one] at h
  exact left_eq_add.mp h

private lemma classOf_neg_one_complex_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ))) = 0 := by
  let u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hu : u * u = -1 := by
    ext
    simp [u, Complex.I_mul_I]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let v₀ : Fin n → ℂˣ := fun _ => -1
  have hv₀ : v₀ = Function.update v₀ i₀ (u * u) := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [v₀, hu]
    · simp [Function.update_of_ne hj, v₀]
  let w : Fin n → ℂˣ := Function.update v₀ i₀ u
  have hw : w = Function.update w i₁ (-1) := by
    ext j
    by_cases hj : j = i₁
    · subst hj; simp [w, Function.update_of_ne hi, v₀]
    · simp [Function.update_of_ne hj]
  calc
    classOf (FreeAbelianGroup.of v₀)
        = classOf (FreeAbelianGroup.of (Function.update v₀ i₀ (u * u))) := by rw [← hv₀]
    _ = classOf (FreeAbelianGroup.of w) + classOf (FreeAbelianGroup.of w) :=
          classOf_update_mul v₀ i₀ u u
    _ = classOf (FreeAbelianGroup.of (Function.update w i₁ (-1))) +
          classOf (FreeAbelianGroup.of (Function.update w i₁ (-1))) := by rw [← hw]
    _ = classOf (FreeAbelianGroup.of (Function.update w i₁ ((-1) * (-1)))) :=
          (classOf_update_mul w i₁ (-1) (-1)).symm
    _ = classOf (FreeAbelianGroup.of (Function.update w i₁ 1)) := by simp
    _ = 0 := classOf_update_one w i₁

end OMA.Proof_mo_376523

theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn hall
  obtain ⟨A, hcomm, _, e, he⟩ := hall ℝ
  let x : Words n ℝ := FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))
  let f : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  have h1 := he ℝ ℂ f x
  have h2 := he ℝ ℂ f 0
  have hmapx :
      classOf (FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) x) = 0 := by
    simp only [x, FreeAbelianGroup.map_of_apply]
    have hfun : (fun i : Fin n => Units.map f.toMonoidHom (-1 : ℝˣ)) =
        fun _ : Fin n => (-1 : ℂˣ) := by
      ext i
      simp
    rw [hfun]
    exact OMA.Proof_mo_376523.classOf_neg_one_complex_eq_zero n hn
  have hmap0 :
      classOf (FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) (0 : Words n ℝ)) =
        (0 : Milnor n ℂ) := by
    simp
  rw [hmapx] at h1
  rw [hmap0] at h2
  rw [show (classOf (0 : Words n ℝ) : Milnor n ℝ) = 0 from map_zero _] at h2
  have hcomp : f.comp (e ℝ (classOf x)) = f.comp (e ℝ 0) := by
    rw [← h1, ← h2]
  have hinj : Function.Injective f := RingHom.injective f.toRingHom
  have heq : e ℝ (classOf x) = e ℝ 0 := by
    ext a
    exact hinj (AlgHom.congr_fun hcomp a)
  have hcx : classOf x = 0 := e ℝ |>.injective heq
  exact OMA.Proof_mo_376523.classOf_neg_one_ne_zero n hcx
