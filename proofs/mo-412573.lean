import OMAStatements.S_mo_412573

open scoped BigOperators
open PowerSeries OMA.S_mo_412573

namespace OMA.MomentTreeProof

variable {R : Type*} [CommRing R]

private theorem inverse_zero (m : ℕ → R) :
    constantCoeff (inverseMomentSeries m) = 0 := by
  unfold inverseMomentSeries
  apply PowerSeries.constantCoeff_substInvOfIsUnit

private theorem inverse_mul (m : ℕ → R) :
    inverseMomentSeries m * freeCumulantSeries m = X := by
  have hh : HasSubst (inverseMomentSeries m) :=
    HasSubst.of_constantCoeff_zero' (inverse_zero m)
  have he : (X * normalizedMoments m).subst (inverseMomentSeries m) = X := by
    unfold inverseMomentSeries
    apply PowerSeries.subst_substInvOfIsUnit_right
    simp
  rw [← coe_substAlgHom hh, map_mul, substAlgHom_X, coe_substAlgHom] at he
  exact he

private noncomputable def monomial (w : R) (d : ℕ) : PowerSeries R :=
  C w * X ^ d

private noncomputable def trees (m : ℕ → R) (b h : ℕ) : PowerSeries R :=
  ∑ t : PlaneTree b h, monomial (PlaneTree.weight m h t) (PlaneTree.leaves h t)

private theorem children_sum (m : ℕ → R) (b h a : ℕ) (w : R) :
    (∑ f : Fin a → PlaneTree b h,
      monomial (w * ∏ i, PlaneTree.weight m h (f i))
        (∑ i, PlaneTree.leaves h (f i))) = C w * trees m b h ^ a := by
  classical
  simp only [monomial, map_mul, mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  congr 1
  simp_rw [map_prod C, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _ : Fin a, trees m b h :=
      (Fintype.prod_sum (fun (_ : Fin a) (t : PlaneTree b h) =>
        monomial (PlaneTree.weight m h t) (PlaneTree.leaves h t))).symm
    _ = _ := by simp

private theorem trees_zero (m : ℕ → R) (b : ℕ) : trees m b 0 = X := by
  change (∑ _ : Unit, monomial (1 : R) 1) = X
  simp [monomial]

private theorem trees_succ (m : ℕ → R) (b h : ℕ) :
    trees m b (h + 1) = X - ∑ k : Fin b, C (m (k.val + 1)) * trees m b h ^ (k.val + 2) := by
  classical
  change (∑ t : Unit ⊕ (Σ k : Fin b, Fin (k.val + 2) → PlaneTree b h),
    monomial (PlaneTree.weight m (h + 1) t) (PlaneTree.leaves (h + 1) t)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  calc
    _ = X + ∑ k : Fin b, C (-m (k.val + 1)) * trees m b h ^ (k.val + 2) := by
      congr 1
      · simp [monomial, PlaneTree.weight, PlaneTree.leaves]
      · apply Finset.sum_congr rfl
        intro k _
        exact children_sum m b h (k.val + 2) (-m (k.val + 1))
    _ = _ := by simp [sub_eq_add_neg, Finset.sum_neg_distrib]

private noncomputable def momentEval (m : ℕ → R) (b : ℕ) (s : PowerSeries R) : PowerSeries R :=
  1 + ∑ k : Fin b, C (m (k.val + 1)) * s ^ (k.val + 1)

private theorem diagram_series (m : ℕ → R) (b : ℕ) :
    (∑ t : Diagram b, monomial (t.weight m) t.leaves) = momentEval m b (trees m b b) := by
  classical
  change (∑ t : Unit ⊕ (Σ k : Fin b, Fin (k.val + 1) → PlaneTree b b),
    monomial (Diagram.weight m t) (Diagram.leaves t)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  unfold momentEval
  congr 1
  · simp [Diagram.weight, Diagram.leaves, monomial]
  · apply Finset.sum_congr rfl
    intro k _
    exact children_sum m b b (k.val + 1) (m (k.val + 1))

private theorem moment_truncation (m : ℕ → R) (b : ℕ) :
    (X : PowerSeries R) ^ (b + 1) ∣ normalizedMoments m - momentEval m b X := by
  classical
  rw [X_pow_dvd_iff]
  intro i hi
  simp only [map_sub, sub_eq_zero, normalizedMoments, coeff_mk, momentEval,
    map_add, map_sum, coeff_one, coeff_C_mul_X_pow]
  cases i with
  | zero => simp
  | succ i =>
    have hib : i < b := by omega
    rw [Finset.sum_eq_single (⟨i, hib⟩ : Fin b)]
    · simp
    · intro k _ hne
      have hh : i ≠ k.val := fun he => hne (Fin.ext he.symm)
      simp [hh]
    · simp

private theorem cumulant_truncation (m : ℕ → R) (b : ℕ) :
    (X : PowerSeries R) ^ (b + 1) ∣
      freeCumulantSeries m - momentEval m b (inverseMomentSeries m) := by
  have hh : HasSubst (inverseMomentSeries m) :=
    HasSubst.of_constantCoeff_zero' (inverse_zero m)
  have hc (r : R) : substAlgHom hh (C r) = C r :=
    (substAlgHom hh).commutes r
  have hd := map_dvd (substAlgHom hh) (moment_truncation m b)
  rw [map_pow, substAlgHom_X, map_sub] at hd
  have hm : substAlgHom hh (momentEval m b X) = momentEval m b (inverseMomentSeries m) := by
    simp only [momentEval, map_add, map_one, map_sum, map_mul, map_pow, hc, substAlgHom_X]
  rw [hm, coe_substAlgHom] at hd
  exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (inverse_zero m)) _).trans hd

private theorem moment_congr (m : ℕ → R) (b d : ℕ) {s t : PowerSeries R}
    (h : (X : PowerSeries R) ^ d ∣ s - t) :
    (X : PowerSeries R) ^ d ∣ momentEval m b s - momentEval m b t := by
  simp only [momentEval, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun k _ =>
    dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow s t (k.val + 1))) _

private theorem tree_step (m : ℕ → R) (b h : ℕ) :
    trees m b (h + 1) = X - trees m b h * (momentEval m b (trees m b h) - 1) := by
  rw [trees_succ, momentEval, add_comm (1 : PowerSeries R), add_sub_cancel_right,
    Finset.mul_sum]
  simp only [show ∀ k : Fin b, k.val + 2 = (k.val + 1) + 1 from fun _ => rfl,
    pow_succ, mul_comm, mul_assoc]

private theorem precision_le {d e : ℕ} (h : d ≤ e) {s : PowerSeries R}
    (hs : X ^ e ∣ s) : X ^ d ∣ s :=
  (pow_dvd_pow X h).trans hs

private theorem cumulant_close (m : ℕ → R) (b d : ℕ) {s : PowerSeries R}
    (hd : d ≤ b + 1) (hs : X ^ d ∣ s - inverseMomentSeries m) :
    X ^ d ∣ freeCumulantSeries m - momentEval m b s := by
  have he := moment_congr m b d hs
  have ht := precision_le hd (cumulant_truncation m b)
  convert dvd_sub ht he using 1
  ring

private theorem tree_precision (m : ℕ → R) (b h : ℕ) (hh : h ≤ b) :
    (X : PowerSeries R) ^ (h + 1) ∣ trees m b h - inverseMomentSeries m := by
  have ho : X ∣ inverseMomentSeries m := X_dvd_iff.mpr (inverse_zero m)
  have hc : X ∣ freeCumulantSeries m - 1 := by
    simpa [momentEval] using cumulant_truncation m 0
  induction h with
  | zero =>
    simpa [trees_zero] using dvd_sub (dvd_refl X) ho
  | succ h ih =>
    have hdiff := ih (by omega)
    have hs : X ∣ trees m b h := by
      have hh' : X ^ 1 ∣ trees m b h - inverseMomentSeries m :=
        precision_le (by omega) hdiff
      rw [pow_one] at hh'
      simpa using dvd_add hh' ho
    have he := cumulant_close m b (h + 1) (by omega) hdiff
    have hstep : trees m b (h + 1) - inverseMomentSeries m =
        (inverseMomentSeries m - trees m b h) * (freeCumulantSeries m - 1) +
        trees m b h * (freeCumulantSeries m - momentEval m b (trees m b h)) := by
      rw [tree_step, ← inverse_mul m]
      ring
    rw [hstep, pow_succ]
    apply dvd_add
    · exact mul_dvd_mul (dvd_sub_comm.mp hdiff) hc
    · rw [mul_comm (X ^ (h + 1)) X]
      exact mul_dvd_mul hs he

end OMA.MomentTreeProof

open OMA.MomentTreeProof

theorem OMA.solution : type_of% @OMA.S_mo_412573.main := by
  intro R _ m n
  classical
  have hd := cumulant_close m n (n + 1) le_rfl (tree_precision m n n le_rfl)
  have hc := (X_pow_dvd_iff.mp hd) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hc
  rw [hc, ← diagram_series, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp [MomentTreeProof.monomial, coeff_C_mul_X_pow, eq_comm]
