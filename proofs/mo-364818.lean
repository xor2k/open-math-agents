import OMAStatements.S_mo_364818

open OMA.S_mo_364818

namespace OMA.S_mo_364818

private lemma det_ne_zero {k : Type*} [Field k] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k)) :
    (g.1.det : LaurentSeries k) ≠ 0 := by
  intro h
  have hu : IsUnit g.1.det := (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit
  rw [h] at hu
  exact not_isUnit_zero hu

private lemma order_ps_unit {k : Type*} [Field k] (u : (PowerSeries k)ˣ) :
    (psToLs k (u : PowerSeries k)).order = 0 := by
  have h0 : PowerSeries.constantCoeff (u : PowerSeries k) ≠ 0 := by
    intro hc
    have hu : IsUnit (PowerSeries.constantCoeff (u : PowerSeries k)) :=
      u.isUnit.map (PowerSeries.constantCoeff : PowerSeries k →+* k)
    rw [hc] at hu
    exact not_isUnit_zero hu
  have hcoeff0 : (psToLs k (u : PowerSeries k)).coeff 0 ≠ 0 := by
    change (HahnSeries.ofPowerSeries ℤ k (u : PowerSeries k)).coeff ((0 : ℕ) : ℤ) ≠ 0
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  have hne : (psToLs k (u : PowerSeries k)) ≠ 0 := by
    intro hz
    rw [hz] at hcoeff0
    exact hcoeff0 rfl
  have hge : 0 ≤ (psToLs k (u : PowerSeries k)).order := by
    set x : LaurentSeries k := psToLs k (u : PowerSeries k)
    have hmem : x.order ∈ x.support := by
      unfold HahnSeries.order
      rw [dif_neg hne]
      exact Set.IsWF.min_mem x.isWF_support _
    have hx : x = HahnSeries.ofPowerSeries ℤ k (u : PowerSeries k) := rfl
    rw [hx, HahnSeries.ofPowerSeries_apply] at hmem
    have hsub := HahnSeries.support_embDomain_subset hmem
    rcases hsub with ⟨n, _, hn⟩
    have heq : (n : ℤ) = x.order := hn
    omega
  have hle : (psToLs k (u : PowerSeries k)).order ≤ 0 :=
    HahnSeries.order_le_of_coeff_ne_zero hcoeff0
  exact le_antisymm hle hge

private lemma detVal_mul {k : Type*} [Field k] {n : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k)) :
    detVal k n (g * h) = detVal k n g + detVal k n h := by
  simp only [detVal, Units.val_mul, Matrix.det_mul]
  exact HahnSeries.order_mul (det_ne_zero g) (det_ne_zero h)

private lemma detVal_one {k : Type*} [Field k] {n : ℕ} :
    detVal k n 1 = 0 := by
  simp [detVal]

private lemma detVal_incl {k : Type*} [Field k] {n : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin n) (PowerSeries k)) :
    detVal k n (inclGL k n u) = 0 := by
  have hdet_eq : ((inclGL k n u).1).det = psToLs k u.1.det := by
    exact (RingHom.map_det (psToLs k) u.1).symm
  change (HahnSeries.order ((inclGL k n u).1).det) = 0
  rw [hdet_eq]
  have hdet_unit : IsUnit u.1.det := (Matrix.isUnit_iff_isUnit_det u.1).mp u.isUnit
  rcases hdet_unit with ⟨du, hdu⟩
  rw [← hdu]
  exact order_ps_unit du

end OMA.S_mo_364818

theorem OMA.solution : type_of% @OMA.S_mo_364818.main := by
  intro k _ n
  refine ⟨detVal_mul, detVal_one, detVal_incl, ?_⟩
  let pi0 : (Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k) ⧸ (inclGL k n).range) → ℤ :=
    Quotient.lift (detVal k n) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ (inclGL k n).range := (QuotientGroup.leftRel_apply).mp hrel
      rcases hmem with ⟨u, hu⟩
      have h2 : g₂ = g₁ * inclGL k n u := by
        rw [hu, mul_inv_cancel_left]
      rw [h2, detVal_mul, detVal_incl, add_zero])
  have hpi0_mk : ∀ g, pi0 (QuotientGroup.mk g) = detVal k n g := fun _ => rfl
  refine ⟨pi0, hpi0_mk, ?_, ?_, ?_⟩
  · intro u q
    refine Quotient.inductionOn q ?_
    intro g
    change pi0 (QuotientGroup.mk (inclGL k n u * g)) = pi0 (QuotientGroup.mk g)
    rw [hpi0_mk, hpi0_mk, detVal_mul, detVal_incl, zero_add]
  · intro lam
    let M : Matrix (Fin n) (Fin n) (LaurentSeries k) :=
      Matrix.diagonal fun i => HahnSeries.single (lam i) (1 : k)
    let Minv : Matrix (Fin n) (Fin n) (LaurentSeries k) :=
      Matrix.diagonal fun i => HahnSeries.single (-lam i) (1 : k)
    have hmul1 : M * Minv = 1 := by
      simp [M, Minv, Matrix.diagonal_mul_diagonal, HahnSeries.single_mul_single]
    have hmul2 : Minv * M = 1 := by
      simp [M, Minv, Matrix.diagonal_mul_diagonal, HahnSeries.single_mul_single]
    let g : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k) :=
      ⟨M, Minv, hmul1, hmul2⟩
    refine ⟨g, ?_, ?_⟩
    · intro i j
      simp [g, M, Matrix.diagonal]
    · rw [hpi0_mk]
      simp only [detVal, g, M, Matrix.det_diagonal]
      have hprod : ∏ i : Fin n, HahnSeries.single (lam i) (1 : k) =
          HahnSeries.single (∑ i : Fin n, lam i) (1 : k) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih, HahnSeries.single_mul_single, one_mul]
      rw [hprod]
      exact HahnSeries.order_single (one_ne_zero : (1 : k) ≠ 0)
  · intro hn m
    let lam : Fin n → ℤ := fun i => if i.val = 0 then m else 0
    let M : Matrix (Fin n) (Fin n) (LaurentSeries k) :=
      Matrix.diagonal fun i => HahnSeries.single (lam i) (1 : k)
    let Minv : Matrix (Fin n) (Fin n) (LaurentSeries k) :=
      Matrix.diagonal fun i => HahnSeries.single (-lam i) (1 : k)
    have hmul1 : M * Minv = 1 := by
      simp [M, Minv, Matrix.diagonal_mul_diagonal, HahnSeries.single_mul_single]
    have hmul2 : Minv * M = 1 := by
      simp [M, Minv, Matrix.diagonal_mul_diagonal, HahnSeries.single_mul_single]
    let g : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k) :=
      ⟨M, Minv, hmul1, hmul2⟩
    refine ⟨QuotientGroup.mk g, ?_⟩
    rw [hpi0_mk]
    simp only [detVal, g, M, Matrix.det_diagonal]
    have hprod : ∏ i : Fin n, HahnSeries.single (lam i) (1 : k) =
        HahnSeries.single (∑ i : Fin n, lam i) (1 : k) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, HahnSeries.single_mul_single, one_mul]
    rw [hprod, HahnSeries.order_single (one_ne_zero : (1 : k) ≠ 0)]
    have hsum : ∑ i : Fin n, lam i = m := by
      have hmem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [lam]
      · intro i _ hi
        have : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
        simp [lam, this]
      · intro h; exact (h hmem).elim
    exact hsum
