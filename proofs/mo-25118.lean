import OMAStatements.S_mo_25118

/-!
For a factorizable two-by-two matrix, the lowest nonzero coefficient in `X`
is either unitary over the Laurent ring in `Y` or annihilates a Laurent column
of squared norm one. The second alternative comes from the rightmost delay
after opposite delays have been canceled.

The example below has a lowest coefficient whose kernels at `Y = -1/2` and
`Y = -2` are the two distinct coordinate lines. Laurent conjugation exchanges
these evaluations, so every Laurent column in the kernel has squared norm
zero at `Y = -1/2`.
-/

open Matrix hiding single
open AddMonoidAlgebra

namespace OMA.Mo25118

open OMA.S_mo_25118

noncomputable section

private abbrev S := AddMonoidAlgebra ℂ ℤ
private abbrev T := AddMonoidAlgebra S ℤ
private abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A

/-- Reverse the exponents and apply a ring homomorphism to the coefficients. -/
private def reverseExponents {A G : Type*} [CommRing A] [AddCommGroup G]
    (c : A →+* A) : AddMonoidAlgebra A G →+* AddMonoidAlgebra A G :=
  (mapRingHom G c).comp
    (mapDomainRingEquiv A (AddEquiv.neg G)).toRingHom

@[simp] private lemma reverse_single {A G : Type*} [CommRing A] [AddCommGroup G]
    (c : A →+* A) (a : G) (v : A) :
    reverseExponents c (single a v : AddMonoidAlgebra A G) = single (-a) (c v) := by
  simp [reverseExponents]

private def sStar : S →+* S := reverseExponents (starRingEnd ℂ)
private def tStar : T →+* T := reverseExponents sStar
private def rStar : R →+* R := reverseExponents (starRingEnd ℂ)

@[simp] private lemma sStar_single (i : ℤ) (c : ℂ) :
    sStar (single i c) = single (-i) (star c) := reverse_single _ _ _

@[simp] private lemma tStar_single (i : ℤ) (u : S) :
    tStar (single i u) = single (-i) (sStar u) := reverse_single _ _ _

private lemma conj_eq (u : R) : conj u = rStar u := by
  change ofCoeff (Finsupp.mapRange (starRingEnd ℂ) (map_zero _)
    (Finsupp.mapDomain Neg.neg u.coeff)) = _
  apply coeff_injective
  simp only [rStar, reverseExponents, RingHom.comp_apply, coe_mapRingHom, coeff_map,
    toRingHom_mapDomainRingEquiv]
  rfl

private lemma sStar_involutive (u : S) : sStar (sStar u) = u := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single i c => simp only [sStar_single, neg_neg, star_star]

private def curry : R ≃+* T := AddMonoidAlgebra.curryRingEquiv

private lemma curry_star (u : R) : curry (rStar u) = tStar (curry u) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single g c =>
    rcases g with ⟨i, j⟩
    simp [-LaurentPolynomial.single_eq_C_mul_T, rStar, curry]

/-- Over a domain, the product of two Laurent polynomials has the sum of their
extreme exponents as its extreme exponent, at either end of the support. -/
private lemma unit_single {A : Type*} [CommRing A] [IsDomain A]
    {u v : AddMonoidAlgebra A ℤ} (h : u * v = 1) :
    ∃ a c, u = single a c ∧ c ≠ 0 := by
  classical
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  have extrema (D : ℤ → ℤ) (hi : D.Injective)
      (ha : ∀ a b, D (a + b) = D a + D b) :
      ∃ a ∈ u.coeff.support, ∃ b ∈ v.coeff.support,
        a + b = 0 ∧
        (∀ i ∈ u.coeff.support, D i ≤ D a) ∧ (∀ i ∈ v.coeff.support, D i ≤ D b) := by
    obtain ⟨a, au, ha'⟩ := Finset.exists_max_image u.coeff.support D
      (Finsupp.support_nonempty_iff.mpr (fun z => hu (coeff_injective z)))
    obtain ⟨b, bv, hb'⟩ := Finset.exists_max_image v.coeff.support D
      (Finsupp.support_nonempty_iff.mpr (fun z => hv (coeff_injective z)))
    have hn : (u * v).coeff (a + b) ≠ 0 := by
      rw [coeff_mul_add_of_uniqueAdd (a0 := a) (b0 := b)]
      · exact mul_ne_zero (Finsupp.mem_support_iff.mp au) (Finsupp.mem_support_iff.mp bv)
      · intro i j hi' hj' he
        have hDi := ha' i hi'
        have hDj := hb' j hj'
        have hh := congrArg D he
        rw [ha, ha] at hh
        exact ⟨hi (by omega), hi (by omega)⟩
    refine ⟨a, au, b, bv, ?_, ha', hb'⟩
    by_contra hab
    apply hn
    rw [h]
    change (single 0 1 : AddMonoidAlgebra A ℤ).coeff (a + b) = 0
    rw [coeff_single, Finsupp.single_eq_of_ne hab]
  obtain ⟨a, au, b, bv, hab, hau, hbv⟩ :=
    extrema id Function.injective_id (fun _ _ => rfl)
  obtain ⟨c, cu, d, dv, hcd, hcu, hdv⟩ :=
    extrema Neg.neg neg_injective (fun a b => by omega)
  have hca : c ≤ a := hau c cu
  have hdb : d ≤ b := hbv d dv
  have he : a = c := by omega
  refine ⟨a, u.coeff a, ?_, Finsupp.mem_support_iff.mp au⟩
  apply coeff_injective
  ext i
  by_cases hi : i = a
  · subst i
    rw [coeff_single, Finsupp.single_eq_same]
  · rw [coeff_single, Finsupp.single_eq_of_ne hi]
    apply Finsupp.notMem_support_iff.mp
    intro hs
    have hia : i ≤ a := by simpa using hau i hs
    have hci : c ≤ i := by simpa using hcu i hs
    omega

private abbrev C : ℂ →+* S := AddMonoidAlgebra.singleZeroRingHom
private abbrev L : S →+* T := AddMonoidAlgebra.singleZeroRingHom
private def liftM : Mat S →+* Mat T := L.mapMatrix

@[simp] private lemma liftM_apply (U : Mat S) (i j : Fin 2) :
    liftM U i j = L (U i j) := rfl

@[simp] private lemma C_apply (z : ℂ) : C z = single 0 z := rfl
@[simp] private lemma L_apply (u : S) : L u = single 0 u := rfl

private def x (i : ℤ) : T := single i 1

@[simp] private lemma x_zero : x 0 = 1 := rfl
private lemma x_mul (i j : ℤ) : x i * x j = x (i + j) := by
  simp only [x, single_mul_single, mul_one]

private def cf (A : Mat T) (k : ℤ) : Mat S := fun i j => (A i j).coeff k

private def shift (k : ℤ) (A : Mat T) : Mat T := x k • A

@[simp] private lemma shift_zero (A : Mat T) : shift 0 A = A := by simp [shift]
private lemma shift_shift (i j : ℤ) (A : Mat T) :
    shift i (shift j A) = shift (i + j) A := by simp [shift, smul_smul, x_mul]
private lemma shift_mul (i : ℤ) (A B : Mat T) :
    shift i A * B = shift i (A * B) := smul_mul_assoc _ _ _
private lemma mul_shift (i : ℤ) (A B : Mat T) :
    A * shift i B = shift i (A * B) := mul_smul_comm _ _ _

@[simp] private lemma cf_shift (k m : ℤ) (A : Mat T) :
    cf (shift k A) m = cf A (m - k) := by
  apply Matrix.ext
  intro i j
  simp [-LaurentPolynomial.single_eq_C_mul_T, cf, shift, x, smul_eq_mul,
    coeff_single_mul_apply, sub_eq_neg_add]

private def delay (k : ℤ) : Mat T := diagonal ![x k, 1]
private def E : Mat S := diagonal ![0, 1]

@[simp] private lemma delay_zero : delay 0 = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [delay, one_apply]

@[simp] private lemma cf_lift (U : Mat S) (k : ℤ) :
    cf (liftM U) k = if k = 0 then U else 0 := by
  apply Matrix.ext
  intro i j
  by_cases hk : k = 0 <;> simp [hk, cf]

@[simp] private lemma cf_mul_lift (A : Mat T) (U : Mat S) (k : ℤ) :
    cf (A * liftM U) k = cf A k * U := by
  apply Matrix.ext
  intro i j
  simp only [cf, Matrix.mul_apply, Fin.sum_univ_two, coeff_add, Finsupp.add_apply,
    liftM_apply, L_apply, coeff_mul_single_zero]

private lemma cf_delay_apply (A : Mat T) (k m : ℤ) (i j : Fin 2) :
    cf (A * delay k) m i j = if j = 0 then cf A (m - k) i j else cf A m i j := by
  fin_cases j <;>
    simp [-LaurentPolynomial.single_eq_C_mul_T, cf, delay, Matrix.mul_diagonal, x,
      coeff_mul_single_apply, sub_eq_add_neg]

private lemma cf_delay_zero (A : Mat T) {k : ℤ} (h : cf A (-k) = 0) :
    cf (A * delay k) 0 = cf A 0 * E := by
  apply Matrix.ext
  intro i j
  rw [cf_delay_apply, zero_sub, h]
  fin_cases j <;> simp [E, Matrix.mul_diagonal]

private lemma E_ne_zero : E ≠ 0 := by
  intro h
  have hh := congrArg (fun M : Mat S => M 1 1) h
  simp [E] at hh

private lemma E_sandwich (U : Mat S) : E * U * E = U 1 1 • E := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [E, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]

private def adj (U : Mat S) : Mat S := (U.map sStar)ᵀ
private def IsUnitaryY (U : Mat S) : Prop := adj U * U = 1

private lemma unitaryY_one : IsUnitaryY 1 := by
  simp [IsUnitaryY, adj, Matrix.map_one]

private lemma unitaryY_mul {U V : Mat S} (hU : IsUnitaryY U) (hV : IsUnitaryY V) :
    IsUnitaryY (U * V) := by
  change adj U * U = 1 at hU
  change adj V * V = 1 at hV
  change adj (U * V) * (U * V) = 1
  have h : adj (U * V) = adj V * adj U := by
    simp [adj, Matrix.map_mul, Matrix.transpose_mul]
  rw [h, Matrix.mul_assoc, ← Matrix.mul_assoc (adj U), hU, one_mul, hV]

private lemma IsUnitaryY.right_inv {U : Mat S} (h : IsUnitaryY U) : U * adj U = 1 :=
  mul_eq_one_comm.mp h

private lemma IsUnitaryY.other_diag {U : Mat S} (h : IsUnitaryY U) (hz : U 1 1 = 0) :
    U 0 0 = 0 := by
  have hn := congrArg (fun M : Mat S => M 1 1) h
  have ho := congrArg (fun M : Mat S => M 1 0) h
  have hn' : sStar (U 0 1) * U 0 1 = 1 := by
    simpa [adj, Matrix.mul_apply, Fin.sum_univ_two, hz] using hn
  have ho' : sStar (U 0 1) * U 0 0 = 0 := by
    simpa [adj, Matrix.mul_apply, Fin.sum_univ_two, hz] using ho
  have hne : sStar (U 0 1) ≠ 0 := by
    intro he
    simp [he] at hn'
  exact (mul_eq_zero.mp ho').resolve_left hne

private lemma cancel_delays (a b s : ℤ) (U : Mat S)
    (h00 : U 0 0 = 0) (h11 : U 1 1 = 0) :
    delay a * liftM U * delay b =
      shift s (delay (a - s) * liftM U * delay (b - s)) := by
  have ha : x s * x (a - s) = x a := by rw [x_mul]; congr 1; omega
  have hb : x s * x (b - s) = x b := by rw [x_mul]; congr 1; omega
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [delay, shift, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, h00, h11]
  · rw [← mul_assoc, ha]
  · rw [mul_left_comm, hb]

/-- After a common monomial shift, a normalized product has a nonzero constant
coefficient. Each delay in the expression keeps that coefficient nonzero. -/
private inductive Normal : Mat T → Prop
  | base (U : Mat S) (hU : IsUnitaryY U) : Normal (liftM U)
  | step {A : Mat T} (hA : Normal A) (k : ℤ) (hk : 0 < k)
      (hn : cf A 0 * E ≠ 0) (U : Mat S) (hU : IsUnitaryY U) :
      Normal (A * delay k * liftM U)

private lemma Normal.no_neg {A : Mat T} (hA : Normal A) {m : ℤ} (hm : m < 0) :
    cf A m = 0 := by
  induction hA generalizing m with
  | base U hU => rw [cf_lift, if_neg (ne_of_lt hm)]
  | step hA k hk hn U hU ih =>
    rw [cf_mul_lift]
    suffices cf (_ * delay k) m = 0 by rw [this, zero_mul]
    apply Matrix.ext
    intro i j
    rw [cf_delay_apply, ih hm, ih (by omega : m - k < 0)]
    simp

private lemma Normal.zero_ne {A : Mat T} (hA : Normal A) : cf A 0 ≠ 0 := by
  cases hA with
  | base U hU =>
    rw [cf_lift, if_pos rfl]
    intro h
    change adj U * U = 1 at hU
    simp [h] at hU
  | step hA k hk hn U hU =>
    rw [cf_mul_lift, cf_delay_zero _ (hA.no_neg (by omega))]
    intro he
    apply hn
    have hh := congrArg (· * adj U) he
    rw [mul_assoc, hU.right_inv, mul_one, zero_mul] at hh
    exact hh

private lemma Normal.mul_lift {A : Mat T} (hA : Normal A) {U : Mat S} (hU : IsUnitaryY U) :
    Normal (A * liftM U) := by
  cases hA with
  | base V hV =>
    rw [← map_mul]
    exact .base _ (unitaryY_mul hV hU)
  | step hA k hk hn V hV =>
    rw [mul_assoc, ← map_mul]
    exact .step hA k hk hn _ (unitaryY_mul hV hU)

set_option maxHeartbeats 700000 in
private lemma Normal.append {A : Mat T} (hA : Normal A) :
    ∀ (U : Mat S), IsUnitaryY U → ∀ k : ℤ, 0 < k →
      ∃ s B, Normal B ∧ A * liftM U * delay k = shift s B := by
  induction hA with
  | base V hV =>
    intro U hU k hk
    rw [← map_mul]
    have hVU := unitaryY_mul hV hU
    have hn : cf (liftM (V * U)) 0 * E ≠ 0 := by
      rw [cf_lift, if_pos rfl]
      intro he
      apply E_ne_zero
      have hh := congrArg (adj (V * U) * ·) he
      change adj (V * U) * (V * U) = 1 at hVU
      rw [← mul_assoc, hVU, one_mul, mul_zero] at hh
      exact hh
    refine ⟨0, liftM (V * U) * delay k, ?_, by simp⟩
    simpa only [map_one, mul_one] using Normal.step (.base _ hVU) k hk hn 1 unitaryY_one
  | @step A hA a ha hn V hV ih =>
    intro U hU k hk
    let W := V * U
    have hW : IsUnitaryY W := unitaryY_mul hV hU
    rw [mul_assoc (A * delay a), ← map_mul]
    change ∃ s B, Normal B ∧ A * delay a * liftM W * delay k = shift s B
    by_cases hz : W 1 1 = 0
    · have h00 := hW.other_diag hz
      rw [mul_assoc (A * delay a), mul_assoc A, ← mul_assoc (delay a)]
      by_cases hka : k ≤ a
      · rw [cancel_delays a k k W h00 hz, mul_shift, sub_self, delay_zero, mul_one]
        by_cases he : a = k
        · rw [he, sub_self, delay_zero, one_mul]
          exact ⟨k, A * liftM W, hA.mul_lift hW, rfl⟩
        · refine ⟨k, A * delay (a - k) * liftM W, .step hA _ (by omega) hn W hW, ?_⟩
          rw [mul_assoc]
      · rw [cancel_delays a k a W h00 hz, mul_shift, sub_self, delay_zero, one_mul]
        obtain ⟨s, B, hB, he⟩ := ih W hW (k - a) (by omega)
        rw [← mul_assoc, he, shift_shift]
        exact ⟨a + s, B, hB, rfl⟩
    · have hlast : cf (A * delay a * liftM W) 0 * E ≠ 0 := by
        rw [cf_mul_lift, cf_delay_zero _ (hA.no_neg (by omega)),
          mul_assoc (cf A 0 * E), mul_assoc (cf A 0), ← mul_assoc E, E_sandwich, mul_smul_comm]
        exact smul_ne_zero hz hn
      refine ⟨0, A * delay a * liftM W * delay k, ?_, by simp⟩
      simpa only [map_one, mul_one] using
        Normal.step (.step hA a ha hn W hW) k hk hlast 1 unitaryY_one

private lemma Normal.constant_or_kernel {A : Mat T} (hA : Normal A) :
    (∃ U : Mat S, IsUnitaryY U ∧ cf A 0 = U) ∨
    ∃ v : Fin 2 → S, cf A 0 *ᵥ v = 0 ∧
      sStar (v 0) * v 0 + sStar (v 1) * v 1 = 1 := by
  cases hA with
  | base U hU => exact Or.inl ⟨U, hU, by rw [cf_lift, if_pos rfl]⟩
  | @step A hA k hk hn U hU =>
    refine Or.inr ⟨fun i => adj U i 0, ?_, ?_⟩
    · rw [cf_mul_lift, cf_delay_zero _ (hA.no_neg (by omega))]
      have h : (cf A 0 * E * U) * adj U = cf A 0 * E := by
        rw [mul_assoc, hU.right_inv, mul_one]
      funext i
      have hh := congrArg (fun M : Mat S => M i 0) h
      change ((cf A 0 * E * U) * adj U) i 0 = (cf A 0 * E) i 0 at hh
      unfold E at hh
      rw [Matrix.mul_diagonal] at hh
      simpa [Matrix.mulVec, dotProduct, ← Matrix.mul_apply, E] using hh
    · have h := congrArg (fun M : Mat S => M 0 0) hU.right_inv
      simpa [adj, Matrix.mul_apply, Fin.sum_univ_two, sStar_involutive, mul_comm] using h

private abbrev curryM : Mat R ≃+* Mat T := curry.mapMatrix

private lemma diag_entry_unit {d : Fin 2 → R} (h : IsParaunitary (diagonal d)) (i : Fin 2) :
    tStar (curry (d i)) * curry (d i) = 1 := by
  have hh := congrArg (fun M : Mat R => M i i) h
  change (((diagonal d).map conj)ᵀ * diagonal d) i i = (1 : Mat R) i i at hh
  rw [Matrix.mul_diagonal] at hh
  have hd : conj (d i) * d i = 1 := by simpa using hh
  rw [conj_eq] at hd
  simpa only [map_mul, map_one, curry_star] using congrArg curry hd

private lemma single_norm {u : T} (h : tStar u * u = 1) :
    ∃ a p, u = x a * L p ∧ sStar p * p = 1 := by
  obtain ⟨a, p, rfl, _⟩ := unit_single (mul_comm (tStar u) u ▸ h)
  rw [tStar_single, single_mul_single, neg_add_cancel] at h
  refine ⟨a, p, ?_, ?_⟩
  · simp only [x, L_apply, single_mul_single, add_zero, one_mul]
  · have hh := congrArg (fun v : T => v.coeff 0) h
    simpa [-LaurentPolynomial.single_eq_C_mul_T] using hh

private lemma unitaryY_diagonal {p q : S} (hp : sStar p * p = 1) (hq : sStar q * q = 1) :
    IsUnitaryY (diagonal ![p, q]) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adj, Matrix.mul_diagonal, one_apply, hp, hq]

private def swap : Mat S := !![0, 1; 1, 0]

private lemma unitaryY_swap : IsUnitaryY swap := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, swap, Matrix.mul_apply, Fin.sum_univ_two, one_apply]

private lemma curry_const (z : ℂ) : curry (algebraMap ℂ R z) = L (C z) :=
  curryRingEquiv_single 0 0 z

private lemma unitaryY_const (U : Mat ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    IsUnitaryY (C.mapMatrix U) := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU
  have h := congrArg C.mapMatrix hU
  change adj (C.mapMatrix U) * C.mapMatrix U = 1
  rw [map_mul, map_one] at h
  have he : adj (C.mapMatrix U) = C.mapMatrix (star U) := by
    apply Matrix.ext
    intro i j
    change sStar (C (U j i)) = C (star (U j i))
    simp only [C_apply, sStar_single, neg_zero]
  rwa [he]

private lemma diagonal_shape₁ (a b : ℤ) (p q : S) :
    diagonal ![x a * L p, x b * L q] =
      shift b (delay (a - b) * liftM (diagonal ![p, q])) := by
  have hx : x b * x (a - b) = x a := by rw [x_mul]; congr 1; omega
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [delay, shift, Matrix.diagonal_mul, smul_eq_mul, ← mul_assoc, hx]

private lemma diagonal_shape₂ (a b : ℤ) (p q : S) :
    diagonal ![x a * L p, x b * L q] =
      shift a (liftM swap * delay (b - a) * liftM (swap * diagonal ![p, q])) := by
  have hx : x a * x (b - a) = x b := by rw [x_mul]; congr 1; omega
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [delay, shift, swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      smul_eq_mul, ← mul_assoc, hx]

private lemma factor_shape {M : Mat R} (h : IsDiagonalParaunitary M ∨ IsConstantUnitary M) :
    ∃ (s k : ℤ) (U V : Mat S), 0 ≤ k ∧ IsUnitaryY U ∧ IsUnitaryY V ∧
      curryM M = shift s (liftM U * delay k * liftM V) := by
  rcases h with ⟨d, rfl, hd⟩ | ⟨U, hU, rfl⟩
  · obtain ⟨a, p, hp, hpn⟩ := single_norm (diag_entry_unit hd 0)
    obtain ⟨b, q, hq, hqn⟩ := single_norm (diag_entry_unit hd 1)
    have he : curryM (diagonal d) = diagonal ![x a * L p, x b * L q] := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hp, hq]
    rw [he]
    have hG := unitaryY_diagonal hpn hqn
    by_cases hab : b ≤ a
    · refine ⟨b, a - b, 1, diagonal ![p, q], by omega, unitaryY_one, hG, ?_⟩
      simpa only [map_one, one_mul] using diagonal_shape₁ a b p q
    · exact ⟨a, b - a, swap, swap * diagonal ![p, q], by omega,
        unitaryY_swap, unitaryY_mul unitaryY_swap hG, diagonal_shape₂ a b p q⟩
  · refine ⟨0, 0, C.mapMatrix U, 1, le_rfl, unitaryY_const U hU, unitaryY_one, ?_⟩
    rw [shift_zero, delay_zero, map_one, mul_one, mul_one]
    apply Matrix.ext
    intro i j
    exact curry_const (U i j)

private lemma product_shape (l : List (Mat R))
    (h : ∀ M ∈ l, IsDiagonalParaunitary M ∨ IsConstantUnitary M) :
    ∃ s B, Normal B ∧ curryM l.prod = shift s B := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨0, liftM 1, .base 1 unitaryY_one, ?_⟩
    simp
  | append_singleton l M ih =>
    obtain ⟨s, B, hB, he⟩ := ih (fun A hA => h A (by simp [hA]))
    obtain ⟨t, k, U, V, hk, hU, hV, hf⟩ := factor_shape (h M (by simp))
    rw [List.prod_append, List.prod_singleton, map_mul, he, hf, shift_mul, mul_shift,
      shift_shift, ← mul_assoc B, ← mul_assoc B]
    by_cases hz : k = 0
    · subst k
      rw [delay_zero, mul_one]
      exact ⟨s + t, B * liftM U * liftM V, (hB.mul_lift hU).mul_lift hV, rfl⟩
    · obtain ⟨u, D, hD, hEq⟩ := hB.append U hU k (by omega)
      rw [hEq, shift_mul, shift_shift]
      exact ⟨s + t + u, D * liftM V, hD.mul_lift hV, rfl⟩

private def y (i : ℤ) : S := single i 1

@[simp] private lemma sStar_y (i : ℤ) : sStar (y i) = y (-i) := by
  simp only [y, sStar_single, star_one]

private lemma y_inv : y 1 * y (-1) = 1 := by
  rw [y, y, single_mul_single, one_mul]
  change single 0 1 = _
  rfl

@[simp] private lemma sStar_C (z : ℂ) : sStar (C z) = C (star z) := by
  simp only [C_apply, sStar_single, neg_zero]

@[simp] private lemma tStar_L (u : S) : tStar (L u) = L (sStar u) := by
  simp only [L_apply, tStar_single, neg_zero]

private lemma half_fixed : star (1 / 2 : ℂ) = 1 / 2 := by
  change (starRingEnd ℂ) (1 / 2) = _
  rw [map_div₀, map_one, map_ofNat]

private lemma tenth_fixed : star (1 / 10 : ℂ) = 1 / 10 := by
  change (starRingEnd ℂ) (1 / 10) = _
  rw [map_div₀, map_one, map_ofNat]

private lemma half_twice : (2 : S) * C (1 / 2) = 1 := by
  rw [← map_ofNat C (n := 2), ← map_mul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, map_one]

private lemma tenth_ten : (10 : S) * C (1 / 10) = 1 := by
  rw [← map_ofNat C (n := 10), ← map_mul, show (10 : ℂ) * (1 / 10) = 1 by norm_num, map_one]

/-- A scalar spectral factor for the positive Laurent polynomial
`15 + 2(Y + Y⁻¹)`. -/
private lemma spectral : ∃ w : S, w * sStar w = 15 + 2 * (y 1 + y (-1)) := by
  let a : ℝ := (Real.sqrt 19 + Real.sqrt 11) / 2
  let b : ℝ := (Real.sqrt 19 - Real.sqrt 11) / 2
  have h19 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19)
  have h11 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  have hab₁ : a ^ 2 + b ^ 2 = 15 := by
    dsimp [a, b]
    linear_combination (h19 + h11) / 2
  have hab₂ : a * b = 2 := by
    dsimp [a, b]
    linear_combination (h19 - h11) / 4
  let K := C.comp Complex.ofRealHom
  have eq₁ : K a ^ 2 + K b ^ 2 = 15 := by
    simpa only [map_add, map_pow, map_ofNat] using congrArg K hab₁
  have eq₂ : K a * K b = 2 := by
    simpa only [map_mul, map_ofNat] using congrArg K hab₂
  have hreal (z : ℝ) : sStar (K z) = K z := by
    change sStar (C (z : ℂ)) = C (z : ℂ)
    rw [sStar_C, Complex.star_def, Complex.conj_ofReal]
  refine ⟨K a + K b * y 1, ?_⟩
  rw [map_add, map_mul, hreal, hreal, sStar_y]
  linear_combination eq₁ + (y 1 + y (-1)) * eq₂ + (K b)^2 * y_inv

private def f : S := C (1 / 10) * (y 1 + 2) * (y (-1) + 2)

private def r (w : S) : S :=
  C (1 / 10) ^ 2 * (y 1 + 2) ^ 2 * (y 1 - 2) * w

private lemma f_fixed : sStar f = f := by
  simp only [f, map_mul, map_add, map_ofNat, sStar_C, sStar_y, tenth_fixed, neg_neg]
  ring

private lemma r_norm {w : S} (hw : w * sStar w = 15 + 2 * (y 1 + y (-1))) :
    r w * sStar (r w) = f ^ 2 * (1 - f ^ 2) := by
  have hm : 1 - f = C (1 / 10) * (y 1 - 2) * (y (-1) - 2) := by
    unfold f
    linear_combination -tenth_ten - 2 * C (1 / 10) * y_inv
  have hp : 1 + f = C (1 / 10) * (w * sStar w) := by
    rw [hw]
    unfold f
    linear_combination -tenth_ten + C (1 / 10) * y_inv
  have he : 1 - f ^ 2 = (1 - f) * (1 + f) := by ring
  rw [he, hm, hp]
  simp only [r, f, map_mul, map_sub, map_pow, map_ofNat, map_add, sStar_C, sStar_y,
    tenth_fixed]
  ring

private def three (a b c : S) : T := single (-1) a + single 0 b + single 1 c

private lemma three_add (a b c d e g : S) :
    three a b c + three d e g = three (a+d) (b+e) (c+g) := by
  unfold three
  simp only [AddMonoidAlgebra.single_add]
  abel

private lemma L_mul_three (u a b c : S) :
    L u * three a b c = three (u*a) (u*b) (u*c) := by
  simp only [L_apply, three, mul_add, single_mul_single, zero_add]

private lemma three_star (a b c : S) :
    tStar (three a b c) = three (sStar c) (sStar b) (sStar a) := by
  unfold three
  simp only [map_add, tStar_single, neg_neg, neg_zero]
  abel

private lemma three_neg (a b c : S) : -three a b c = three (-a) (-b) (-c) := by
  simp only [three, AddMonoidAlgebra.single_neg, neg_add_rev]
  abel

private lemma three_cf_first (a b c : S) : (three a b c).coeff (-1) = a := by
  norm_num [-LaurentPolynomial.single_eq_C_mul_T, three, coeff_add, coeff_single, Finsupp.single_apply]

private lemma three_cf_below (a b c : S) {k : ℤ} (hk : k < -1) :
    (three a b c).coeff k = 0 := by
  simp [-LaurentPolynomial.single_eq_C_mul_T, three, coeff_add, coeff_single,
    show k ≠ -1 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega]

private def pX : T := three (C (1 / 2)) (-1) (C (1 / 2))
private def qX : T := three (-C (1 / 2)) 0 (C (1 / 2))

private lemma pX_fixed : tStar pX = pX := by
  rw [pX, three_star]
  simp only [sStar_C, half_fixed, map_neg, map_one]

private lemma qX_neg : tStar qX = -qX := by
  rw [qX, three_star, three_neg]
  simp only [sStar_C, half_fixed, map_neg, map_zero, neg_neg, neg_zero]

private lemma qX_sq : qX ^ 2 = pX ^ 2 + 2 * pX := by
  let h := L (C (1 / 2))
  have hh : (2 : T) * h = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg L half_twice
  have prod : x 1 * x (-1) = 1 := by rw [x_mul]; rfl
  have mulX (i : ℤ) : h * x i = single i (C (1 / 2)) := by
    simp only [h, x, L_apply, single_mul_single, zero_add, mul_one]
  have ep : pX = h * (x 1 + x (-1) - 2) := by
    rw [mul_sub, mul_add, mulX, mulX, mul_comm h 2, hh]
    change single (-1) (C (1 / 2)) + single 0 (-1) + single 1 (C (1 / 2)) = _
    rw [AddMonoidAlgebra.single_neg]
    change (single (-1) (C (1 / 2)) : T) + -1 + single 1 (C (1 / 2)) = _
    abel
  have eq : qX = h * (x 1 - x (-1)) := by
    rw [mul_sub, mulX, mulX]
    simp only [qX, three, AddMonoidAlgebra.single_neg, AddMonoidAlgebra.single_zero, add_zero, sub_eq_add_neg]
    abel
  rw [ep, eq]
  linear_combination -4 * h^2 * prod + 2*h * (x 1 + x (-1) - 2) * hh

private def aX : T := 1 + L f * qX + L (f ^ 2) * pX
private def bX (w : S) : T := -L (r w) * pX

private def counter (w : S) : Mat T := !![aX, bX w; -tStar (bX w), tStar aX]

private lemma tStar_involutive (u : T) : tStar (tStar u) = u := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single i c => simp only [tStar_single, sStar_involutive, neg_neg]

private lemma aX_star : tStar aX = 1 - L f * qX + L (f ^ 2) * pX := by
  simp only [aX, map_add, map_one, map_mul, map_pow, tStar_L, f_fixed, pX_fixed, qX_neg,
    sub_eq_add_neg]
  ring

private lemma bX_star (w : S) : tStar (bX w) = -L (sStar (r w)) * pX := by
  simp only [bX, map_mul, map_neg, tStar_L, pX_fixed]

private lemma two_by_two_unitary {A : Type*} [CommRing A] (s : A →+* A)
    (hs : ∀ a, s (s a) = a) (a b : A) (hn : s a * a + s b * b = 1) :
    let M : Mat A := !![a, b; -s b, s a]
    (M.map s)ᵀ * M = 1 := by
  dsimp only
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, one_apply, hs]
  · rwa [mul_comm b]
  · ring
  · ring
  · rwa [mul_comm a, add_comm]

private lemma counter_unitary {w : S} (hw : w * sStar w = 15 + 2 * (y 1 + y (-1))) :
    (Matrix.map (counter w) tStar)ᵀ * counter w = 1 := by
  have hr : L (r w) * L (sStar (r w)) = (L f)^2 * (1 - (L f)^2) := by
    simpa only [map_mul, map_pow, map_sub, map_one] using congrArg L (r_norm hw)
  have hnorm : tStar aX * aX + tStar (bX w) * bX w = 1 := by
    rw [aX_star, bX_star]
    simp only [aX, bX, map_pow]
    linear_combination - (L f)^2 * qX_sq + pX^2 * hr
  exact two_by_two_unitary tStar tStar_involutive aX (bX w) hnorm

private lemma aX_three :
    aX = three ((f ^ 2 - f) * C (1 / 2)) (1 - f ^ 2) ((f ^ 2 + f) * C (1 / 2)) := by
  have he : three 0 1 0 = 1 := by simp [three, ← AddMonoidAlgebra.one_def]
  rw [aX, ← he, pX, qX, L_mul_three, L_mul_three, three_add, three_add]
  congr 1 <;> ring

private lemma bX_three (w : S) :
    bX w = three (-r w * C (1 / 2)) (r w) (-r w * C (1 / 2)) := by
  rw [bX, ← map_neg, pX, L_mul_three]
  congr 1
  ring

private lemma counter_below (w : S) {k : ℤ} (hk : k < -1) :
    cf (counter w) k = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cf, counter, aX_three, bX_three, three_star, three_neg, three_cf_below _ _ _ hk]

private lemma counter_low (w : S) :
    cf (counter w) (-1) = !![(f ^ 2 - f) * C (1 / 2), -r w * C (1 / 2);
      sStar (r w) * C (1 / 2), (f ^ 2 + f) * C (1 / 2)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-LaurentPolynomial.single_eq_C_mul_T, cf, counter, aX_three, bX_three,
      three_star, three_neg, three_cf_first, f_fixed]

private def ev (z : ℂˣ) : S →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) z

@[simp] private lemma ev_single (z : ℂˣ) (i : ℤ) (c : ℂ) :
    ev z (single i c) = c * (↑(z ^ i) : ℂ) := by
  rw [LaurentPolynomial.single_eq_C_mul_T]
  simp [ev]

@[simp] private lemma ev_C (z : ℂˣ) (c : ℂ) : ev z (C c) = c :=
  LaurentPolynomial.eval₂_C ..

/-- At reciprocal real points, the Laurent involution exchanges the two
evaluations and conjugates their values. -/
private lemma ev_star (z : ℂˣ) (hz : star z = z) (u : S) :
    ev z (sStar u) = star (ev z⁻¹ u) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv, star_add]
  | single i c =>
    simp only [sStar_single, ev_single, star_mul, ← Units.coe_star, star_zpow, star_inv, hz]
    rw [_root_.inv_zpow, _root_.zpow_neg, mul_comm]

private def z : ℂˣ where
  val := -2
  inv := -(1 / 2)
  val_inv := by norm_num
  inv_val := by norm_num

@[simp] private lemma z_val : (↑z : ℂ) = -2 := rfl
@[simp] private lemma z_inv_val : (↑z⁻¹ : ℂ) = -(1 / 2) := rfl

private lemma z_real : star z = z := by
  apply Units.ext
  change star (-2 : ℂ) = -2
  norm_num

private abbrev ev₀ : S →+* ℂ := ev z⁻¹
private abbrev ev₁ : S →+* ℂ := ev z

private lemma ev_points :
    ev₀ (y 1) = -(1 / 2) ∧ ev₀ (y (-1)) = -2 ∧
      ev₁ (y 1) = -2 ∧ ev₁ (y (-1)) = -(1 / 2) := by
  simp only [y, ev_single, one_mul, zpow_one, _root_.zpow_neg_one, inv_inv, z_val, z_inv_val,
    and_self]

private lemma ev₀_star (u : S) : ev₀ (sStar u) = star (ev₁ u) := by
  have hz : star z⁻¹ = z⁻¹ := by rw [star_inv, z_real]
  simpa only [inv_inv] using ev_star z⁻¹ hz u

private lemma ev₁_star (u : S) : ev₁ (sStar u) = star (ev₀ u) :=
  ev_star z z_real u

private lemma f_at_points : ev₀ f = 0 ∧ ev₁ f = 0 := by
  obtain ⟨h0, hi0, h1, hi1⟩ := ev_points
  constructor <;> norm_num [f, map_mul, map_add, map_ofNat, h0, hi0, h1, hi1]

private lemma r_at_points {w : S} (hw : w * sStar w = 15 + 2 * (y 1 + y (-1))) :
    ev₀ (r w) ≠ 0 ∧ ev₁ (r w) = 0 := by
  obtain ⟨h0, hi0, h1, hi1⟩ := ev_points
  have he := congrArg ev₀ hw
  change ev₀ (w * sStar w) = ev₀ (15 + 2 * (y 1 + y (-1))) at he
  have hnorm : ev₀ w * ev₀ (sStar w) = 10 := by
    rw [map_mul, map_add, map_mul, map_add, h0, hi0, map_ofNat, map_ofNat] at he
    linear_combination he
  have hw0 : ev₀ w ≠ 0 := by
    intro hz
    simp [hz] at hnorm
  constructor
  · simp only [r, map_mul, map_pow, map_add, map_sub, h0, ev_C, map_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
      (by norm_num)) hw0
  · norm_num [r, map_mul, map_pow, map_add, map_sub, map_ofNat, h1]

private lemma low_at_points {w : S} (hw : w * sStar w = 15 + 2 * (y 1 + y (-1))) :
    ∃ b c : ℂ, b ≠ 0 ∧ c ≠ 0 ∧
      (cf (counter w) (-1)).map ev₀ = !![0,b;0,0] ∧
      (cf (counter w) (-1)).map ev₁ = !![0,0;c,0] := by
  obtain ⟨hr₀, hr₁⟩ := r_at_points hw
  obtain ⟨hf₀, hf₁⟩ := f_at_points
  have hn : ev₁ (sStar (r w)) ≠ 0 := by rwa [ev₁_star, star_ne_zero]
  have hz : ev₀ (sStar (r w)) = 0 := by rw [ev₀_star, hr₁, star_zero]
  refine ⟨-ev₀ (r w) * (1 / 2), ev₁ (sStar (r w)) * (1 / 2), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (neg_ne_zero.mpr hr₀) (by norm_num)
  · exact mul_ne_zero hn (by norm_num)
  · rw [counter_low]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [-LaurentPolynomial.single_eq_C_mul_T, map_mul, map_add, map_sub, map_pow, hf₀, hz]
  · rw [counter_low]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [-LaurentPolynomial.single_eq_C_mul_T, map_mul, map_add, map_sub, map_pow, hf₁, hr₁]

private lemma counter_not_normalized {w : S}
    (hw : w * sStar w = 15 + 2 * (y 1 + y (-1))) {s : ℤ} {B : Mat T}
    (hB : Normal B) (he : counter w = shift s B) : False := by
  let W := cf (counter w) (-1)
  obtain ⟨b, c, hb, hc, h₀, h₁⟩ := low_at_points hw
  change W.map ev₀ = _ at h₀
  change W.map ev₁ = _ at h₁
  have hW : W ≠ 0 := by
    intro hz
    rw [hz] at h₀
    apply hb
    have hh := congrArg (fun M : Mat ℂ => M 0 1) h₀
    simpa using hh.symm
  have hs : s = -1 := by
    rcases lt_trichotomy s (-1) with hl | hh | hg
    · have h := counter_below w hl
      rw [he, cf_shift, sub_self] at h
      exact (hB.zero_ne h).elim
    · exact hh
    · apply (hW _).elim
      change cf (counter w) (-1) = 0
      rw [he, cf_shift]
      exact hB.no_neg (by omega)
  have heW : W = cf B 0 := by
    change cf (counter w) (-1) = cf B 0
    rw [he, cf_shift, hs, sub_self]
  rcases hB.constant_or_kernel with ⟨U, hU, hUeq⟩ | ⟨v, hker, hv⟩
  · have h := hU.right_inv
    rw [← hUeq, ← heW] at h
    have h' := congrArg (fun M : Mat S => ev₀.mapMatrix M) h
    change ev₀.mapMatrix (W * adj W) = ev₀.mapMatrix 1 at h'
    rw [map_mul, map_one] at h'
    change W.map ev₀ * (adj W).map ev₀ = 1 at h'
    rw [h₀] at h'
    have hh := congrArg (fun M : Mat ℂ => M 1 1) h'
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hh
  · rw [← heW] at hker
    have hget (g : S →+* ℂ) (i : Fin 2) :
        (W.map g) i 0 * g (v 0) + (W.map g) i 1 * g (v 1) = 0 := by
      have hh := congrArg (fun q : Fin 2 → S => g (q i)) hker
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hh
    have hzero₀ := hget ev₀ 0
    have hzero₁ := hget ev₁ 1
    rw [h₀] at hzero₀
    rw [h₁] at hzero₁
    have hv₁ : ev₀ (v 1) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hb
      simpa using hzero₀
    have hv₀ : ev₁ (v 0) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hc
      simpa using hzero₁
    have hh := congrArg ev₀ hv
    change ev₀ (sStar (v 0) * v 0 + sStar (v 1) * v 1) = ev₀ 1 at hh
    simp [map_add, map_mul, ev₀_star (v 0), hv₀, hv₁] at hh

private lemma paraunitary_counter {w : S}
    (hw : w * sStar w = 15 + 2 * (y 1 + y (-1))) :
    IsParaunitary (curryM.symm (counter w)) := by
  let A := curryM.symm (counter w)
  change (A.map conj)ᵀ * A = 1
  apply curryM.injective
  rw [map_mul, map_one]
  have h : curryM (A.map conj)ᵀ = ((curryM A).map tStar)ᵀ := by
    apply Matrix.ext
    intro i j
    change curry (conj (A j i)) = tStar (curry (A j i))
    rw [conj_eq, curry_star]
  rw [h, show curryM A = counter w from curryM.apply_symm_apply _]
  exact counter_unitary hw

theorem no_decomposition : ¬ (type_of% @OMA.S_mo_25118.main) := by
  intro h
  obtain ⟨w, hw⟩ := spectral
  obtain ⟨l, hl, he⟩ := h 2 (curryM.symm (counter w)) (paraunitary_counter hw)
  obtain ⟨s, B, hB, hEq⟩ := product_shape l hl
  apply counter_not_normalized hw hB
  rw [← hEq, ← he, RingEquiv.apply_symm_apply]

end

end OMA.Mo25118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25118.main) := OMA.Mo25118.no_decomposition
