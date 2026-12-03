import OMAStatements.S_mo_395170
import Mathlib

namespace OMA.P_mo_395170

open OMA.S_mo_395170

lemma pow_mem_A (p : ℕ) (a : FreeProd p) : a ^ p ∈ A p := by
  show toZp p (a ^ p) = 1
  rw [map_pow]
  generalize toZp p a = z
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow]

lemma link_comm (p : ℕ) (x y : LinkGroup p) : Commute (x ^ p) (y ^ p) := by
  induction x using QuotientGroup.induction_on with
  | H a =>
  induction y using QuotientGroup.induction_on with
  | H b =>
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow]
  have ha := pow_mem_A p a
  have hb := pow_mem_A p b
  generalize a ^ p = u at ha
  generalize b ^ p = v at hb
  show ((u : LinkGroup p) * v = v * u)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have h := Subgroup.commutator_mem_commutator (inv_mem hb) (inv_mem ha)
  convert h using 1
  rw [commutatorElement_def]; group

abbrev Mat (p : ℕ) : Type := Matrix (ZMod p) (ZMod p) ℤ

def Sm (p : ℕ) : Mat p := Matrix.of fun i j => if i = j + 1 then 1 else 0

def Sinv (p : ℕ) : Mat p := Matrix.of fun i j => if j = i + 1 then 1 else 0

section
variable (p : ℕ) [NeZero p]

lemma Sm_pow (k : ℕ) : Sm p ^ k = (Matrix.of fun i j : ZMod p => if i = j + (k : ZMod p) then (1 : ℤ) else 0 : Mat p) := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih]; ext i j
    simp [Matrix.mul_apply, Sm]
    rw [show j + 1 + (k : ZMod p) = j + ((k : ZMod p) + 1) by ring]

lemma Sm_Sinv : Sm p * Sinv p = 1 := by
  ext i j; simp [Matrix.mul_apply, Sm, Sinv, Matrix.one_apply]
  rw [Finset.sum_eq_single (j - 1)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; rw [h]; ring
  · simp

lemma Sinv_Sm : Sinv p * Sm p = 1 := by
  ext i j; simp [Matrix.mul_apply, Sm, Sinv, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

end

def Eu (p : ℕ) : Mat p := Matrix.single 0 1 1

section
variable (p : ℕ) [NeZero p] [Fact (1 < p)]

lemma E_sq : Eu p * Eu p = 0 := by
  unfold Eu
  rw [Matrix.single_mul_single_of_ne]; exact one_ne_zero

def Su : (Mat p)ˣ := ⟨Sm p, Sinv p, Sm_Sinv p, Sinv_Sm p⟩

def Tu : (Mat p)ˣ := ⟨1 + Eu p, 1 - Eu p,
  by simp only [mul_sub, add_mul, one_mul, mul_one, E_sq]; abel,
  by simp only [sub_mul, mul_add, one_mul, mul_one, E_sq]; abel⟩

lemma Su_pow : Su p ^ p = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  show Sm p ^ p = 1
  rw [Sm_pow]; ext i j; simp [Matrix.one_apply]

def f2 : Multiplicative (ZMod p) →* (Mat p)ˣ :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift p ⟨zmultiplesHom (Additive (Mat p)ˣ)
    (Additive.ofMul (Su p)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, Su_pow, ofMul_one]⟩)

lemma f2_gen : f2 p (Multiplicative.ofAdd 1) = Su p := by
  have h1 : (1 : ZMod p) = ((1 : ℤ) : ZMod p) := by simp
  simp only [f2, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
  rw [h1, ZMod.lift_coe]
  simp

def f1 : Multiplicative ℤ →* (Mat p)ˣ := zpowersHom _ (Tu p)

def psi : FreeProd p →* (Mat p)ˣ := Monoid.Coprod.lift (f1 p) (f2 p)

lemma T_pow (n : ℕ) : ((Tu p ^ n : (Mat p)ˣ) : Mat p) = 1 + (n : ℤ) • Eu p := by
  rw [Units.val_pow_eq_pow_val]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    show (1 + (n : ℤ) • Eu p) * (1 + Eu p) = _
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, E_sq, smul_zero]
    push_cast
    rw [add_smul, one_smul]; abel

lemma SE : Sm p * Eu p = Matrix.single 1 1 1 := by
  ext i j
  simp [Matrix.mul_apply, Sm, Eu, Matrix.single_apply]
  rw [Finset.sum_eq_single 0]
  · simp only [zero_add, true_and]
    simp only [@eq_comm _ (1 : ZMod p) i, @eq_comm _ (1 : ZMod p) j]
    by_cases h1 : j = 1 <;> by_cases h2 : i = 1 <;> simp [h1, h2]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma ES : Matrix.single 1 1 1 * Sinv p = Matrix.single 1 2 1 := by
  ext i j
  simp [Matrix.mul_apply, Sinv, Matrix.single_apply]
  rw [Finset.sum_eq_single 1]
  · simp only [one_add_one_eq_two, and_true]
    split_ifs <;> simp_all [eq_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma SES (c : ℤ) : Sm p * (1 + c • Eu p) * Sinv p = 1 + c • Matrix.single 1 2 1 := by
  rw [mul_add, mul_one, add_mul, Sm_Sinv, mul_smul_comm, smul_mul_assoc, SE, ES]

lemma entry_ne (c : ℤ) (hc : c ≠ 0) :
    (1 + c • Eu p) * (1 + c • Matrix.single 1 2 1) ≠
      (1 + c • Matrix.single 1 2 1) * (1 + c • Eu p) := by
  intro h
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h21 : (2 : ZMod p) ≠ 1 := by
    intro e; apply h10
    have : (2 : ZMod p) = 1 + 1 := by norm_num
    rw [this] at e
    simp at e
  have h := congrArg (fun M : Mat p => M 0 2) h
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, Eu,
    Matrix.single_mul_single_same, Matrix.add_apply, Matrix.smul_apply] at h
  simp [Matrix.mul_apply, h10, Ne.symm h21] at h
  exact hc h

theorem not_comm : ¬ ∀ x y : FreeProd p, Commute (x ^ p) (y ^ p) := by
  intro h
  have hc := (h (Monoid.Coprod.inl (Multiplicative.ofAdd 1))
    (Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (Multiplicative.ofAdd 1) *
      (Monoid.Coprod.inr (Multiplicative.ofAdd 1))⁻¹)).map (psi p)
  rw [conj_pow, map_pow, map_mul, map_mul, map_inv, map_pow] at hc
  simp only [psi, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr, f2_gen] at hc
  have hx : f1 p (Multiplicative.ofAdd 1) = Tu p := by simp [f1]
  rw [hx] at hc
  have hm := congrArg (fun u : (Mat p)ˣ => (u : Mat p)) hc.eq
  simp only [Units.val_mul, T_pow] at hm
  have hS : ((Su p : (Mat p)ˣ) : Mat p) = Sm p := rfl
  have hSi : (((Su p)⁻¹ : (Mat p)ˣ) : Mat p) = Sinv p := rfl
  rw [hS, hSi, SES] at hm
  exact entry_ne p (p : ℤ) (by have := (Fact.out : 1 < p); omega) hm

end

/-- For every `p ≥ 2` there is no isomorphism at all. -/
theorem no_iso (p : ℕ) (hp : 2 ≤ p) (e : LinkGroup p ≃* FreeProd p) : False := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  apply not_comm p
  intro x y
  have := (link_comm p (e.symm x) (e.symm y)).map e.toMonoidHom
  simpa [map_pow] using this

end OMA.P_mo_395170

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395170.main) := by
  intro h
  obtain ⟨e⟩ := h 2 le_rfl
  exact OMA.P_mo_395170.no_iso 2 le_rfl e
