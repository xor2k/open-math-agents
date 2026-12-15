import OMAStatements.S_mo_104397
import Mathlib

open OMA.S_mo_104397 Finset Polynomial
namespace LocalProof
variable {R : Type} [CommRing R]

lemma factor [IsDomain R] {n : ℕ} (hn : 0 < n) {z : R}
    (hz : IsPrimitiveRoot z n) (a : R) :
    ∏ j ∈ range n, (1 - z ^ j * a) = 1 - a ^ n := by
  have hr := hz.nthRoots_eq (α := a) (a := a ^ n) rfl
  change (X ^ n - C (a ^ n)).roots = _ at hr
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub_C (a ^ n) hn.ne') (by rw [hr, natDegree_X_pow_sub_C]; simp)
  rw [hr, Multiset.map_map] at h
  have e := congrArg (eval (1 : R)) h
  simpa [eval_multiset_prod, Multiset.map_map, Function.comp_def, Finset.prod, Finset.range] using e

lemma sums (n : ℕ) (u : ℕ → R) : finSum n u = ∑ i ∈ range n, u i := by
  induction n <;> simp_all [finSum, sum_range_succ]

lemma cmul (p q : R[X]) : (p * q).coeff = fpsMul p.coeff q.coeff := by
  funext k
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fpsMul, sums]

lemma ceuler (a : R) {n : ℕ} (hn : 0 < n) :
    (1 - C a * X ^ n).coeff = eulerPoly a n := by
  funext k
  by_cases hk : k = 0
  · simp [hk, Ne.symm hn.ne', eulerPoly]
  · simp [coeff_one, hk, eulerPoly, eq_comm]
    split <;> simp

lemma base [NoZeroDivisors R] (f : ℕ) (z a : R)
    (h : IsPrimitiveRootOfUnity f z) :
    fpsFinProd f (fun j => eulerPoly (a * z ^ j) 1) = eulerPoly (a ^ f) f := by
  nontriviality R
  let _ : IsDomain R := NoZeroDivisors.to_isDomain R
  have hz := IsPrimitiveRoot.mk_of_lt z h.1 h.2.1 h.2.2
  have e := factor h.1 (hz.map_of_injective (f := C) C_injective) (C a * X)
  have aux (n : ℕ) :
      (∏ j ∈ range n, (1 - C z ^ j * (C a * X))).coeff =
      fpsFinProd n (fun j => eulerPoly (a * z ^ j) 1) := by
    induction n with
    | zero =>
      funext k
      cases k <;> simp [fpsFinProd, fpsOne, coeff_one]
    | succ n ih =>
      rw [prod_range_succ, cmul, ih, fpsFinProd]
      congr 1
      rw [← ceuler _ (by decide : 0 < 1), pow_one, map_mul, map_pow]
      ring_nf
  rw [← aux, e, mul_pow, ← map_pow, ceuler _ h.1]

abbrev grp {G : Type} (d : AbGroupData G) : CommGroup G :=
  letI : Mul G := ⟨d.mul⟩
  letI : Inv G := ⟨d.inv⟩
  letI : One G := ⟨d.one⟩
  { Group.ofLeftAxioms d.mul_assoc d.one_mul d.mul_left_inv with
    mul_comm := d.mul_comm }

lemma ap {G : Type} (d : AbGroupData G) (x : G) (n : ℕ) :
    letI := grp d
    abPow d x n = x ^ n := by
  let _ := grp d
  induction n with
  | zero => rfl
  | succ n ih => rw [abPow, ih, pow_succ]; rfl

abbrev hom {G H : Type} {d : AbGroupData G} {e : AbGroupData H} (u : AbHom d e) :
    letI := grp d
    letI := grp e
    G →* H :=
  letI := grp d
  letI := grp e
  MonoidHom.mk' u.toFun u.map_mul

set_option maxHeartbeats 1500000 in
lemma descend {A B U : Type} (D : CyclicNormData A B) (d : AbGroupData U)
    (hd : IsDivisibleAt d D.n) (c : AbHom D.gA d)
    (hc : ∀ x, c.toFun (D.sigma x) = c.toFun x) :
    ∃ t : AbHom D.gB d, ∀ x, t.toFun (D.norm.toFun x) = c.toFun x := by
  let _ := grp D.gA
  let _ := grp D.gB
  let _ := grp d
  let N := hom D.norm
  let Cc := hom c
  obtain ⟨a, ha⟩ := D.hb0_pow
  rw [ap] at ha
  change N a = D.b0 ^ D.n at ha
  obtain ⟨v, hv⟩ := hd (Cc a)
  rw [ap] at hv
  have eqN (x y : A) (e : N x = N y) : Cc x = Cc y := by
    obtain ⟨z, hz⟩ := D.hTate (x * y⁻¹) (show N (x * y⁻¹) = 1 by simp [e])
    change x * y⁻¹ = z * (D.sigma z)⁻¹ at hz
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul, hz, map_mul, map_inv, show Cc (D.sigma z) = Cc z from hc z,
      mul_inv_cancel]
  have liftpow (k : ℕ) (x : A) (e : D.b0 ^ k = N x) : v ^ k = Cc x := by
    have hu := D.hcoset_inj (k % D.n) (Nat.mod_lt _ D.hn) (by
      refine ⟨x * (a ^ (k / D.n))⁻¹, ?_⟩
      rw [ap]
      change _ = N _
      rw [map_mul, map_inv, map_pow, ha, ← pow_mul, ← e, eq_mul_inv_iff_mul_eq, ← pow_add, Nat.mod_add_div])
    have hk : D.n * (k / D.n) = k := by have := Nat.div_add_mod k D.n; omega
    rw [← hk, pow_mul, hv, ← map_pow]
    apply eqN
    rw [map_pow, ha, ← pow_mul, hk, e]
  have rep (b : B) : ∃ r : ℕ, ∃ x : A, b = D.b0 ^ r * N x := by
    obtain ⟨r, _, x, e⟩ := D.hcoset b
    rw [ap] at e
    exact ⟨r, x, e⟩
  choose r x hx using rep
  let t (b : B) := v ^ r b * Cc (x b)
  have uniq (i j : ℕ) (y z : A) (hij : j ≤ i)
      (e : D.b0 ^ i * N y = D.b0 ^ j * N z) :
      v ^ i * Cc y = v ^ j * Cc z := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, mul_assoc] at e ⊢
    congr 1
    have H := liftpow k (z * y⁻¹) (by
      rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq]
      exact mul_left_cancel e)
    rw [H, map_mul, map_inv, inv_mul_cancel_right]
  have val (i : ℕ) (y : A) : t (D.b0 ^ i * N y) = v ^ i * Cc y := by
    let b := D.b0 ^ i * N y
    rcases le_total i (r b) with h | h
    · exact uniq _ _ _ _ h (hx b).symm
    · exact (uniq _ _ _ _ h (hx b)).symm
  refine ⟨⟨t, ?_⟩, ?_⟩
  · intro b b'
    change t (b * b') = t b * t b'
    conv_lhs => rw [hx b, hx b', mul_mul_mul_comm, ← pow_add, ← map_mul, val]
    rw [pow_add, map_mul, mul_mul_mul_comm]
  · intro y
    change t (N y) = Cc y
    simpa using val 0 y

lemma fsum {m : ℕ} (u : Fin m → R) :
    finSum m (fun i => if h : i < m then u ⟨i,h⟩ else 0) = ∑ i, u i := by
  rw [sums, ← Fin.sum_univ_eq_sum_range]
  simp

lemma fprod {m : ℕ} (w : Fin m → R) : cycleProd w = ∏ i, w i := by
  have aux (n : ℕ) (u : ℕ → R) : finProd n u = ∏ i ∈ range n, u i := by
    induction n <;> simp_all [finProd, prod_range_succ]
  rw [cycleProd, aux, ← Fin.prod_univ_eq_prod_range]
  simp

open Fin.NatCast

variable {f : ℕ} [NeZero f] (w : Fin f → R)

def weight (k : ℕ) (j : Fin f) := ∏ l ∈ range k, w (j + (Nat.cast l : Fin f))

lemma full (j : Fin f) : weight w f j = cycleProd w := by
  rw [weight, ← Fin.prod_univ_eq_prod_range, fprod]
  simpa using Equiv.prod_comp (Equiv.addLeft j) w

lemma rounds (q : ℕ) (j : Fin f) :
    weight w (f * q) j = cycleProd w ^ q := by
  induction q with
  | zero => simp [weight]
  | succ q ih =>
    rw [Nat.mul_succ, weight, prod_range_add]
    simp only [Nat.cast_add, ← add_assoc]
    rw [← weight, ← weight, ih, full, pow_succ]

lemma cycleEntry (i j : Fin f) :
    cycleMat w i j = if i = j + 1 then w j else 0 := by
  have E : (j + 1).val = (j.val + 1) % f := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp only [cycleMat, ← E, Fin.ext_iff]

lemma entry (k : ℕ) (i j : Fin f) :
    matPow (cycleMat w) k i j = if i = j + (Nat.cast k : Fin f) then weight w k j else 0 := by
  induction k generalizing j with
  | zero => simp [matPow, matOne, weight]
  | succ k ih =>
    rw [matPow, matMul, fsum (fun l : Fin f => matPow (cycleMat w) k i l * cycleMat w l j)]
    simp only [cycleEntry, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, ih]
    have E : weight w (k+1) j = weight w k (j+1) * w j := by
      rw [weight, prod_range_succ', weight]
      simp only [Nat.cast_succ, Nat.cast_zero, add_zero, add_assoc, add_comm (1 : Fin f)]
    rw [E, Nat.cast_succ, add_comm (Nat.cast k : Fin f), ← add_assoc, ite_mul, zero_mul]

lemma tr (k : ℕ) : matTrace (matPow (cycleMat w) k) =
    if f ∣ k then (f : R) * cycleProd w ^ (k / f) else 0 := by
  rw [matTrace, fsum (fun l : Fin f => matPow (cycleMat w) k l l)]
  by_cases h : f ∣ k
  · have H (j : Fin f) : weight w k j = cycleProd w ^ (k / f) := by
      simpa only [Nat.mul_div_cancel' h] using rounds w (k / f) j
    simp [entry, (Fin.natCast_eq_zero.mpr h : (Nat.cast k : Fin f) = 0), H, h, nsmul_eq_mul]
  · have E (j : Fin f) : j ≠ j + (Nat.cast k : Fin f) := by
      intro e
      exact h (Fin.natCast_eq_zero.mp (add_left_cancel (e.symm.trans (add_zero j).symm)))
    simp [entry, E, h]

omit [NeZero f] in
lemma convolution (a : R) (hf : 0 < f) (p : FPS R) (k : ℕ) :
    fpsMul (eulerPoly a f) p k = p k - if f ≤ k then a * p (k-f) else 0 := by
  have E (i : ℕ) : eulerPoly a f i =
      (if i = 0 then 1 else 0) - (if i = f then a else 0) := by
    by_cases h : i = 0
    · simp [eulerPoly, h, Ne.symm hf.ne']
    · simp [eulerPoly, h]; split <;> simp
  rw [fpsMul, sums]
  simp [E, sub_mul, sum_sub_distrib, ite_mul]

lemma deriv (hf : 0 < f) :
    fpsMul (eulerPoly (cycleProd w) f) (traceSeries (cycleMat w)) =
      negTDeriv (eulerPoly (cycleProd w) f) := by
  funext k
  rw [convolution _ hf]
  rcases lt_trichotomy k f with h | h | h
  · by_cases hk : k = 0
    · simp [hk, hf.ne', negTDeriv, traceSeries]
    have hn : ¬ f ∣ k := fun e => (Nat.le_of_dvd (by omega) e).not_gt h
    simp [traceSeries, tr, hn, h.not_ge, negTDeriv, eulerPoly, hk, h.ne]
  · subst k
    simp [traceSeries, tr, negTDeriv, eulerPoly, hf.ne', Nat.div_self hf]
  · obtain ⟨l, hl, rfl⟩ : ∃ l, 0 < l ∧ k = l + f := ⟨k-f, by omega, by omega⟩
    simp [traceSeries, tr, negTDeriv, eulerPoly, hl.ne', Nat.add_div_right _ hf, pow_succ]
    split <;> ring

lemma periodic {m : ℕ} (M : Fin m → Fin m → ℤ) {d : ℕ}
    (h : ∀ i j, matPow M d i j = matOne i j) (k : ℕ) :
    matPow M (d+k) = matPow M k := by
  induction k with
  | zero => exact funext fun i => funext (h i)
  | succ k ih => rw [← Nat.add_assoc, matPow, ih, matPow]

def period : S3Class → ℕ
  | .id => 1
  | .trans => 2
  | .cycle3 => 3

set_option maxHeartbeats 1000000 in
lemma cubic (g : S3Class) (k : ℕ) :
    matTrace (matPow (s3IndMat g) k) = 1 + matTrace (matPow (s3StdMat g) k) := by
  have hp : 0 < period g := by cases g <;> decide
  have hi : ∀ i j, matPow (s3IndMat g) (period g) i j = matOne i j := by
    cases g <;> decide
  have hs : ∀ i j, matPow (s3StdMat g) (period g) i j = matOne i j := by
    cases g <;> decide
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < period g
    · cases g <;> simp only [period] at h <;> interval_cases k <;> decide
    · have e := ih (k - period g) (by omega)
      rw [← periodic _ hi, ← periodic _ hs, Nat.add_sub_of_le (by omega : period g ≤ k)] at e
      exact e

lemma comm (p q : FPS R) : fpsMul p q = fpsMul q p := by
  funext k
  rw [fpsMul, fpsMul, sums, sums, ← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [show k + 1 - 1 - i = k - i by omega, show k - (k-i) = i by omega, mul_comm]

lemma cubicEuler (g : S3Class) :
    s3IndEuler g = fpsMul (eulerPoly (1 : Int) 1) (s3StdEuler g) := by
  cases g with
  | id => exact comm _ _
  | trans => rfl
  | cycle3 =>
    funext k
    rw [s3IndEuler, s3StdEuler, convolution _ (by decide : 0 < 1)]
    simp only [eulerPoly]
    split_ifs <;> omega

end LocalProof

open LocalProof Fin.NatCast

theorem OMA.solution : type_of% @OMA.S_mo_104397.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ f g z a h
    rw [base f z a h]
  · intro A B U D d hd
    refine ⟨descend D d hd, ?_⟩
    intro c t
    let _ := grp d
    exact ⟨fun h x => mul_inv_eq_one.mpr (h x), fun h x => mul_inv_eq_one.mp (h x)⟩
  · intro R _ f hf w
    let _ : NeZero f := ⟨hf.ne'⟩
    refine ⟨?_, fun k _ => LocalProof.tr w k, LocalProof.deriv w hf⟩
    intro i j
    simp [entry, full, (Fin.natCast_eq_zero.mpr (dvd_refl f) : (Nat.cast f : Fin f) = 0)]
  · exact fun g => ⟨cubic g, cubicEuler g⟩
