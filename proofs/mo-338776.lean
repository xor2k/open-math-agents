import OMAStatements.S_mo_338776
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace OMA.Mo338776

open OMA.S_mo_338776 Matrix
open scoped BigOperators

private abbrev Sq (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

variable {F I : Type*} [Field F] {n : ℕ}

private lemma sum_range (m : ℕ) (f : ℕ → F) :
    finSum m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Finset.sum_range_succ]

private lemma sum_fin (f : Fin n → F) : finSumFin f = ∑ i, f i := by
  let g (i : ℕ) := if h : i < n then f ⟨i, h⟩ else 0
  calc
    finSumFin f = ∑ i ∈ Finset.range n, g i := sum_range n g
    _ = ∑ i : Fin n, g i := (Fin.sum_univ_eq_sum_range g n).symm
    _ = ∑ i, f i := Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]

private def asMatrix (A : Mat F n) : Sq F n := A

private def asMat (A : Sq F n) : Mat F n := A

private lemma matrix_mul (A B : Mat F n) :
    asMatrix (matMul A B) = asMatrix A * asMatrix B := by
  ext i j
  exact sum_fin (fun k => A i k * B k j)

private lemma matrix_id : asMatrix (matId : Mat F n) = 1 := by
  ext i j
  exact Matrix.one_apply.symm

private lemma matrix_smul (c : F) (A : Mat F n) :
    asMatrix (matSmul c A) = c • asMatrix A := rfl

private lemma matrix_vec (A : Mat F n) (v : Vec F n) :
    matVecMul A v = asMatrix A *ᵥ v := by
  funext i
  exact sum_fin _

omit [Field F] in
private lemma matrix_eq {A B : Mat F n} : asMatrix A = asMatrix B ↔ A = B := Iff.rfl

private lemma mult_iff (A B : Mat F n) (c : F) :
    (matMul A B = matSmul c (matMul B A)) ↔
      asMatrix A * asMatrix B = c • (asMatrix B * asMatrix A) := by
  rw [← matrix_eq, matrix_mul, matrix_smul, matrix_mul]

private lemma inv_iff (A : Mat F n) :
    IsInvertible A ↔ ∃ B : Sq F n, asMatrix A * B = 1 ∧ B * asMatrix A = 1 := by
  constructor
  · rintro ⟨B, h, k⟩
    refine ⟨asMatrix B, ?_, ?_⟩
    · simpa only [matrix_mul, matrix_id] using matrix_eq.mpr h
    · simpa only [matrix_mul, matrix_id] using matrix_eq.mpr k
  · rintro ⟨B, h, k⟩
    refine ⟨asMat B, matrix_eq.mp ?_, matrix_eq.mp ?_⟩
    · rw [matrix_mul, matrix_id]
      exact h
    · rw [matrix_mul, matrix_id]
      exact k

private def adj (H : HermitianField F) (A : Sq F n) : Sq F n := fun i j => H.conj (A j i)

private lemma unitary_iff (H : HermitianField F) (U : Mat F n) :
    IsUnitary H U ↔
      adj H (asMatrix U) * asMatrix U = 1 ∧ asMatrix U * adj H (asMatrix U) = 1 := by
  unfold IsUnitary
  rw [← matrix_eq, ← matrix_eq, matrix_mul, matrix_mul, matrix_id]
  rfl

private def conjHom (H : HermitianField F) : F →+* F where
  toFun := H.conj
  map_zero' := H.conj_zero
  map_one' := H.conj_one
  map_add' := H.conj_add
  map_mul' := H.conj_mul

private lemma adj_mul (H : HermitianField F) (A B : Sq F n) :
    adj H (A * B) = adj H B * adj H A := by
  ext i j
  change conjHom H (∑ k, A j k * B k i) =
    ∑ k, conjHom H (B k i) * conjHom H (A j k)
  simp only [map_sum, map_mul, mul_comm]

private lemma adj_smul (H : HermitianField F) (c : F) (A : Sq F n) :
    adj H (c • A) = H.conj c • adj H A := by
  ext i j
  exact H.conj_mul _ _

private lemma adj_adj (H : HermitianField F) (A : Sq F n) : adj H (adj H A) = A := by
  ext i j
  exact H.conj_conj _

private lemma adj_one (H : HermitianField F) : adj H (1 : Sq F n) = 1 := by
  ext i j
  change H.conj ((1 : Sq F n) j i) = (1 : Sq F n) i j
  simp [Matrix.one_apply, eq_comm, apply_ite H.conj, H.conj_zero, H.conj_one]

private lemma schur {H : HermitianField F} {ρ : UnitaryRep H I n}
    (he : HasEigenvalue F n) (hr : IsIrreducible ρ) (M : Sq F n)
    (hc : ∀ γ, M * asMatrix (ρ.rep γ) = asMatrix (ρ.rep γ) * M) :
    ∃ c : F, M = c • (1 : Sq F n) := by
  obtain ⟨c, v, ⟨i, hi⟩, hv⟩ := he (asMat M)
  let W : Vec F n → Prop := fun w => M *ᵥ w = c • w
  have hw : IsInvariantSubspace ρ W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change M *ᵥ 0 = c • 0
      simp
    · intro u w hu hw
      change M *ᵥ u = c • u at hu
      change M *ᵥ w = c • w at hw
      change M *ᵥ (u + w) = c • (u + w)
      rw [Matrix.mulVec_add, hu, hw, smul_add]
    · intro d w hw
      change M *ᵥ w = c • w at hw
      change M *ᵥ (d • w) = c • (d • w)
      rw [Matrix.mulVec_smul, hw, smul_comm d c]
    · intro γ w hw
      change M *ᵥ w = c • w at hw
      change M *ᵥ matVecMul (ρ.rep γ) w = c • matVecMul (ρ.rep γ) w
      rw [matrix_vec, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  rw [matrix_vec] at hv
  rcases hr W hw with hz | hall
  · exact (hi (hz v hv i)).elim
  · refine ⟨c, ?_⟩
    ext a b
    have e : M *ᵥ Pi.single b (1 : F) = c • Pi.single b (1 : F) := hall _
    have h := congrFun e a
    rw [Matrix.mulVec_single_one] at h
    simpa [Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul] using h

private lemma multiplier_norm (H : HermitianField F) (hn : 1 ≤ n) {c : F}
    (hp : c ^ n = 1) : H.conj c * c = 1 := by
  let d := H.conj c * c
  have hp' : d ^ n = 1 := by
    have hh : conjHom H c ^ n = 1 := by
      simpa only [map_pow, map_one] using congrArg (conjHom H) hp
    change (conjHom H c * c) ^ n = 1
    rw [mul_pow, hp, hh, mul_one]
  by_contra hd
  have h := mul_geom_sum d n
  rw [hp', sub_self] at h
  have hs := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hd)
  have hz : finSum n (fun i => H.conj (c ^ i) * c ^ i) = 0 := by
    rw [sum_range]
    simpa only [show ∀ i : ℕ, H.conj (c ^ i) * c ^ i = d ^ i from fun i => by
      change conjHom H (c ^ i) * c ^ i = d ^ i
      rw [map_pow, mul_pow]
      rfl] using hs
  have h0 := H.sum_norm_sq_eq_zero n (fun i => c ^ i) hz 0 hn
  simp at h0

private lemma gram_comm (H : HermitianField F) {A U : Sq F n} {c : F}
    (hU : adj H U * U = 1) (hV : U * adj H U = 1)
    (h : A * U = c • (U * A)) (hc : H.conj c * c = 1) :
    (adj H A * A) * U = U * (adj H A * A) := by
  have e : adj H U * ((adj H A * A) * U) = adj H A * A := by
    calc
      _ = adj H (A * U) * (A * U) := by rw [adj_mul]; simp only [mul_assoc]
      _ = adj H (c • (U * A)) * (c • (U * A)) := by rw [h]
      _ = adj H A * A := by
        rw [adj_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul, adj_mul]
        rw [mul_assoc (adj H A), ← mul_assoc (adj H U) U A, hU, one_mul]
  have e' := congrArg (fun T => U * T) e
  simpa only [← mul_assoc U (adj H U), hV, one_mul] using e'

private lemma nonzero_of_right [Nonempty (Fin n)] {A B : Sq F n} (h : A * B = 1) :
    A ≠ 0 := by
  rintro rfl
  simp at h

private lemma unitary_part {H : HermitianField F} {ρ : UnitaryRep H I n}
    (hn : 1 ≤ n) (he : HasEigenvalue F n) (hr : IsIrreducible ρ)
    (A : Mat F n) (hA : IsProjCentralizer ρ A) :
    IsUnitaryProj H A ∧
      ∀ γ c, matMul A (ρ.rep γ) = matSmul c (matMul (ρ.rep γ) A) →
        H.conj c * c = 1 := by
  obtain ⟨B, hAB, hBA⟩ := (inv_iff A).mp hA.1
  let V := asMatrix A
  let U (γ : I) := asMatrix (ρ.rep γ)
  have hu (γ : I) := (unitary_iff H _).mp (ρ.unitary γ)
  have hm (γ : I) (c : F) (h : V * U γ = c • (U γ * V)) :
      H.conj c * c = 1 := by
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul_comm V (U γ), Matrix.det_smul, Fintype.card_fin] at hd
    have hi : (U γ * V) * (B * adj H (U γ)) = 1 := by
      rw [mul_assoc, ← mul_assoc V B, show V * B = 1 from hAB, one_mul, (hu γ).2]
    have hpow : c ^ n = 1 :=
      mul_right_cancel₀ (Matrix.det_ne_zero_of_right_inverse hi) (hd.symm.trans (one_mul _).symm)
    exact multiplier_norm H hn hpow
  obtain ⟨c, hc⟩ := schur he hr (adj H V * V) fun γ => by
    obtain ⟨d, hd⟩ := hA.2 γ
    have h := (mult_iff A (ρ.rep γ) d).mp hd
    exact gram_comm H (hu γ).1 (hu γ).2 h (hm γ d h)
  refine ⟨⟨c, ?_, ?_, ?_⟩, fun γ d hd => hm γ d ((mult_iff A _ d).mp hd)⟩
  · have e : (adj H V * V) * (B * adj H B) = 1 := by
      rw [mul_assoc, ← mul_assoc V B, show V * B = 1 from hAB, one_mul, ← adj_mul,
        show B * V = 1 from hBA, adj_one]
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    intro h0
    exact nonzero_of_right e (by simpa only [h0, zero_smul] using hc)
  · have h := congrArg (adj H) hc
    rw [adj_mul, adj_adj, adj_smul, adj_one, hc] at h
    have hv := congrArg (fun M : Sq F n => M ⟨0, hn⟩ ⟨0, hn⟩) h.symm
    simpa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] using hv
  · apply matrix_eq.mp
    rw [matrix_mul, matrix_smul, matrix_id]
    exact hc

private lemma twist_mul {A B U : Sq F n} {c d : F}
    (hA : A * U = c • (U * A)) (hB : B * U = d • (U * B)) :
    (A * B) * U = (d * c) • (U * (A * B)) := by
  rw [mul_assoc, hB, mul_smul_comm, ← mul_assoc A U B, hA, smul_mul_assoc,
    smul_smul, mul_assoc]

private lemma mult_unique {A U : Sq F n} {c d : F}
    (h : U * A ≠ 0) (hc : A * U = c • (U * A)) (hd : A * U = d • (U * A)) :
    c = d := by
  have e : (c - d) • (U * A) = 0 := by rw [sub_smul, ← hc, ← hd, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right h)

private lemma same_twist {H : HermitianField F} {ρ : UnitaryRep H I n}
    [Nonempty (Fin n)] (he : HasEigenvalue F n) (hr : IsIrreducible ρ)
    {A B : Mat F n} (hA : IsProjCentralizer ρ A) (hB : IsProjCentralizer ρ B)
    (hs : ∀ γ c, matMul A (ρ.rep γ) = matSmul c (matMul (ρ.rep γ) A) →
      matMul B (ρ.rep γ) = matSmul c (matMul (ρ.rep γ) B)) : ProjEq A B := by
  obtain ⟨P, hAP, hPA⟩ := (inv_iff A).mp hA.1
  obtain ⟨Q, hBQ, _⟩ := (inv_iff B).mp hB.1
  obtain ⟨s, hs'⟩ := schur he hr (asMatrix B * P) fun γ => by
    let U := asMatrix (ρ.rep γ)
    obtain ⟨c, hc'⟩ := hA.2 γ
    have hAc : asMatrix A * U = c • (U * asMatrix A) := (mult_iff A _ c).mp hc'
    have hBc : asMatrix B * U = c • (U * asMatrix B) := (mult_iff B _ c).mp (hs γ c hc')
    change (asMatrix B * P) * U = U * (asMatrix B * P)
    have hU : U * adj H U = 1 := ((unitary_iff H _).mp (ρ.unitary γ)).2
    have hc : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hAc
      exact nonzero_of_right (B := adj H U * P)
        (show (asMatrix A * U) * (adj H U * P) = 1 by
          rw [mul_assoc, ← mul_assoc U, hU, one_mul, hAP]) hAc
    have hP : U * P = c • (P * U) := by
      have e := congrArg (fun T => P * T * P) hAc
      simpa only [← mul_assoc P (asMatrix A) U, hPA, one_mul, mul_smul_comm, smul_mul_assoc,
        mul_assoc P, mul_assoc U, hAP, mul_one] using e
    apply smul_right_injective (M := Sq F n) hc
    calc
      c • ((asMatrix B * P) * U) = asMatrix B * (U * P) := by
        rw [mul_assoc, hP, mul_smul_comm]
      _ = c • (U * (asMatrix B * P)) := by rw [← mul_assoc, hBc, smul_mul_assoc, mul_assoc]
  have hmat : asMatrix B = s • asMatrix A := by
    calc
      _ = (asMatrix B * P) * asMatrix A := by rw [mul_assoc, hPA, mul_one]
      _ = _ := by rw [hs', smul_mul_assoc, one_mul]
  refine ⟨s, ?_, matrix_eq.mp (hmat.trans (matrix_smul s A).symm)⟩
  intro h0
  exact nonzero_of_right hBQ (by simpa only [h0, zero_smul] using hmat)

private lemma right_ne {H : HermitianField F} [Nonempty (Fin n)]
    {U A : Mat F n} (hu : IsUnitary H U) (ha : IsInvertible A) :
    asMatrix U * asMatrix A ≠ 0 := by
  obtain ⟨P, hp, _⟩ := (inv_iff A).mp ha
  have hU := ((unitary_iff H U).mp hu).2
  apply nonzero_of_right (B := P * adj H (asMatrix U))
  rw [mul_assoc, ← mul_assoc (asMatrix A), hp, one_mul, hU]

private lemma prod_twist {H : HermitianField F} {ρ : UnitaryRep H I n}
    {A B : Mat F n} (ha : IsProjCentralizer ρ A) (hb : IsProjCentralizer ρ B) :
    IsProjCentralizer ρ (matMul A B) := by
  refine ⟨(inv_iff _).mpr ?_, fun γ => ?_⟩
  · obtain ⟨P, hp, hp'⟩ := (inv_iff A).mp ha.1
    obtain ⟨Q, hq, hq'⟩ := (inv_iff B).mp hb.1
    rw [matrix_mul]
    refine ⟨Q * P, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc (asMatrix B) Q, hq, one_mul, hp]
    · rw [mul_assoc, ← mul_assoc P (asMatrix A), hp', one_mul, hq']
  · obtain ⟨c, hc⟩ := ha.2 γ
    obtain ⟨d, hd⟩ := hb.2 γ
    refine ⟨d * c, (mult_iff _ _ _).mpr ?_⟩
    rw [matrix_mul]
    exact twist_mul ((mult_iff _ _ _).mp hc) ((mult_iff _ _ _).mp hd)

private lemma abelian {H : HermitianField F} {ρ : UnitaryRep H I n}
    [Nonempty (Fin n)] (he : HasEigenvalue F n) (hr : IsIrreducible ρ)
    {A B : Mat F n} (ha : IsProjCentralizer ρ A) (hb : IsProjCentralizer ρ B) :
    ProjEq (matMul A B) (matMul B A) := by
  have hab := prod_twist ha hb
  refine same_twist he hr hab (prod_twist hb ha) fun γ x hx => ?_
  obtain ⟨c, hc⟩ := ha.2 γ
  obtain ⟨d, hd⟩ := hb.2 γ
  have h1 := (mult_iff _ _ _).mp hc
  have h2 := (mult_iff _ _ _).mp hd
  have hx' := (mult_iff _ _ _).mp hx
  have hne := right_ne (ρ.unitary γ) hab.1
  rw [matrix_mul] at hx' hne
  have e := mult_unique hne hx' (twist_mul h1 h2)
  apply (mult_iff _ _ _).mpr
  rw [matrix_mul, e, mul_comm d c]
  exact twist_mul h2 h1

private def complexHermitian : HermitianField ℂ where
  conj := starRingEnd ℂ
  conj_zero := map_zero _
  conj_one := map_one _
  conj_add := map_add _
  conj_neg := map_neg _
  conj_mul := map_mul _
  conj_conj := star_star
  sum_norm_sq_eq_zero m f hs i hi := by
    have e (k : ℕ) :
        (finSum k (fun j => (starRingEnd ℂ) (f j) * f j)).re =
          ∑ j ∈ Finset.range k, Complex.normSq (f j) := by
      induction k with
      | zero => simp [finSum]
      | succ k ih =>
        rw [finSum, Complex.add_re, ih, Finset.sum_range_succ,
          ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    have hz : (∑ j ∈ Finset.range m, Complex.normSq (f j)) = 0 := by
      rw [← e, hs, Complex.zero_re]
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (f j))).mp
        hz i (Finset.mem_range.mpr hi))

private def X : Sq ℂ 2 := !![0, 1; 1, 0]
private def Z : Sq ℂ 2 := !![1, 0; 0, -1]
private def J : Sq ℂ 2 := !![0, 1; -1, 0]
private def D : Sq ℂ 2 := !![1, 0; 0, Complex.I]
private noncomputable def R : Sq ℂ 2 := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]

private lemma X_unitary : IsUnitary complexHermitian (asMat X) := by
  apply (unitary_iff _ _).mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [X, asMatrix, asMat, adj, complexHermitian, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

private lemma Z_unitary : IsUnitary complexHermitian (asMat Z) := by
  apply (unitary_iff _ _).mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Z, asMatrix, asMat, adj, complexHermitian, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

private lemma J_unitary : IsUnitary complexHermitian (asMat J) := by
  apply (unitary_iff _ _).mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [J, asMatrix, asMat, adj, complexHermitian, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

private lemma D_unitary : IsUnitary complexHermitian (asMat D) := by
  apply (unitary_iff _ _).mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [D, asMatrix, asMat, adj, complexHermitian, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.I_mul_I]

private lemma R_unitary : IsUnitary complexHermitian (asMat R) := by
  apply (unitary_iff _ _).mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [R, asMatrix, asMat, adj, complexHermitian, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, map_ofNat]

private lemma X_vec (v : Vec ℂ 2) : matVecMul (asMat X) v = ![v 1, v 0] := by
  rw [matrix_vec]
  funext i
  fin_cases i <;>
    simp [X, asMatrix, asMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma Z_vec (v : Vec ℂ 2) : matVecMul (asMat Z) v = ![v 0, -v 1] := by
  rw [matrix_vec]
  funext i
  fin_cases i <;>
    simp [Z, asMatrix, asMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma irr_XZ {ρ : UnitaryRep complexHermitian I 2} {x z : I}
    (hx : ρ.rep x = asMat X) (hz : ρ.rep z = asMat Z) : IsIrreducible ρ := by
  intro W ⟨_, ha, hs, hρ⟩
  by_cases he : ∃ v, W v ∧ v 0 ≠ 0
  · right
    obtain ⟨v, hv, h0⟩ := he
    have hvz := hρ z v hv
    rw [hz, Z_vec] at hvz
    have hsum := hs ((2 * v 0)⁻¹) _ (ha _ _ hv hvz)
    have hvec : (fun i : Fin 2 => (2 * v 0)⁻¹ * (v i + ![v 0, -v 1] i)) =
        (![1, 0] : Vec ℂ 2) := by
      funext i
      fin_cases i
      · change (2 * v 0)⁻¹ * (v 0 + v 0) = 1
        rw [← two_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) h0)]
      · change (2 * v 0)⁻¹ * (v 1 + -v 1) = 0
        simp
    rw [hvec] at hsum
    have he1 := hρ x _ hsum
    rw [hx, X_vec] at he1
    have he1' : W ![0, 1] := he1
    intro w
    have hw := ha _ _ (hs (w 0) _ hsum) (hs (w 1) _ he1')
    have ew : (fun i : Fin 2 => w 0 * ![1, 0] i + w 1 * ![0, 1] i) = w := by
      funext i
      fin_cases i <;> simp
    rwa [ew] at hw
  · left
    intro v hv i
    have e0 : v 0 = 0 := by by_contra h; exact he ⟨v, hv, h⟩
    have e1 : v 1 = 0 := by
      by_contra h
      have hw := hρ x v hv
      rw [hx, X_vec] at hw
      exact he ⟨_, hw, h⟩
    fin_cases i
    · exact e0
    · exact e1

private lemma inv_of_unitary {H : HermitianField F} {A : Mat F n} (h : IsUnitary H A) :
    IsInvertible A := ⟨matConjTranspose H A, h.2, h.1⟩

private lemma casesTwo (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private lemma casesFour (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private lemma example_four :
    ∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 2) 2),
      IsIrreducible ρ ∧
      ∃ M : Fin 4 → Mat F 2,
        (∀ k : Fin 4, IsUnitary H (M k) ∧ IsProjCentralizer ρ (M k)) ∧
        ∀ j k : Fin 4, j ≠ k → ¬ ProjEq (M j) (M k) := by
  let ρ : UnitaryRep complexHermitian (Fin 2) 2 :=
    { rep := ![asMat X, asMat Z]
      unitary := fun i => by
        fin_cases i
        · exact X_unitary
        · exact Z_unitary }
  let M : Fin 4 → Mat ℂ 2 := ![asMat (1 : Sq ℂ 2), asMat X, asMat Z, asMat J]
  have hu (k : Fin 4) : IsUnitary complexHermitian (M k) := by
    fin_cases k
    · apply (unitary_iff _ _).mpr
      change adj complexHermitian (1 : Sq ℂ 2) * 1 = 1 ∧
        1 * adj complexHermitian (1 : Sq ℂ 2) = 1
      simp [adj_one]
    · exact X_unitary
    · exact Z_unitary
    · exact J_unitary
  have m0 : M 0 = asMat (1 : Sq ℂ 2) := rfl
  have m1 : M 1 = asMat X := rfl
  have m2 : M 2 = asMat Z := rfl
  have m3 : M 3 = asMat J := rfl
  refine ⟨ℂ, inferInstance, complexHermitian, ρ, irr_XZ (x := 0) (z := 1) rfl rfl, M, ?_, ?_⟩
  · intro k
    refine ⟨hu k, inv_of_unitary (hu k), fun γ => ?_⟩
    let χ (k : Fin 4) (γ : Fin 2) : ℂ :=
      if γ.val = 0 then
        if k.val ≤ 1 then 1 else -1
      else
        if k.val = 0 ∨ k.val = 2 then 1 else -1
    have u0 : ρ.rep 0 = asMat X := rfl
    have u1 : ρ.rep 1 = asMat Z := rfl
    refine ⟨χ k γ, (mult_iff _ _ _).mpr ?_⟩
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]
    rcases casesFour k with rfl | rfl | rfl | rfl <;>
      rcases casesTwo γ with rfl | rfl <;>
      rcases casesTwo i with rfl | rfl <;>
      rcases casesTwo j with rfl | rfl <;>
      norm_num [χ, m0, m1, m2, m3, u0, u1, X, Z, J, asMatrix, asMat, Matrix.one_apply,
        Fin.val_ofNat] <;> decide
  · intro a b hab ⟨c, _, h⟩
    have e (i j k l : Fin 2) : M b i j * M a k l = M b k l * M a i j := by
      rw [h]
      simp only [matSmul]
      ring
    have distinguish (a b : Fin 4) :
        a = b ∨
          M b 0 0 * M a 1 1 ≠ M b 1 1 * M a 0 0 ∨
          M b 0 1 * M a 1 0 ≠ M b 1 0 * M a 0 1 ∨
          M b 0 0 * M a 0 1 ≠ M b 0 1 * M a 0 0 := by
      rcases casesFour a with rfl | rfl | rfl | rfl <;>
        rcases casesFour b with rfl | rfl | rfl | rfl <;>
        norm_num [m0, m1, m2, m3, asMat, X, Z, J, Matrix.one_apply]
    rcases distinguish a b with h' | h' | h' | h'
    · exact hab h'
    · exact h' (e 0 0 1 1)
    · exact h' (e 0 1 1 0)
    · exact h' (e 0 0 0 1)

private lemma comm_of_trace {A B U : Sq F n} {c : F}
    (hAB : A * B = 1) (hBA : B * A = 1) (ht : Matrix.trace U ≠ 0)
    (h : A * U = c • (U * A)) : A * U = U * A := by
  have e : U = c • ((B * U) * A) := by
    calc
      U = B * (A * U) := by rw [← mul_assoc, hBA, one_mul]
      _ = _ := by rw [h, mul_smul_comm, mul_assoc]
  have et := congrArg Matrix.trace e
  rw [Matrix.trace_smul, Matrix.trace_mul_comm (B * U) A, ← mul_assoc A B, hAB,
    one_mul, smul_eq_mul] at et
  have hc : c = 1 := mul_right_cancel₀ ht (et.symm.trans (one_mul _).symm)
  simpa only [hc, one_smul] using h

private lemma D_trace : Matrix.trace D ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  norm_num [D, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re] at e

private lemma R_trace : Matrix.trace R ≠ 0 := by
  norm_num [R, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma example_scalar :
    ∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 4) 2),
      IsIrreducible ρ ∧ ∀ A : Mat F 2, IsProjCentralizer ρ A → IsScalarMat A := by
  let ρ : UnitaryRep complexHermitian (Fin 4) 2 :=
    { rep := ![asMat X, asMat Z, asMat D, asMat R]
      unitary := fun i => by
        fin_cases i
        · exact X_unitary
        · exact Z_unitary
        · exact D_unitary
        · exact R_unitary }
  refine ⟨ℂ, inferInstance, complexHermitian, ρ, irr_XZ (x := 0) (z := 1) rfl rfl, ?_⟩
  intro A hA
  let V := asMatrix A
  obtain ⟨B, hAB, hBA⟩ := (inv_iff A).mp hA.1
  obtain ⟨c, hc⟩ := hA.2 2
  obtain ⟨d, hd⟩ := hA.2 3
  have hD : V * D = D * V :=
    comm_of_trace hAB hBA D_trace ((mult_iff _ _ _).mp hc)
  have hR : V * R = R * V :=
    comm_of_trace hAB hBA R_trace ((mult_iff _ _ _).mp hd)
  have h01 := congrArg (fun M : Sq ℂ 2 => M 0 1) hD
  have h10 := congrArg (fun M : Sq ℂ 2 => M 1 0) hD
  norm_num [D, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hI : Complex.I - 1 ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    norm_num [Complex.sub_re] at e
  have e01 : V 0 1 = 0 := (mul_eq_zero.mp
    (show V 0 1 * (Complex.I - 1) = 0 by linear_combination h01)).resolve_right hI
  have e10 : V 1 0 = 0 := (mul_eq_zero.mp
    (show V 1 0 * (Complex.I - 1) = 0 by linear_combination -h10)).resolve_right hI
  have h := congrArg (fun M : Sq ℂ 2 => M 0 1) hR
  norm_num [R, Matrix.mul_apply, Fin.sum_univ_two, e01] at h
  have e11 : V 1 1 = V 0 0 := by linear_combination -(5 / 4 : ℂ) * h
  have hm : V = V 0 0 • (1 : Sq ℂ 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, smul_eq_mul, e01, e10, e11]
  refine ⟨V 0 0, ?_, matrix_eq.mp ?_⟩
  · intro he
    exact nonzero_of_right hAB (by simpa only [he, zero_smul] using hm)
  · rw [matrix_smul, matrix_id]
    exact hm

end OMA.Mo338776

theorem OMA.solution : type_of% @OMA.S_mo_338776.main := by
  open OMA.Mo338776 in
  refine ⟨?_, ?_, example_four, example_scalar⟩
  · intro F I _ H n hn he ρ hr A hA
    exact unitary_part hn he hr A hA
  · intro F I _ H n hn he ρ hr
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro A hA γ c d hc hd
      exact mult_unique (right_ne (ρ.unitary γ) hA) ((mult_iff _ _ _).mp hc)
        ((mult_iff _ _ _).mp hd)
    · intro A B hA hB hs
      exact same_twist he hr hA hB hs
    · intro A B hA hB
      exact abelian he hr hA hB
