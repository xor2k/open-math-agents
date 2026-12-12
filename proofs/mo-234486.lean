import OMAStatements.S_mo_234486
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_234486.Proof

private lemma conj_mul {A : Type*} [Ring A] (U V : A) (hVU : V * U = 1) (X Y : A) :
    (U * X * V) * (U * Y * V) = U * (X * Y) * V := by
  calc
    (U * X * V) * (U * Y * V) = U * (X * (V * U) * Y) * V := by
      simp only [mul_assoc]
    _ = U * (X * Y) * V := by rw [hVU, mul_one]

private lemma conj_lie {A : Type*} [Ring A] (U V : A) (hUV : U * V = 1) (hVU : V * U = 1) :
    (∀ X Y : A, lieBr (U * X * V) (U * Y * V) = U * lieBr X Y * V) ∧
    Function.Bijective (fun X : A => U * X * V) := by
  refine ⟨?_, ?_⟩
  · intro X Y
    simp only [lieBr, conj_mul U V hVU, mul_sub, sub_mul]
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun Y => V * Y * U, ?_, ?_⟩
    · intro X
      calc
        V * (U * X * V) * U = (V * U) * X * (V * U) := by simp only [mul_assoc]
        _ = X := by rw [hVU, one_mul, mul_one]
    · intro Y
      calc
        U * (V * Y * U) * V = (U * V) * Y * (U * V) := by simp only [mul_assoc]
        _ = Y := by rw [hUV, one_mul, mul_one]

private lemma anti_lie {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (τ : A →+ A) (hmul : ∀ X Y : A, τ (X * Y) = τ Y * τ X) (h1 : τ 1 = 1)
    (hbij : Function.Bijective τ) :
    (∀ X Y : A, lieBr (-τ X) (-τ Y) = -τ (lieBr X Y)) ∧
    Function.Bijective (fun X : A => -τ X) ∧
    (Nontrivial A → -τ 1 ≠ (1 : A)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y
    simp only [lieBr, neg_mul_neg, map_sub, hmul, neg_sub]
  · exact (Function.Involutive.bijective neg_neg).comp hbij
  · intro _ h
    rw [h1] at h
    have h2 : (2 : K) • (1 : A) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h.symm
    have h0 : (1 : A) = 0 := by
      calc
        (1 : A) = (2 : K)⁻¹ • ((2 : K) • (1 : A)) := by
          rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
        _ = 0 := by rw [h2, smul_zero]
    exact one_ne_zero h0

private lemma twist_comp {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (lam₁ lam₂ : A →ₗ[K] K) (X : A) :
    centralTwist lam₁ (centralTwist lam₂ X) =
      centralTwist (lam₁ + lam₂ + lam₁ 1 • lam₂) X := by
  simp only [centralTwist, map_add, map_smul, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply, add_smul]
  rw [mul_comm (lam₂ X) (lam₁ 1)]
  abel

private lemma twist_lie {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (lam : A →ₗ[K] K) (hlam : ∀ X Y : A, lam (lieBr X Y) = 0) (hne : 1 + lam 1 ≠ 0) :
    (∀ X Y : A,
      lieBr (centralTwist lam X) (centralTwist lam Y) = centralTwist lam (lieBr X Y)) ∧
    (∀ X : A,
      centralTwist (-(1 + lam 1)⁻¹ • lam) (centralTwist lam X) = X ∧
      centralTwist lam (centralTwist (-(1 + lam 1)⁻¹ • lam) X) = X) ∧
    Function.Bijective (centralTwist lam) := by
  let inv : A →ₗ[K] K := -(1 + lam 1)⁻¹ • lam
  have hinvL : inv + lam + inv 1 • lam = 0 := by
    ext x
    simp only [inv, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    have hc : (1 + lam 1)⁻¹ * (1 + lam 1) = 1 := inv_mul_cancel₀ hne
    linear_combination -lam x * hc
  have hinvR : lam + inv + lam 1 • inv = 0 := by
    ext x
    simp only [inv, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    have hc : (1 + lam 1)⁻¹ * (1 + lam 1) = 1 := inv_mul_cancel₀ hne
    linear_combination -lam x * hc
  have hinv (X : A) : centralTwist inv (centralTwist lam X) = X ∧
      centralTwist lam (centralTwist inv X) = X := by
    constructor
    · rw [twist_comp, hinvL]
      simp [centralTwist]
    · rw [twist_comp, hinvR]
      simp [centralTwist]
  refine ⟨?_, hinv, Function.bijective_iff_has_inverse.mpr
    ⟨centralTwist inv, fun X => (hinv X).1, fun X => (hinv X).2⟩⟩
  intro X Y
  simp only [centralTwist, hlam, zero_smul, add_zero]
  simp only [lieBr, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_add, smul_smul]
  rw [mul_comm (lam X) (lam Y)]
  abel

private lemma twist_vanish {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (hsum : ∀ a : A, ∃ l : List (A × A), a = (l.map fun p => lieBr p.1 p.2).sum)
    (lam : A →ₗ[K] K) (hlam : ∀ X Y : A, lam (lieBr X Y) = 0) :
    lam = 0 ∧ ∀ X : A, centralTwist lam X = X := by
  have hzero : ∀ a : A, lam a = 0 := by
    intro a
    obtain ⟨l, rfl⟩ := hsum a
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, Function.comp_apply] at hx
    obtain ⟨p, _, rfl⟩ := hx
    exact hlam p.1 p.2
  have hlam0 : lam = 0 := LinearMap.ext hzero
  refine ⟨hlam0, fun X => ?_⟩
  simp [centralTwist, hlam0]

private lemma antiherm {A : Type*} [Ring A] (σ : A →+ A)
    (hmul : ∀ X Y : A, σ (X * Y) = σ Y * σ X) :
    (∀ X Y : A, σ X = -X → σ Y = -Y → σ (lieBr X Y) = -lieBr X Y) ∧
    (∀ U V X : A, σ U = V → σ V = U → σ X = -X → σ (U * X * V) = -(U * X * V)) := by
  refine ⟨?_, ?_⟩
  · intro X Y hX hY
    simp only [lieBr, map_sub, hmul, hX, hY, neg_mul_neg, neg_sub]
  · intro U V X hU hV hX
    rw [hmul, hV, hmul, hX, hU, neg_mul, mul_neg, mul_assoc]

private lemma trace_twist_lie {K : Type*} [Field K] (n : ℕ) (hn : 2 ≤ n)
    (c : K) (hc : 1 + (n : K) * c ≠ 0) :
    (∀ X Y : Matrix (Fin n) (Fin n) K,
      lieBr (traceTwist c X) (traceTwist c Y) = traceTwist c (lieBr X Y)) ∧
    Function.Bijective (traceTwist c (n := n)) ∧
    ((∀ X : Matrix (Fin n) (Fin n) K, traceTwist c X = X) ↔ c = 0) := by
  let lam : Matrix (Fin n) (Fin n) K →ₗ[K] K :=
    { toFun := fun X => c * X.trace
      map_add' := fun X Y => by simp [Matrix.trace_add, mul_add]
      map_smul' := fun r X => by simp [Matrix.trace_smul, smul_eq_mul]; ring }
  have hlam : ∀ X Y, lam (lieBr X Y) = 0 := by
    intro X Y
    simp only [lam, LinearMap.coe_mk, AddHom.coe_mk, lieBr, Matrix.trace_sub,
      Matrix.trace_mul_comm X Y, sub_self, mul_zero]
  have hne : 1 + lam 1 ≠ 0 := by
    simpa [lam, mul_comm c (n : K)] using hc
  have htw : (traceTwist c (n := n)) = centralTwist lam := rfl
  have ht := twist_lie lam hlam hne
  refine ⟨?_, ?_, ?_⟩
  · simpa only [htw] using ht.1
  · simpa only [htw] using ht.2.2
  · constructor
    · intro h
      let i : Fin n := ⟨0, by omega⟩
      have hzero : c • (1 : Matrix (Fin n) (Fin n) K) = 0 := by
        apply add_left_cancel (a := Matrix.single i i (1 : K))
        simpa only [traceTwist, Matrix.trace_single_eq_same, mul_one, add_zero] using
          h (Matrix.single i i (1 : K))
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) hzero
    · rintro rfl X
      simp [traceTwist]

private lemma trace_conj {K : Type*} [Field K] {n : ℕ}
    (U V X : Matrix (Fin n) (Fin n) K) (hVU : V * U = 1) :
    (U * X * V).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, hVU, one_mul]

private lemma transpose_two {K : Type*} [Field K] :
    ∃ U V : Matrix (Fin 2) (Fin 2) K,
      U * V = 1 ∧ V * U = 1 ∧
      ∀ X : Matrix (Fin 2) (Fin 2) K,
        -X.transpose = traceTwist (-1 : K) (U * X * V) := by
  let U : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]
  let V : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 0]
  have hUV : U * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hVU : V * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨U, V, hUV, hVU, ?_⟩
  intro X
  ext i j
  simp only [traceTwist, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.trace,
    Matrix.diag_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [U, V]

private lemma transpose_outer {K : Type*} [Field K] (n : ℕ) (hn : 3 ≤ n)
    (U V : Matrix (Fin n) (Fin n) K) (c : K)
    (_ : U * V = 1) (hVU : V * U = 1) :
    ¬ (∀ X : Matrix (Fin n) (Fin n) K, -X.transpose = traceTwist c (U * X * V)) := by
  intro h
  have htr (Z : Matrix (Fin n) (Fin n) K) (hZ : Z.trace = 0) :
      -Z.transpose = U * Z * V := by
    simpa [traceTwist, trace_conj U V Z hVU, hZ] using h Z
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hjk : j ≠ k := by simp [j, k, Fin.ext_iff]
  have hik : i ≠ k := by simp [i, k, Fin.ext_iff]
  let X : Matrix (Fin n) (Fin n) K := Matrix.single i j 1
  let Y : Matrix (Fin n) (Fin n) K := Matrix.single j k 1
  have hX : X.trace = 0 := Matrix.trace_single_eq_of_ne i j 1 hij
  have hY : Y.trace = 0 := Matrix.trace_single_eq_of_ne j k 1 hjk
  have hXY : X * Y = Matrix.single i k 1 := by
    simp only [X, Y, Matrix.single_mul_single_same, mul_one]
  have hYX : Y * X = 0 := by
    exact Matrix.single_mul_single_of_ne 1 j k i hik.symm 1
  have hXYtr : (X * Y).trace = 0 := by
    rw [hXY]
    exact Matrix.trace_single_eq_of_ne i k 1 hik
  have hcontra : -(X * Y).transpose = (Y * X).transpose := by
    calc
      -(X * Y).transpose = U * (X * Y) * V := htr _ hXYtr
      _ = (U * X * V) * (U * Y * V) := (conj_mul U V hVU X Y).symm
      _ = (-X.transpose) * (-Y.transpose) := by rw [htr X hX, htr Y hY]
      _ = X.transpose * Y.transpose := neg_mul_neg _ _
      _ = (Y * X).transpose := (Matrix.transpose_mul Y X).symm
  rw [hYX, hXY, Matrix.transpose_zero] at hcontra
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) K => M k i) hcontra
  simp only [Matrix.neg_apply, Matrix.transpose_apply, Matrix.single_apply_same,
    Matrix.zero_apply, neg_eq_zero] at hentry
  exact one_ne_zero hentry

end OMA.S_mo_234486.Proof

theorem OMA.solution : type_of% @OMA.S_mo_234486.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ _
    exact ⟨OMA.S_mo_234486.Proof.conj_lie,
      OMA.S_mo_234486.Proof.anti_lie (K := K),
      OMA.S_mo_234486.Proof.twist_lie,
      OMA.S_mo_234486.Proof.twist_comp,
      OMA.S_mo_234486.Proof.twist_vanish,
      OMA.S_mo_234486.Proof.antiherm⟩
  · intro K _ _ n hn
    exact ⟨OMA.S_mo_234486.Proof.trace_twist_lie n hn,
      OMA.S_mo_234486.Proof.transpose_two,
      OMA.S_mo_234486.Proof.transpose_outer n⟩
