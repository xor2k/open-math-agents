import OMAStatements.S_mo_69772
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

namespace OMA.Mo69772

open OMA.S_mo_69772 Polynomial

private def omittedSum {K : Type} [CommRing K] {N : ℕ} (f : Fin N → K) : K :=
  ∑ i, ∏ j ∈ Finset.univ.erase i, f j

private lemma repeated_zero {K : Type} [CommRing K] [IsDomain K]
    {N : ℕ} (f : Fin N → K) :
    (Finset.univ.prod f = 0 ∧ omittedSum f = 0) ↔
      ∃ i j, i ≠ j ∧ f i = 0 ∧ f j = 0 := by
  have single {i : Fin N} (hi : f i = 0) :
      omittedSum f = ∏ j ∈ Finset.univ.erase i, f j := by
    unfold omittedSum
    refine Finset.sum_eq_single i (fun k _ hki => ?_) (by simp)
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ _⟩) hi
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
    rw [single hi] at hd
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp hd
    exact ⟨i, j, (Finset.mem_erase.mp hj).1.symm, hi, hj0⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨Finset.prod_eq_zero (Finset.mem_univ i) hi, ?_⟩
    rw [single hi]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩) hj

private lemma singular_A {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {N : ℕ} (a : Fin N → K) :
    IsSingular_A a ↔ ∃ i j, i ≠ j ∧ a i = a j := by
  constructor
  · rintro ⟨x, y, z, hw, hd, hy, hz⟩
    have hy0 := (mul_eq_zero.mp hy).resolve_left h2
    have hz0 := (mul_eq_zero.mp hz).resolve_left h2
    have hp : (∏ i, (x - a i)) = 0 := by simpa [W_A, hy0, hz0] using hw
    obtain ⟨i, j, hij, hi, hj⟩ := (repeated_zero (fun i => x - a i)).mp ⟨hp, hd⟩
    exact ⟨i, j, hij, (sub_eq_zero.mp hi).symm.trans (sub_eq_zero.mp hj)⟩
  · rintro ⟨i, j, hij, h⟩
    obtain ⟨hp, hd⟩ := (repeated_zero (fun k => a i - a k)).mpr
      ⟨i, j, hij, sub_self _, sub_eq_zero.mpr h⟩
    exact ⟨a i, 0, 0, by simpa [W_A] using hp, hd, mul_zero _, mul_zero _⟩

private lemma singular_fund {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {N : ℕ} (a : Fin N → K) (m : K) :
    IsSingular_F_A_fund a m ↔ ∃ i, a i = m := by
  constructor
  · rintro ⟨x, y, z, t, hw, _, hy, hz, hx⟩
    have hy0 := (mul_eq_zero.mp hy).resolve_left h2
    have hz0 := (mul_eq_zero.mp hz).resolve_left h2
    have hxm : x = m := sub_eq_zero.mp hx
    have hp : (∏ i, (m - a i)) = 0 := by
      simpa [F_A_fund, W_A, hx, hxm, X_A_fund, hy0, hz0] using hw
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  · rintro ⟨i, hi⟩
    have hp : (∏ j, (m - a j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    exact ⟨m, 0, 0, -dW_A_dx₁ a m, by simp [F_A_fund, W_A, X_A_fund, hp],
      add_neg_cancel _, mul_zero _, mul_zero _, sub_self _⟩

private lemma mul_Q {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) :
    z * Q_D a z = (∏ i, (z + a i ^ 2)) - (Finset.univ.prod a) ^ 2 := by
  have hf : (Finset.univ : Finset (Fin N)).powerset.erase ∅ =
      Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty) := by
    ext s
    simp [Finset.nonempty_iff_ne_empty]
  have he : (∅ : Finset (Fin N)) ∈ (Finset.univ : Finset (Fin N)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [Finset.prod_add (fun _ : Fin N => z) (fun i => a i ^ 2),
    ← Finset.add_sum_erase _ _ he, hf, Q_D, Finset.mul_sum]
  simp only [Finset.prod_empty, Finset.sdiff_empty, one_mul, Finset.prod_pow,
    add_sub_cancel_left]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcard : s.card - 1 + 1 = s.card :=
    Nat.sub_add_cancel (Finset.mem_filter.mp hs).2.card_pos
  rw [← mul_assoc, ← pow_succ', hcard, Finset.prod_const, Finset.sdiff_eq_filter]

private noncomputable def qPoly {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) : K[X] :=
  Q_D (fun i => C (a i)) X

private noncomputable def factorPoly {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (i : Fin N) :
    K[X] := X + C (a i ^ 2)

private lemma X_mul_qPoly {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) :
    X * qPoly a = Finset.univ.prod (factorPoly a) - C ((Finset.univ.prod a) ^ 2) := by
  change X * Q_D (fun i => C (a i)) X =
    (∏ i, (X + C (a i ^ 2))) - C ((Finset.univ.prod a) ^ 2)
  simpa only [map_pow, map_prod] using (mul_Q (fun i => C (a i)) X)

private lemma eval_qPoly {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) :
    (qPoly a).eval z = Q_D a z := by
  simp only [qPoly, Q_D, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_prod, eval_C]

private lemma eval_dqPoly {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) :
    (derivative (qPoly a)).eval z = dQ_D_dz a z := by
  simp only [qPoly, Q_D, dQ_D_dz, ← map_pow, ← map_prod, derivative_sum, derivative_mul,
    derivative_X_pow, derivative_C, mul_zero, add_zero, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, Finset.prod_pow, Nat.sub_sub]

private lemma Q_add_deriv {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) :
    Q_D a z + z * dQ_D_dz a z = omittedSum (fun i => z + a i ^ 2) := by
  have h := congrArg (fun p : K[X] => (derivative p).eval z) (X_mul_qPoly a)
  simpa only [derivative_mul, derivative_prod_finset, map_sub, derivative_C, sub_zero,
    derivative_X, one_mul, factorPoly, map_add, add_zero, mul_one, eval_add, eval_mul,
    eval_X, eval_qPoly, eval_dqPoly, eval_finsetSum, eval_prod, eval_C, omittedSum] using h

private lemma W_perm {K : Type} [CommRing K] [IsDomain K] {N : ℕ} (a : Fin N → K)
    (σ : Equiv.Perm (Fin N)) (ε : Fin N → K) (he : ∀ i, ε i ^ 2 = 1)
    (hp : Finset.univ.prod ε = 1) (x y z : K) :
    W_D (fun i => ε i * a (σ i)) x y z = W_D a x y z := by
  let b : Fin N → K := fun i => ε i * a (σ i)
  have hprod : Finset.univ.prod b = Finset.univ.prod a := by
    simp only [b, Finset.prod_mul_distrib, hp, one_mul]
    exact Equiv.prod_comp σ a
  have hf : factorPoly b = factorPoly a ∘ σ := by
    funext i
    simp [factorPoly, b, mul_pow, he i]
  have hq : qPoly b = qPoly a := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    rw [X_mul_qPoly, X_mul_qPoly, hf, hprod]
    exact congrArg (fun p : K[X] => p - C ((Finset.univ.prod a) ^ 2))
      (Equiv.prod_comp σ (factorPoly a))
  have heval := congrArg (fun p : K[X] => p.eval z) hq
  simp only [eval_qPoly] at heval
  change W_D b x y z = W_D a x y z
  simp only [W_D, hprod, heval]

private lemma W_zero {K : Type} [CommRing K] [IsDomain K] {N : ℕ} (hN : 2 ≤ N)
    (x y z : K) :
    W_D (fun _ : Fin N => (0 : K)) x y z = x ^ 2 + y ^ 2 * z - z ^ (N - 1) := by
  let a : Fin N → K := fun _ => 0
  have hp : Finset.univ.prod a = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  have hq : qPoly a = X ^ (N - 1) := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    have hf : factorPoly a = fun _ => X := by
      funext i
      simp [factorPoly, a]
    have hn : N - 1 + 1 = N := by omega
    rw [X_mul_qPoly, hp, hf, ← pow_succ', hn]
    simp
  have heval := congrArg (fun p : K[X] => p.eval z) hq
  simp only [eval_qPoly, eval_pow, eval_X] at heval
  change W_D a x y z = _
  simp [W_D, hp, heval]

private lemma prod_two {N : ℕ} {M : Type*} [CommMonoid M] (a : Fin N → M)
    {i j : Fin N} (hij : i ≠ j) :
    Finset.univ.prod a = a i * (a j * ∏ k ∈ (Finset.univ.erase i).erase j, a k) := by
  rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
    Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private lemma dQ_at_zero {K : Type} [CommRing K] [IsDomain K] {N : ℕ} (a : Fin N → K)
    {i j : Fin N} (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0) :
    dQ_D_dz a 0 = (∏ k ∈ (Finset.univ.erase i).erase j, a k) ^ 2 := by
  have hp : Finset.univ.prod a = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hq : qPoly a = X * ∏ k ∈ (Finset.univ.erase i).erase j, factorPoly a k := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    rw [X_mul_qPoly, prod_two (factorPoly a) hij, hp]
    have hfi : factorPoly a i = X := by simp [factorPoly, hi]
    have hfj : factorPoly a j = X := by simp [factorPoly, hj]
    simp [hfi, hfj]
  have he := congrArg (fun p : K[X] => (derivative p).eval 0) hq
  simpa [derivative_mul, eval_dqPoly, eval_prod, factorPoly, Finset.prod_pow] using he

private lemma yz_eq {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {y z p : K} (h : 2 * y * z - 2 * p = 0) : y * z = p := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left h2
  rw [mul_sub, ← mul_assoc, h]

private lemma mul_W {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) {y z : K}
    (hyz : y * z = Finset.univ.prod a) :
    z * W_D a 0 y z = - (∏ i, (z + a i ^ 2)) := by
  calc
    z * W_D a 0 y z =
        (y * z) ^ 2 - z * Q_D a z - 2 * (y * z) * Finset.univ.prod a := by
          unfold W_D
          ring
    _ = _ := by rw [hyz, mul_Q]; ring

private lemma W_relation {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) {y z : K}
    (hyz : y * z = Finset.univ.prod a) :
    W_D a 0 y z = -(omittedSum (fun i => z + a i ^ 2) + z * (y ^ 2 - dQ_D_dz a z)) := by
  rw [← Q_add_deriv, W_D, ← hyz]
  ring

private lemma singular_D {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {N : ℕ} (a : Fin N → K) :
    IsSingular_D a ↔ ∃ i j, i ≠ j ∧ a i ^ 2 = a j ^ 2 := by
  constructor
  · rintro ⟨x, y, z, hw, hx, hy, hd⟩
    have h0 := (mul_eq_zero.mp hx).resolve_left h2
    subst x
    have hyz := yz_eq h2 hy
    have hp : (∏ i, (z + a i ^ 2)) = 0 := by
      have h := mul_W a hyz
      simpa [hw] using h.symm
    have hs : omittedSum (fun i => z + a i ^ 2) = 0 := by
      have h := W_relation a hyz
      simpa [hw, hd] using h.symm
    obtain ⟨i, j, hij, hi, hj⟩ := (repeated_zero (fun i => z + a i ^ 2)).mp ⟨hp, hs⟩
    exact ⟨i, j, hij, add_left_cancel (hi.trans hj.symm)⟩
  · rintro ⟨i, j, hij, hsq⟩
    let z : K := -(a i ^ 2)
    let p : K := ∏ k ∈ (Finset.univ.erase i).erase j, a k
    have hp : Finset.univ.prod a = a i * (a j * p) := prod_two a hij
    obtain ⟨y, hyz, hy2⟩ : ∃ y : K, y * z = Finset.univ.prod a ∧ y ^ 2 = p ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with h | h
      · exact ⟨-p, by rw [hp, h]; dsimp [z]; ring, by ring⟩
      · exact ⟨p, by rw [hp, h]; dsimp [z]; ring, rfl⟩
    obtain ⟨hprod, hs⟩ := (repeated_zero (fun k => z + a k ^ 2)).mpr
      ⟨i, j, hij, neg_add_cancel _, by simp [z, ← hsq]⟩
    have hrel := W_relation a hyz
    rw [hs, zero_add] at hrel
    have hd : y ^ 2 - dQ_D_dz a z = 0 := by
      by_cases hz : z = 0
      · have hai : a i = 0 := by simpa [z] using hz
        have hsq0 : a j ^ 2 = 0 := by rw [← hsq, hai]; simp
        have haj : a j = 0 := by simpa using hsq0
        rw [hz, dQ_at_zero a hij hai haj, hy2, sub_self]
      · have hw : W_D a 0 y z = 0 := by
          have h := mul_W a hyz
          rw [hprod, neg_zero] at h
          exact (mul_eq_zero.mp h).resolve_left hz
        rw [hw] at hrel
        exact (mul_eq_zero.mp (neg_eq_zero.mp hrel.symm)).resolve_left hz
    refine ⟨0, y, z, by simp [hrel, hd], mul_zero _, ?_, hd⟩
    rw [mul_assoc, hyz, sub_self]

private lemma singular_vec {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {N : ℕ} (a : Fin N → K) (m : K) (hm : ∃ m_inv : K, m * m_inv = 1) :
    IsSingular_F_D_vec a m ↔ ∃ i, a i = m ∨ a i = -m := by
  obtain ⟨m_inv, hm⟩ := hm
  constructor
  · rintro ⟨x, y, z, t, hw, hx, hy, _, hz⟩
    have h0 := (mul_eq_zero.mp hx).resolve_left h2
    subst x
    have hyz := yz_eq h2 hy
    have hw0 : W_D a 0 y z = 0 := by simpa [F_D_vec, hz] using hw
    have hp : (∏ i, (z + a i ^ 2)) = 0 := by simpa [hw0] using (mul_W a hyz).symm
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
    have he : z + m ^ 2 = 0 := hz
    exact ⟨i, sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel (hi.trans he.symm))⟩
  · rintro ⟨i, hi⟩
    let y : K := -(m_inv ^ 2 * Finset.univ.prod a)
    let z : K := -(m ^ 2)
    have hyz : y * z = Finset.univ.prod a := by
      calc
        y * z = (m * m_inv) ^ 2 * Finset.univ.prod a := by dsimp [y, z]; ring
        _ = _ := by simp [hm]
    have hz : z ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (fun h => by simp [h] at hm))
    have hX : X_D_vec m z = 0 := neg_add_cancel _
    have hs := sq_eq_sq_iff_eq_or_eq_neg.mpr hi
    have hp : (∏ k, (z + a k ^ 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, hs])
    have hw : W_D a 0 y z = 0 := by
      have h := mul_W a hyz
      rw [hp, neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hz
    refine ⟨0, y, z, -(y ^ 2 - dQ_D_dz a z), by simp [F_D_vec, hX, hw],
      mul_zero _, ?_, add_neg_cancel _, hX⟩
    rw [mul_assoc, hyz, sub_self]

end OMA.Mo69772

open OMA.S_mo_69772 OMA.Mo69772 in
theorem OMA.solution : type_of% @OMA.S_mo_69772.main := by
  intro K _ _ h2
  refine ⟨fun N a => ⟨?_, ?_, singular_A h2 a, singular_fund h2 a⟩, ?_⟩
  · intro σ x y z
    have h := Equiv.prod_comp σ (fun i => x - a i)
    simp only [W_A, Function.comp_apply] at *
    rw [h]
  · intro x y z
    simp [W_A]
  · intro N hN a
    exact ⟨W_perm a, W_zero hN, singular_D h2 a, singular_vec h2 a⟩
