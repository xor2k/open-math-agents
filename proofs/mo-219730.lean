import OMAStatements.S_mo_219730

/-!
Source: https://mathoverflow.net/questions/219730
Credit: @Kay0k1

Algebraic foundations of Grothendieck's p-curvature criterion for linear ODEs
over a field K of prime characteristic p:
1. Field of constants: a polynomial f in K[x] has derivative 0 iff all
   coefficients at indices not divisible by p vanish (so ker(d/dx) = K[x^p]).
2. Nilpotence of derivation: (d/dx)^p = 0 on K[x].
3. p-curvature linearity: for any first-order system Y' = A Y with
   A in Mat_n(K[x]) and connection conn(A)(v) = v' - A v, the p-th iterate
   conn(A)^[p] is strictly K[x]-linear (i.e., a matrix operator, the
   Grothendieck p-curvature Psi_p(A)).
4. Fundamental solution criterion (easy direction of Grothendieck-Katz):
   if Y' = A Y has n linearly independent polynomial solutions (det Y != 0),
   then the p-curvature vanishes identically: conn(A)^[p] w = 0 for all w.
-/

private lemma deriv_iter_coeff {K : Type} [CommSemiring K] (m : ℕ) (f : Polynomial K) (k : ℕ) :
    (Polynomial.derivative^[m] f).coeff k =
      ((k + m).descFactorial m : K) * f.coeff (k + m) := by
  induction m generalizing f k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih]
    rw [show k + 1 + m = k + (m + 1) by omega]
    rw [show (k + (m + 1)).descFactorial (m + 1) =
          (k + (m + 1) - m) * (k + (m + 1)).descFactorial m from
          Nat.descFactorial_succ _ _]
    rw [show k + (m + 1) - m = k + 1 by omega]
    push_cast
    ring

private lemma dvd_descFactorial_prime (p a : ℕ) (hp : p.Prime) :
    p ∣ (a + p).descFactorial p := by
  have h1 : (a + p).descFactorial p = Nat.choose (a + p) p * p.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [h1]
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos le_rfl) _

private lemma deriv_iter_prime_eq_zero {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (f : Polynomial K) : Polynomial.derivative^[p] f = 0 := by
  ext k
  rw [deriv_iter_coeff, Polynomial.coeff_zero]
  have hdvd : p ∣ (k + p).descFactorial p := dvd_descFactorial_prime p k (Fact.out)
  have hzero : ((k + p).descFactorial p : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
  rw [hzero, zero_mul]

private lemma conn_add {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K))
    (u v : Fin n → Polynomial K) :
    OMA.S_mo_219730.conn A (u + v) = OMA.S_mo_219730.conn A u + OMA.S_mo_219730.conn A v := by
  funext i
  simp [OMA.S_mo_219730.conn, Matrix.mulVec_add, Polynomial.derivative_add]
  ring

private lemma conn_zero {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) :
    OMA.S_mo_219730.conn A 0 = 0 := by
  funext i
  simp [OMA.S_mo_219730.conn]

private lemma conn_iter_add {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (m : ℕ)
    (u v : Fin n → Polynomial K) :
    (OMA.S_mo_219730.conn A)^[m] (u + v) =
      (OMA.S_mo_219730.conn A)^[m] u + (OMA.S_mo_219730.conn A)^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, conn_add]

private lemma conn_iter_zero {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (m : ℕ) :
    (OMA.S_mo_219730.conn A)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, conn_zero]

private lemma conn_iter_sum {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (m : ℕ)
    {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Polynomial K)) :
    (OMA.S_mo_219730.conn A)^[m] (∑ j ∈ s, g j) =
      ∑ j ∈ s, (OMA.S_mo_219730.conn A)^[m] (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conn_iter_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, conn_iter_add, ih, Finset.sum_insert ha]

private lemma conn_smul {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K))
    (f : Polynomial K) (v : Fin n → Polynomial K) :
    OMA.S_mo_219730.conn A (f • v) =
      Polynomial.derivative f • v + f • OMA.S_mo_219730.conn A v := by
  funext i
  simp [OMA.S_mo_219730.conn, Matrix.mulVec_smul, Polynomial.derivative_mul]
  ring

private lemma conn_iter_smul {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (m : ℕ)
    (f : Polynomial K) (v : Fin n → Polynomial K) :
    (OMA.S_mo_219730.conn A)^[m] (f • v) =
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k] f) •
          (OMA.S_mo_219730.conn A)^[m - k] v := by
  induction m generalizing f v with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hsum1 := conn_iter_sum A 1 (Finset.range (m + 1)) (fun k =>
      ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k] f) •
        (OMA.S_mo_219730.conn A)^[m - k] v)
    simp only [Function.iterate_one] at hsum1
    rw [hsum1]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        OMA.S_mo_219730.conn A
          (((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k] f) •
            (OMA.S_mo_219730.conn A)^[m - k] v) =
        ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k + 1] f) •
          (OMA.S_mo_219730.conn A)^[m - k] v +
        ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k] f) •
          (OMA.S_mo_219730.conn A)^[m + 1 - k] v := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [conn_smul, Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add]
      rw [show m + 1 - k = (m - k) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
    have h1 :
        ∑ k ∈ Finset.range (m + 1),
          OMA.S_mo_219730.conn A
            (((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k] f) •
              (OMA.S_mo_219730.conn A)^[m - k] v) =
        (∑ k ∈ Finset.range (m + 1),
          ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k + 1] f) •
            (OMA.S_mo_219730.conn A)^[m - k] v) +
        (∑ k ∈ Finset.range (m + 1),
          ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k] f) •
            (OMA.S_mo_219730.conn A)^[m + 1 - k] v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm
    rw [h1]
    rw [Finset.sum_range_succ' (f := fun k => ((Nat.choose (m + 1) k : Polynomial K) * Polynomial.derivative^[k] f) • (OMA.S_mo_219730.conn A)^[m + 1 - k] v)]
    rw [Finset.sum_range_succ (f := fun k => ((Nat.choose (m + 1) (k + 1) : Polynomial K) * Polynomial.derivative^[k + 1] f) • (OMA.S_mo_219730.conn A)^[m + 1 - (k + 1)] v)]
    rw [Finset.sum_range_succ (f := fun k => ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k + 1] f) • (OMA.S_mo_219730.conn A)^[m - k] v)]
    rw [Finset.sum_range_succ' (f := fun k => ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k] f) • (OMA.S_mo_219730.conn A)^[m + 1 - k] v)]
    have hsplit : ∀ k ∈ Finset.range m,
        ((Nat.choose (m + 1) (k + 1) : Polynomial K) * Polynomial.derivative^[k + 1] f) •
          (OMA.S_mo_219730.conn A)^[m + 1 - (k + 1)] v =
        ((Nat.choose m k : Polynomial K) * Polynomial.derivative^[k + 1] f) •
          (OMA.S_mo_219730.conn A)^[m - k] v +
        ((Nat.choose m (k + 1) : Polynomial K) * Polynomial.derivative^[k + 1] f) •
          (OMA.S_mo_219730.conn A)^[m + 1 - (k + 1)] v := by
      intro k _
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_smul,
          show m + 1 - (k + 1) = m - k by omega]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
               Nat.sub_self, Function.iterate_zero, id_eq, Nat.sub_zero]
    abel

private lemma conn_iter_prime_smul {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial K))
    (f : Polynomial K) (v : Fin n → Polynomial K) :
    (OMA.S_mo_219730.conn A)^[p] (f • v) = f • (OMA.S_mo_219730.conn A)^[p] v := by
  have hp : p.Prime := Fact.out
  rw [conn_iter_smul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkeq : k = p
    · rw [hkeq, deriv_iter_prime_eq_zero p f]
      simp
    · have hklt : k < p := lt_of_le_of_ne hkp hkeq
      have hpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self hk0 hklt
      have hch : (Nat.choose p k : Polynomial K) = 0 := by
        rw [← Polynomial.C_eq_natCast, (CharP.cast_eq_zero_iff K p _).mpr hdvd, map_zero]
      simp [hch]
  · intro h0
    simp at h0

theorem OMA.solution : type_of% @OMA.S_mo_219730.main := by
  intro K p _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    constructor
    · intro h k hpk
      have hc := congr_arg (fun q : Polynomial K => q.coeff (k - 1)) h
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h0 => hpk (h0 ▸ dvd_zero p))
      rw [show k - 1 + 1 = k by omega] at hc
      have hne : (k : K) ≠ 0 := by
        intro hz
        exact hpk ((CharP.cast_eq_zero_iff K p k).mp hz)
      have hmul : (k : K) * f.coeff k = 0 := by
        have hcast : ((k - 1 : ℕ) : K) + 1 = (k : K) := by
          have := congr_arg (Nat.cast (R := K)) (show k - 1 + 1 = k by omega)
          simpa using this
        rw [hcast] at hc
        simpa [mul_comm] using hc
      exact (mul_eq_zero.mp hmul).resolve_left hne
    · intro h
      ext k
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
      by_cases hd : p ∣ (k + 1)
      · have hz : ((k + 1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hd
        have hz' : (k : K) + 1 = 0 := by exact_mod_cast hz
        rw [hz', mul_zero]
      · rw [h (k + 1) hd, zero_mul]
  · exact deriv_iter_prime_eq_zero p
  · exact fun n A f v => conn_iter_prime_smul p A f v
  · intro n A Y hdet hsol w
    have hkill_col : ∀ j : Fin n, (OMA.S_mo_219730.conn A)^[p] (fun i => Y i j) = 0 := by
      intro j
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      rw [show p = (p - 1) + 1 by omega, Function.iterate_succ_apply, hsol j, conn_iter_zero]
    have hmul : Y.det • w = ∑ j : Fin n, (Y.adjugate.mulVec w j) • (fun i => Y i j) := by
      funext i
      have h1 : (Y * Y.adjugate).mulVec w = (Y.det • (1 : Matrix (Fin n) (Fin n) (Polynomial K))).mulVec w := by
        rw [Matrix.mul_adjugate]
      have h2 := congr_fun h1 i
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
      rw [← h2]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have hzero : Y.det • (OMA.S_mo_219730.conn A)^[p] w = 0 := by
      rw [← conn_iter_prime_smul p A Y.det w, hmul, conn_iter_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [conn_iter_prime_smul p A _ _, hkill_col j, smul_zero]
    funext i
    have hi := congr_fun hzero i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdet
