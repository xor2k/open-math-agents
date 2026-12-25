import OMAStatements.S_mo_437369

/-!
# Borger Frobenius-lift families and multiplicative monoid actions

Source: https://mathoverflow.net/questions/437369
Credit: @Kay0k1

Proof of the canonical bijection between pairwise commuting prime-indexed ring endomorphisms
and PNat-actions by ring endomorphisms, the iterated Frobenius-lift congruence, and triviality
on Int.
-/

private lemma prime_pow_lift {R : Type} [CommRing R] (f : R →+* R) (p : ℕ) (hp : p.Prime)
    (hlift : ∀ x : R, ∃ y : R, f x = x ^ p + (p : R) * y) :
    ∀ (k : ℕ) (x : R), ∃ y : R, (f ^ k) x = x ^ (p ^ k) + (p : R) * y := by
  intro k
  induction k with
  | zero =>
    intro x
    refine ⟨0, ?_⟩
    simp
  | succ k ih =>
    intro x
    rcases ih x with ⟨y, hy⟩
    have hmul : (f ^ (k + 1)) x = f ((f ^ k) x) := by
      rw [pow_succ']
      rfl
    rw [hmul, hy, map_add, map_pow, map_mul, map_natCast]
    rcases hlift x with ⟨z, hz⟩
    rw [hz]
    have hcong : (x ^ p + (p : R) * z) ^ (p ^ k) ≡ (x ^ p) ^ (p ^ k) [SMOD (Ideal.span {(p : R)})] := by
      have hx : x ^ p + (p : R) * z ≡ x ^ p [SMOD (Ideal.span {(p : R)})] := by
        rw [SModEq.sub_mem]
        have hsub : (x ^ p + (p : R) * z) - x ^ p = (p : R) * z := by ring
        rw [hsub]
        exact Ideal.mul_mem_right z _ (Ideal.subset_span (Set.mem_singleton _))
      exact hx.pow (p ^ k)
    rw [SModEq.sub_mem, Ideal.mem_span_singleton] at hcong
    rcases hcong with ⟨w, hw⟩
    refine ⟨w + f y, ?_⟩
    have hpow : (x ^ p) ^ (p ^ k) = x ^ (p ^ (k + 1)) := by
      rw [← pow_mul, pow_succ']
    rw [hpow] at hw
    linear_combination hw

private def foldPrimeEnd {R : Type} [CommRing R]
    (φ : {φ : Nat.Primes → (R →+* R) // ∀ p q, (φ p).comp (φ q) = (φ q).comp (φ p)}) :
    List ℕ → (R →+* R)
  | [] => RingHom.id R
  | p :: ps =>
      if hp : p.Prime then (φ.1 ⟨p, hp⟩).comp (foldPrimeEnd φ ps)
      else foldPrimeEnd φ ps

private lemma foldPrimeEnd_append {R : Type} [CommRing R]
    (φ : {φ : Nat.Primes → (R →+* R) // ∀ p q, (φ p).comp (φ q) = (φ q).comp (φ p)})
    (l₁ l₂ : List ℕ) :
    foldPrimeEnd φ (l₁ ++ l₂) = (foldPrimeEnd φ l₁).comp (foldPrimeEnd φ l₂) := by
  induction l₁ with
  | nil => simp [foldPrimeEnd]
  | cons p ps ih =>
    simp only [List.cons_append, foldPrimeEnd]
    by_cases hp : p.Prime
    · simp only [dif_pos hp, ih, RingHom.comp_assoc]
    · simp only [dif_neg hp, ih]

private lemma foldPrimeEnd_perm {R : Type} [CommRing R]
    (φ : {φ : Nat.Primes → (R →+* R) // ∀ p q, (φ p).comp (φ q) = (φ q).comp (φ p)})
    {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    foldPrimeEnd φ l₁ = foldPrimeEnd φ l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [foldPrimeEnd, ih]
  | swap x y l =>
    simp only [foldPrimeEnd]
    by_cases hx : x.Prime <;> by_cases hy : y.Prime
    · simp only [dif_pos hx, dif_pos hy]
      ext z
      change (φ.1 ⟨y, hy⟩) ((φ.1 ⟨x, hx⟩) (foldPrimeEnd φ l z)) =
             (φ.1 ⟨x, hx⟩) ((φ.1 ⟨y, hy⟩) (foldPrimeEnd φ l z))
      exact congrFun (congrArg DFunLike.coe (φ.2 ⟨y, hy⟩ ⟨x, hx⟩)) _
    · simp only [dif_pos hx, dif_neg hy]
    · simp only [dif_neg hx, dif_pos hy]
    · simp only [dif_neg hx, dif_neg hy]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def extendFromPrimes {R : Type} [CommRing R]
    (φ : {φ : Nat.Primes → (R →+* R) // ∀ p q, (φ p).comp (φ q) = (φ q).comp (φ p)}) :
    ℕ+ →* (R →+* R) where
  toFun n := foldPrimeEnd φ n.val.primeFactorsList
  map_one' := by
    simp [foldPrimeEnd]; rfl
  map_mul' a b := by
    have hp : (a.val * b.val).primeFactorsList.Perm (a.val.primeFactorsList ++ b.val.primeFactorsList) :=
      Nat.perm_primeFactorsList_mul a.ne_zero b.ne_zero
    exact (foldPrimeEnd_perm φ hp).trans (foldPrimeEnd_append φ _ _)

private lemma extendFromPrimes_prime {R : Type} [CommRing R]
    (φ : {φ : Nat.Primes → (R →+* R) // ∀ p q, (φ p).comp (φ q) = (φ q).comp (φ p)})
    (p : Nat.Primes) :
    extendFromPrimes φ ⟨p.1, p.2.pos⟩ = φ.1 p := by
  change foldPrimeEnd φ p.1.primeFactorsList = φ.1 p
  rw [Nat.primeFactorsList_prime p.2]
  simp only [foldPrimeEnd, dif_pos p.2, RingHom.comp_id]
  rfl

private lemma pnat_induction_primes {P : ℕ+ → Prop}
    (h1 : P 1)
    (hp : ∀ p : Nat.Primes, P ⟨p.1, p.2.pos⟩)
    (hmul : ∀ a b : ℕ+, P a → P b → P (a * b)) :
    ∀ n : ℕ+, P n := by
  have haux : ∀ k : ℕ, (hk : k ≠ 0) → P ⟨k, Nat.pos_of_ne_zero hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk1 : k = 1
      · subst hk1; exact h1
      · obtain ⟨p, hp_prime, hdvd⟩ := Nat.exists_prime_and_dvd hk1
        rcases hdvd with ⟨m, rfl⟩
        have hm_ne : m ≠ 0 := right_ne_zero_of_mul hk
        have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) hp_prime.one_lt
        have heq : (⟨p * m, Nat.pos_of_ne_zero hk⟩ : ℕ+) =
            ⟨p, hp_prime.pos⟩ * ⟨m, Nat.pos_of_ne_zero hm_ne⟩ := rfl
        rw [heq]
        exact hmul _ _ (hp ⟨p, hp_prime⟩) (ih m hm_lt hm_ne)
  intro n
  exact haux n.val n.ne_zero

theorem OMA.solution : type_of% @OMA.S_mo_437369.main := by
  constructor
  · intro R _
    let e : {φ : Nat.Primes → (R →+* R) // ∀ p q, (φ p).comp (φ q) = (φ q).comp (φ p)} ≃
        (ℕ+ →* (R →+* R)) :=
      { toFun := extendFromPrimes
        invFun := fun Φ => ⟨fun p => Φ ⟨p.1, p.2.pos⟩, by
          intro p q
          exact (Φ.map_mul ⟨p.1, p.2.pos⟩ ⟨q.1, q.2.pos⟩).symm.trans
            ((congrArg Φ (mul_comm (⟨p.1, p.2.pos⟩ : ℕ+) ⟨q.1, q.2.pos⟩)).trans
              (Φ.map_mul ⟨q.1, q.2.pos⟩ ⟨p.1, p.2.pos⟩))⟩
        left_inv := fun φ => Subtype.ext (funext fun p => extendFromPrimes_prime φ p)
        right_inv := fun Φ => by
          ext n
          have hEq : ∀ m : ℕ+, extendFromPrimes ⟨fun p => Φ ⟨p.1, p.2.pos⟩, by
              intro p q
              exact (Φ.map_mul ⟨p.1, p.2.pos⟩ ⟨q.1, q.2.pos⟩).symm.trans
                ((congrArg Φ (mul_comm (⟨p.1, p.2.pos⟩ : ℕ+) ⟨q.1, q.2.pos⟩)).trans
                  (Φ.map_mul ⟨q.1, q.2.pos⟩ ⟨p.1, p.2.pos⟩))⟩ m = Φ m :=
            pnat_induction_primes
              (by rw [map_one, map_one])
              (fun p => extendFromPrimes_prime _ p)
              (fun a b ha hb => by rw [map_mul, map_mul, ha, hb])
          exact congrFun (congrArg DFunLike.coe (hEq n)) _ }
    refine ⟨e, ?_, ?_⟩
    · intro φ p
      exact extendFromPrimes_prime φ p
    · intro φ hlift p k x
      have hmap : e φ (⟨p.1, p.2.pos⟩ ^ k) = (φ.1 p) ^ k :=
        (map_pow (extendFromPrimes φ) ⟨p.1, p.2.pos⟩ k).trans
          (congrArg (· ^ k) (extendFromPrimes_prime φ p))
      rw [hmap]
      exact prime_pow_lift (φ.1 p) p.1 p.2 (hlift p) k x
  · intro Φ n
    exact Subsingleton.elim (Φ n) (RingHom.id ℤ)
