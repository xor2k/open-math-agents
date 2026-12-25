import OMAStatements.S_mo_140650

/-!
# Continuity of the constructible derived category over a finite field: the point case

For X_0 = Spec F_q the category D^b_c(X_n, F_l) is controlled by finite modules with a Frobenius
automorphism s, base change to F_{q^(n m)} replaces s by s^m, and Ext^1 classes are cocycle values c
modulo s c - c, restricted by c -> c + s c + ... + s^(k-1) c.

Source: https://mathoverflow.net/questions/140650
Credit: @Kay0k1
-/

private lemma fin_order (M : Type) [Finite M] (s : M → M) (hs : Function.Injective s) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : M, s^[k] x = x := by
  classical
  have := Fintype.ofFinite M
  let e : Equiv.Perm M := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs)
  refine ⟨orderOf e, orderOf_pos e, fun x => ?_⟩
  have h : (e ^ orderOf e) x = x := by rw [pow_orderOf_eq_one]; rfl
  rwa [Equiv.Perm.coe_pow] at h

private lemma fix_mul {M : Type} (s : M → M) (k : ℕ) (h : ∀ x : M, s^[k] x = x) (j : ℕ) (x : M) :
    s^[k * j] x = x := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed (h x) j

private lemma sum_periodic {M : Type} [AddCommMonoid M] (f : ℕ → M) (k : ℕ)
    (h : ∀ i, f (k + i) = f i) (j : ℕ) :
    ∑ i ∈ Finset.range (k * j), f i = j • ∑ i ∈ Finset.range k, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : ∀ a i, f (k * a + i) = f i := by
      intro a
      induction a with
      | zero => simp
      | succ a iha =>
        intro i
        rw [Nat.mul_succ, add_comm (k * a), add_assoc, h, iha]
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    simp only [hp]

theorem OMA.solution : type_of% @OMA.S_mo_140650.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ _ s
    exact fin_order M s s.injective
  · intro M N _ _ _ _ s t
    obtain ⟨a, ha, hsa⟩ := fin_order M s s.injective
    obtain ⟨b, hb, htb⟩ := fin_order N t t.injective
    refine ⟨a * b, Nat.mul_pos ha hb, fun f j x => ?_⟩
    have h1 : (⇑s)^[a * b * j] x = x := by
      rw [mul_assoc]; exact fix_mul _ a hsa _ x
    have h2 : (⇑t)^[a * b * j] (f x) = f x := by
      rw [mul_comm a b, mul_assoc]; exact fix_mul _ b htb _ (f x)
    rw [h1, h2]
  · intro M _ _ s m _
    have := Fintype.ofFinite M
    obtain ⟨a, ha, hsa⟩ := fin_order M s s.injective
    refine ⟨a * Fintype.card M, Nat.mul_pos ha Fintype.card_pos, fun c => ?_⟩
    rw [sum_periodic (fun i => (⇑s)^[m * i] c) a ?_ (Fintype.card M), card_nsmul_eq_zero]
    intro i
    rw [Nat.mul_add, Function.iterate_add_apply, mul_comm m a]
    exact fix_mul _ a hsa _ _
  · intro m k hk c hc
    have h : ∀ n : ℕ, (⇑(AddEquiv.refl ℚ))^[n] c = c :=
      fun n => Function.iterate_fixed rfl n
    simp only [h, Finset.sum_const, Finset.card_range]
    exact smul_ne_zero hk.ne' hc
