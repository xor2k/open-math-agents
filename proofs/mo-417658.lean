import OMAStatements.S_mo_417658
open OMA.S_mo_417658
open MvPolynomial

namespace VeroneseProof

variable {n d : ℕ}

def total (L : List (Mon n d)) : Fin (n + 1) → ℕ :=
  (L.map Subtype.val).sum

@[simp] lemma total_nil : total ([] : List (Mon n d)) = 0 := rfl

@[simp] lemma total_cons (a : Mon n d) (L : List (Mon n d)) :
    total (a :: L) = a.val + total L := rfl

def delta (i : Fin (n + 1)) (t : Fin (n + 1)) : ℕ := if t = i then 1 else 0

def move (b : Fin (n + 1) → ℕ) (i j : Fin (n + 1)) :
    Fin (n + 1) → ℕ := fun t => b t + delta i t - delta j t

lemma move_eq (b : Fin (n + 1) → ℕ) (i j : Fin (n + 1)) (hb : 0 < b j) (t : Fin (n + 1)) :
    move b i j t + delta j t = b t + delta i t := by
  apply Nat.sub_add_cancel
  by_cases h : t = j
  · subst t
    simp [delta]
    omega
  · simp [delta, h]

lemma move_degree (b : Mon n d) (i j : Fin (n + 1)) (hb : 0 < b.val j) :
    ∑ t, move b.val i j t = d := by
  classical
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n + 1)))) rfl
    (fun t _ => move_eq b.val i j hb t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, b.property] at h
  have hs (r : Fin (n + 1)) : ∑ t, delta r t = 1 := by
    simp [delta]
  rw [hs, hs] at h
  omega

lemma sum_lt_of_lt {a b : Fin (n + 1) → ℕ}
    (h : ∀ t, a t ≤ b t) {i : Fin (n + 1)} (hi : a i < b i) :
    (∑ t, a t) < ∑ t, b t := by
  exact Finset.sum_lt_sum (fun t _ => h t) ⟨i, Finset.mem_univ _, hi⟩

lemma extract {M : Type*} [CommMonoid M] (q : Mon n d → M)
    (L : List (Mon n d)) (i : Fin (n + 1)) (h : 0 < total L i) :
    ∃ c : Mon n d, ∃ R : List (Mon n d),
      0 < c.val i ∧ total L = c.val + total R ∧
        (L.map q).prod = q c * (R.map q).prod := by
  induction L with
  | nil => simp at h
  | cons c L ih =>
    by_cases hc : 0 < c.val i
    · exact ⟨c, L, hc, rfl, rfl⟩
    · have hL : 0 < total L i := by
        simp only [total_cons, Pi.add_apply] at h
        omega
      obtain ⟨b, R, hb, hs, hp⟩ := ih hL
      refine ⟨b, c :: R, hb, ?_, ?_⟩
      · simp only [total_cons, hs]
        ac_rfl
      · simp only [List.map_cons, List.prod_cons, hp]
        ac_rfl

set_option maxHeartbeats 800000 in
lemma align {M : Type*} [CommMonoid M] (q : Mon n d → M)
    (hq : ∀ a b c e : Mon n d, a.val + b.val = c.val + e.val → q a * q b = q c * q e)
    (a b : Mon n d) (L : List (Mon n d))
    (h : ∀ t, a.val t ≤ b.val t + total L t) :
    ∃ R : List (Mon n d), a.val + total R = b.val + total L ∧
      q a * (R.map q).prod = q b * (L.map q).prod := by
  classical
  generalize hm : (∑ t, (a.val t - b.val t)) = m
  induction m using Nat.strong_induction_on generalizing b L with
  | h m ih =>
    by_cases hab : a = b
    · subst b
      exact ⟨L, rfl, rfl⟩
    have hex : ∃ t, b.val t < a.val t := by
      by_contra! hh
      apply hab
      apply Subtype.ext
      funext t
      by_contra ht
      have hh' := sum_lt_of_lt hh (show a.val t < b.val t by
        have := hh t
        omega)
      rw [a.property, b.property] at hh'
      omega
    obtain ⟨i, hi⟩ := hex
    have hex' : ∃ t, a.val t < b.val t := by
      by_contra! hh
      have hh' := sum_lt_of_lt hh hi
      rw [a.property, b.property] at hh'
      omega
    obtain ⟨j, hj⟩ := hex'
    have hij : i ≠ j := by
      rintro rfl
      omega
    obtain ⟨c, S, hc, hs, hp⟩ := extract q L i (by have := h i; omega)
    let b' : Mon n d := ⟨move b.val i j, move_degree b i j (by omega)⟩
    let c' : Mon n d := ⟨move c.val j i, move_degree c j i hc⟩
    have he (t : Fin (n + 1)) : b'.val t + c'.val t = b.val t + c.val t := by
      have h₁ := move_eq b.val i j (by omega) t
      have h₂ := move_eq c.val j i hc t
      change move b.val i j t + move c.val j i t = _
      omega
    have heq : b'.val + c'.val = b.val + c.val := funext he
    have hs' : b'.val + total (c' :: S) = b.val + total L := by
      rw [hs, total_cons, ← add_assoc, heq, add_assoc]
    have hn : ∀ t, a.val t ≤ b'.val t + total (c' :: S) t := by
      intro t
      have ht := congrFun hs' t
      change b'.val t + total (c' :: S) t = b.val t + total L t at ht
      rw [ht]
      exact h t
    have hlt : (∑ t, (a.val t - b'.val t)) < m := by
      rw [← hm]
      apply sum_lt_of_lt (i := i)
      · intro t
        change a.val t - move b.val i j t ≤ a.val t - b.val t
        by_cases ht : t = j
        · subst t
          simp [move, delta, Ne.symm hij]
          omega
        · simp [move, delta, ht]
          omega
      · change a.val i - move b.val i j i < a.val i - b.val i
        simp [move, delta, hij]
        omega
    obtain ⟨R, hr, hqR⟩ := ih _ hlt b' (c' :: S) hn rfl
    refine ⟨R, hr.trans hs', hqR.trans ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, hq b' c' b c heq, mul_assoc, ← hp]

lemma products_eq {M : Type*} [CommMonoid M] (q : Mon n d → M)
    (hq : ∀ a b c e : Mon n d, a.val + b.val = c.val + e.val → q a * q b = q c * q e)
    (hd : 1 ≤ d) (L R : List (Mon n d)) (h : total L = total R) :
    (L.map q).prod = (R.map q).prod := by
  induction L generalizing R with
  | nil =>
    cases R with
    | nil => rfl
    | cons b R =>
      exfalso
      have hz (t : Fin (n + 1)) : b.val t = 0 := by
        have ht := congrFun h t
        simp only [total_cons, total_nil, Pi.add_apply, Pi.zero_apply] at ht
        omega
      have hb := b.property
      simp [hz] at hb
      omega
  | cons a L ih =>
    cases R with
    | nil =>
      exfalso
      have hz (t : Fin (n + 1)) : a.val t = 0 := by
        have ht := congrFun h t
        simp only [total_cons, total_nil, Pi.add_apply, Pi.zero_apply] at ht
        omega
      have ha := a.property
      simp [hz] at ha
      omega
    | cons b R =>
      have hh (t : Fin (n + 1)) : a.val t ≤ b.val t + total R t := by
        have ht := congrFun h t
        simp only [total_cons, Pi.add_apply] at ht
        omega
      obtain ⟨S, hs, hp⟩ := align q hq a b R hh
      have hLS : total L = total S := by
        apply add_left_cancel (a := a.val)
        exact h.trans hs.symm
      simpa only [List.map_cons, List.prod_cons, ih S hLS] using hp

end VeroneseProof

namespace VeroneseProof

variable {n d : ℕ}

noncomputable def encode (a : Fin (n + 1) → ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

@[simp] lemma encode_apply (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    encode a i = a i := Finsupp.equivFunOnFinite_symm_apply_apply _ _

lemma encode_add (a b : Fin (n + 1) → ℕ) : encode (a + b) = encode a + encode b := by
  ext i
  simp

lemma encode_zero : encode (0 : Fin (n + 1) → ℕ) = 0 := by
  ext i
  simp

noncomputable def substitution (k : Type) [Field k] (n d : ℕ) :
    MvPolynomial (Mon n d) k →+* MvPolynomial (Fin (n + 1)) k :=
  eval₂Hom C (fun a => monomial (encode a.val) 1)

lemma substitution_C (k : Type) [Field k] (n d : ℕ) (r : k) :
    substitution k n d (C r) = C r := eval₂Hom_C _ _ _

lemma substitution_X (k : Type) [Field k] (a : Mon n d) :
    substitution k n d (X a) = monomial (encode a.val) 1 := eval₂_X _ _ _

lemma eval_substitution (k : Type) [Field k]
    (x : Fin (n + 1) → k) (F : MvPolynomial (Mon n d) k) :
    eval x (substitution k n d F) = eval (veronese k n d x) F := by
  have he : (eval x).comp (substitution k n d) = eval (veronese k n d x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, substitution_C, eval_C]
    · intro a
      simp only [RingHom.comp_apply, substitution_X, eval_X, eval_monomial, one_mul]
      rw [Finsupp.prod_fintype]
      · simp [veronese]
      · simp
  exact DFunLike.congr_fun he F

lemma mem_iff_substitution (k : Type) [Field k] [IsAlgClosed k]
    (F : MvPolynomial (Mon n d) k) :
    F ∈ veroneseIdeal k n d ↔ substitution k n d F = 0 := by
  change F ∈ vanishingIdeal k (Set.range (veronese k n d)) ↔ _
  rw [mem_vanishingIdeal_iff]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [eval_substitution, map_zero, ← aeval_eq_eval]
    exact h _ ⟨x, rfl⟩
  · intro h _ hx
    obtain ⟨x, rfl⟩ := hx
    rw [aeval_eq_eval, ← eval_substitution, h, map_zero]

lemma list_monomial (k : Type) [Field k] (s : Mon n d →₀ ℕ) :
    ∃ L : List (Mon n d), (L.map (X (R := k))).prod = monomial s 1 := by
  classical
  induction s using Finsupp.induction with
  | zero => exact ⟨[], one_def⟩
  | single_add a b s _ _ ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨List.replicate b a ++ L, ?_⟩
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      X_pow_eq_monomial, hL, monomial_mul, one_mul]

lemma substitution_product (k : Type) [Field k] (L : List (Mon n d)) :
    substitution k n d (L.map (X (R := k))).prod = monomial (encode (total L)) 1 := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, map_one, total_nil, encode_zero, ← one_def]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, substitution_X, ih, total_cons,
      encode_add, monomial_mul, one_mul]

end VeroneseProof

open VeroneseProof

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_417658.main := by
  intro k _ _ n d hd
  classical
  let J : Ideal (MvPolynomial (Mon n d) k) :=
    Ideal.span {F | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2}
  change veroneseIdeal k n d = J
  apply le_antisymm
  · intro F hF
    let mk := Ideal.Quotient.mk J
    let q : Mon n d → MvPolynomial (Mon n d) k ⧸ J := fun a => mk (X a)
    have hq : ∀ a b c e : Mon n d, a.val + b.val = c.val + e.val →
        q a * q b = q c * q e := by
      intro a b c e h
      change mk (X a) * mk (X b) = mk (X c) * mk (X e)
      rw [← map_mul, ← map_mul]
      apply Ideal.Quotient.eq.mpr
      apply Ideal.subset_span
      refine ⟨(mem_iff_substitution k _).mpr ?_, ?_⟩
      · simp only [map_sub, map_mul, substitution_X, monomial_mul, one_mul,
          ← encode_add, h, sub_self]
      · exact ((isHomogeneous_X k a).mul (isHomogeneous_X k b)).sub
          ((isHomogeneous_X k c).mul (isHomogeneous_X k e))
    let pick (s : Fin (n + 1) →₀ ℕ) : MvPolynomial (Mon n d) k ⧸ J :=
      if hs : ∃ L : List (Mon n d), encode (total L) = s then
        (hs.choose.map q).prod
      else 0
    have hpick (L : List (Mon n d)) :
        pick (encode (total L)) = mk (L.map (X (R := k))).prod := by
      have hs : ∃ R : List (Mon n d), encode (total R) = encode (total L) := ⟨L, rfl⟩
      rw [show pick (encode (total L)) = (hs.choose.map q).prod by
        exact dif_pos hs]
      have ht : total hs.choose = total L := by
        funext i
        simpa only [encode_apply] using congrArg (fun s : Fin (n + 1) →₀ ℕ => s i) hs.choose_spec
      rw [products_eq q hq hd _ _ ht, map_list_prod, List.map_map]
      rfl
    let lift : MvPolynomial (Fin (n + 1)) k →+ (MvPolynomial (Mon n d) k ⧸ J) :=
      AddMonoidAlgebra.liftNC (mk.comp C).toAddMonoidHom (fun s => pick s.toAdd)
    have hlift (s : Fin (n + 1) →₀ ℕ) (r : k) :
        lift (monomial s r) = mk (C r) * pick s :=
      AddMonoidAlgebra.liftNC_single _ _ _ _
    have hfactor (G : MvPolynomial (Mon n d) k) :
        lift (substitution k n d G) = mk G := by
      induction G using MvPolynomial.induction_on' with
      | monomial s r =>
        obtain ⟨L, hL⟩ := list_monomial k s
        have hG : monomial s r = C r * (L.map (X (R := k))).prod := by
          rw [hL, C_mul_monomial, mul_one]
        rw [hG]
        simp only [map_mul, substitution_C, substitution_product,
          C_mul_monomial, mul_one, hlift, hpick]
      | add A B hA hB => simp only [map_add, hA, hB]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change mk F = 0
    rw [← hfactor, (mem_iff_substitution k F).mp hF, map_zero]
  · exact Ideal.span_le.mpr fun _ h => h.1
