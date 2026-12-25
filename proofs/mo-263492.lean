import OMAStatements.S_mo_263492

open OMA.S_mo_263492 Finset

section o260

variable {A : Type} [Ring A] [Algebra ℚ A] {n : ℕ}

lemma o260_dc (i j : Fin n) (y : A) :
    (if i = j then (2 : A) else 0) * y = y * (if i = j then (2 : A) else 0) := by
  split_ifs <;> simp [two_mul, mul_two]

lemma o260_dsum (d : Fin n) (g : Fin n → A) :
    ∑ a, (if d = a then (2 : A) else 0) * g a = 2 * g d := by
  simp [ite_mul]

lemma o260_four (γ : Fin n → A) (hγ : ∀ i j, γ i * γ j + γ j * γ i = if i = j then 2 else 0)
    (x a b c : Fin n) :
    γ x * γ a * γ b * γ c + γ a * γ b * γ c * γ x =
      (if x = a then (2 : A) else 0) * (γ b * γ c) - (if x = b then (2 : A) else 0) * (γ a * γ c)
        + (if x = c then (2 : A) else 0) * (γ a * γ b) := by
  calc γ x * γ a * γ b * γ c + γ a * γ b * γ c * γ x
      = (γ x * γ a + γ a * γ x) * γ b * γ c - γ a * (γ x * γ b + γ b * γ x) * γ c
        + γ a * γ b * (γ x * γ c + γ c * γ x) := by noncomm_ring
    _ = _ := by
      rw [hγ x a, hγ x b, hγ x c, ← o260_dc x c (γ a * γ b), ← o260_dc x b (γ a)]
      simp only [mul_assoc]

lemma o260_comm2 (γ : Fin n → A) (hγ : ∀ i j, γ i * γ j + γ j * γ i = if i = j then 2 else 0)
    (b c x : Fin n) :
    γ b * γ c * γ x - γ x * (γ b * γ c) =
      (if c = x then (2 : A) else 0) * γ b - (if b = x then (2 : A) else 0) * γ c := by
  calc γ b * γ c * γ x - γ x * (γ b * γ c)
      = γ b * (γ c * γ x + γ x * γ c) - (γ b * γ x + γ x * γ b) * γ c := by noncomm_ring
    _ = _ := by
      rw [hγ c x, hγ b x, ← o260_dc c x (γ b)]

lemma o260_pull (r : ℚ) (i j : Fin n) (Y : A) :
    r • ((if i = j then (2 : A) else 0) * Y) = (if i = j then (2 : A) else 0) * (r • Y) :=
  (mul_smul_comm r _ Y).symm

lemma o260_dsum' (d : Fin n) (g : Fin n → A) :
    ∑ a, (if a = d then (2 : A) else 0) * g a = 2 * g d := by
  simp [ite_mul]

lemma o260_sum4 (F : Fin n → Fin n → Fin n → Fin n → A) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d =
      ∑ p : Fin n × Fin n × Fin n × Fin n, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [Fintype.sum_prod_type]

lemma o260_swap14 (F : Fin n → Fin n → Fin n → Fin n → A) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, F d b c a := by
  rw [o260_sum4, o260_sum4 (fun a b c d => F d b c a)]
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.2, p.2.1, p.2.2.1, p.1),
    fun p => (p.2.2.2, p.2.1, p.2.2.1, p.1), fun p => rfl, fun p => rfl⟩ _ _ (fun p => rfl)

lemma o260_swap24 (F : Fin n → Fin n → Fin n → Fin n → A) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, F a d c b := by
  rw [o260_sum4, o260_sum4 (fun a b c d => F a d c b)]
  exact Fintype.sum_equiv ⟨fun p => (p.1, p.2.2.2, p.2.2.1, p.2.1),
    fun p => (p.1, p.2.2.2, p.2.2.1, p.2.1), fun p => rfl, fun p => rfl⟩ _ _ (fun p => rfl)

lemma o260_swap34 (F : Fin n → Fin n → Fin n → Fin n → A) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, F a b d c := by
  rw [o260_sum4, o260_sum4 (fun a b c d => F a b d c)]
  exact Fintype.sum_equiv ⟨fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1),
    fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun p => rfl, fun p => rfl⟩ _ _ (fun p => rfl)

end o260

theorem OMA.solution : type_of% @OMA.S_mo_263492.main := by
  intro A _ _ n γ f hγ hf1 hf2 hJ
  -- part 1
  have P1 : ∀ d, γ d * cubic γ f + cubic γ f * γ d = 6 * quad γ f d := by
    intro d
    have e0 : γ d * cubic γ f + cubic γ f * γ d =
        ∑ a, ∑ b, ∑ c, f a b c • (γ d * γ a * γ b * γ c + γ a * γ b * γ c * γ d) := by
      unfold cubic
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
      simp only [mul_assoc]
    rw [e0]
    simp only [o260_four γ hγ, smul_sub, smul_add, sum_add_distrib, sum_sub_distrib,
      o260_pull]
    have s1 : ∑ a, ∑ b, ∑ c, (if d = a then (2 : A) else 0) * (f a b c • (γ b * γ c)) =
        2 * quad γ f d := by
      simp only [← mul_sum]
      rw [o260_dsum]
      rfl
    have s2 : ∑ a, ∑ b, ∑ c, (if d = b then (2 : A) else 0) * (f a b c • (γ a * γ c)) =
        -(2 * quad γ f d) := by
      rw [sum_comm]
      simp only [← mul_sum]
      rw [o260_dsum]
      unfold quad
      rw [← mul_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [hf1 d a c, neg_smul]
    have s3 : ∑ a, ∑ b, ∑ c, (if d = c then (2 : A) else 0) * (f a b c • (γ a * γ b)) =
        2 * quad γ f d := by
      simp only [o260_dsum]
      unfold quad
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [show f a b d = f d a b by linarith [hf2 a b d, hf1 d a b]]
    rw [s1, s2, s3]
    noncomm_ring
  have P2 : ∀ x y, quad γ f x * γ y - γ y * quad γ f x = -(4 * ∑ b, f x y b • γ b) := by
    intro x y
    unfold quad
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    have : ∀ b, (∑ c, f x b c • (γ b * γ c)) * γ y - γ y * ∑ c, f x b c • (γ b * γ c) =
        ∑ c, f x b c • ((if c = y then (2 : A) else 0) * γ b -
          (if b = y then (2 : A) else 0) * γ c) := by
      intro b
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, o260_comm2 γ hγ]
    simp only [this, smul_sub, sum_sub_distrib, o260_pull]
    have t1 : ∑ b, ∑ c, (if c = y then (2 : A) else 0) * (f x b c • γ b) =
        -(2 * ∑ b, f x y b • γ b) := by
      simp only [o260_dsum']
      rw [← mul_sum, ← mul_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [hf2, neg_smul]
    have t2 : ∑ b, ∑ c, (if b = y then (2 : A) else 0) * (f x b c • γ c) =
        2 * ∑ c, f x y c • γ c := by
      simp only [← mul_sum]
      rw [o260_dsum']
    rw [t1, t2]
    noncomm_ring
  have cyc : ∀ a b c, f a b c = f b c a := by
    intro a b c
    linarith [hf1 a b c, hf2 b a c]
  have P3 : ∀ x, quad γ f x * cubic γ f = cubic γ f * quad γ f x := by
    intro x
    set Q := quad γ f x with hQ
    let G : Fin n → A := fun y => ∑ b, f x y b • γ b
    have e1 : Q * cubic γ f - cubic γ f * Q =
        ∑ a, ∑ b, ∑ c, f a b c • (Q * (γ a * γ b * γ c) - γ a * γ b * γ c * Q) := by
      unfold cubic
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have e2 : ∀ a b c, Q * (γ a * γ b * γ c) - γ a * γ b * γ c * Q =
        -(4 * (G a * γ b * γ c + γ a * G b * γ c + γ a * γ b * G c)) := by
      intro a b c
      have ha := P2 x a
      have hb := P2 x b
      have hc := P2 x c
      calc Q * (γ a * γ b * γ c) - γ a * γ b * γ c * Q
          = (Q * γ a - γ a * Q) * γ b * γ c + γ a * (Q * γ b - γ b * Q) * γ c
            + γ a * γ b * (Q * γ c - γ c * Q) := by noncomm_ring
        _ = (-(4 * G a)) * γ b * γ c + γ a * (-(4 * G b)) * γ c
            + γ a * γ b * (-(4 * G c)) := by rw [ha, hb, hc]
        _ = _ := by noncomm_ring
    have T1 : ∑ a, ∑ b, ∑ c, f a b c • (G a * γ b * γ c) =
        ∑ u, ∑ v, ∑ w, ∑ e, (f e v w * f x e u) • (γ u * γ v * γ w) := by
      have : ∑ a, ∑ b, ∑ c, f a b c • (G a * γ b * γ c) =
          ∑ a, ∑ b, ∑ c, ∑ e, (f a b c * f x a e) • (γ e * γ b * γ c) := by
        simp only [G, sum_mul, smul_sum, smul_mul_assoc, smul_smul]
      rw [this, o260_swap14]
    have T2 : ∑ a, ∑ b, ∑ c, f a b c • (γ a * G b * γ c) =
        ∑ u, ∑ v, ∑ w, ∑ e, (f u e w * f x e v) • (γ u * γ v * γ w) := by
      have : ∑ a, ∑ b, ∑ c, f a b c • (γ a * G b * γ c) =
          ∑ a, ∑ b, ∑ c, ∑ e, (f a b c * f x b e) • (γ a * γ e * γ c) := by
        simp only [G, mul_sum, sum_mul, smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [this, o260_swap24]
    have T3 : ∑ a, ∑ b, ∑ c, f a b c • (γ a * γ b * G c) =
        ∑ u, ∑ v, ∑ w, ∑ e, (f u v e * f x e w) • (γ u * γ v * γ w) := by
      have : ∑ a, ∑ b, ∑ c, f a b c • (γ a * γ b * G c) =
          ∑ a, ∑ b, ∑ c, ∑ e, (f a b c * f x c e) • (γ a * γ b * γ e) := by
        simp only [G, mul_sum, smul_sum, mul_smul_comm, smul_smul]
      rw [this, o260_swap34]
    have jac : ∀ u v w, ∑ e, (f e v w * f x e u + f u e w * f x e v + f u v e * f x e w) = 0 := by
      intro u v w
      rw [← hJ u v w x]
      refine sum_congr rfl fun e _ => ?_
      rw [cyc x e u, cyc e v w, cyc x e v, cyc x e w, cyc u e w, cyc e w u]
      ring
    have T0 : ∑ a, ∑ b, ∑ c, f a b c • (G a * γ b * γ c + γ a * G b * γ c + γ a * γ b * G c)
        = 0 := by
      simp only [smul_add, sum_add_distrib]
      rw [T1, T2, T3, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_eq_zero
      intro u _
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_eq_zero
      intro v _
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_eq_zero
      intro w _
      rw [← sum_add_distrib, ← sum_add_distrib]
      simp only [← add_smul]
      rw [← sum_smul, jac, zero_smul]
    have : Q * cubic γ f - cubic γ f * Q = 0 := by
      rw [e1]
      have h4 : ∀ (r : ℚ) (Y : A), r • (4 * Y) = 4 * (r • Y) :=
        fun r Y => (mul_smul_comm r (4 : A) Y).symm
      simp only [e2, smul_neg, sum_neg_distrib, h4, ← mul_sum]
      rw [T0, mul_zero, neg_zero]
    exact sub_eq_zero.mp this
  refine ⟨P1, P2, P3, fun d => ?_⟩
  set D := cubic γ f
  calc D * D * γ d
      = D * (γ d * D + D * γ d) - (γ d * D + D * γ d) * D + γ d * (D * D) := by noncomm_ring
    _ = D * (6 * quad γ f d) - 6 * quad γ f d * D + γ d * (D * D) := by rw [P1 d]
    _ = γ d * (D * D) := by
      rw [mul_assoc (6 : A) (quad γ f d) D, P3 d]
      noncomm_ring
