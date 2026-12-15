import OMAStatements.S_mo_156092

namespace OMA.S_mo_156092.Sol

variable (R : CommRing)

private lemma neg_add_cancel (x : R.Carrier) : R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

private lemma add_left_cancel {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have e := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, neg_add_cancel, R.zero_add, R.zero_add] at e
  exact e

private lemma neg_eq_of_add_eq_zero {x y : R.Carrier}
    (h : R.add x y = R.zero) : y = R.neg x :=
  add_left_cancel R (a := x) (by rw [h, R.add_neg_cancel])

private lemma neg_zero : R.neg R.zero = R.zero :=
  (neg_eq_of_add_eq_zero R (R.add_zero R.zero)).symm

private lemma neg_neg (x : R.Carrier) : R.neg (R.neg x) = x :=
  (neg_eq_of_add_eq_zero R (neg_add_cancel R x)).symm

private lemma add_add_add_comm (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private lemma neg_add (x y : R.Carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) :=
  (neg_eq_of_add_eq_zero R (by
    rw [add_add_add_comm, R.add_neg_cancel, R.add_neg_cancel, R.add_zero])).symm

private lemma mul_one (x : R.Carrier) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private lemma right_distrib (x y z : R.Carrier) :
    R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm z x, R.mul_comm z y]

private lemma mul_zero (x : R.Carrier) : R.mul x R.zero = R.zero := by
  apply add_left_cancel R (a := R.mul x R.zero)
  rw [← R.left_distrib, R.add_zero, R.add_zero]

private lemma mul_neg (x y : R.Carrier) :
    R.mul x (R.neg y) = R.neg (R.mul x y) :=
  neg_eq_of_add_eq_zero R (by rw [← R.left_distrib, R.add_neg_cancel, mul_zero])

private lemma neg_mul (x y : R.Carrier) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private lemma sq_sub_sq (u v : R.Carrier) :
    R.mul (R.add u v) (R.add u (R.neg v)) = R.add (R.mul u u) (R.neg (R.mul v v)) := by
  rw [right_distrib, R.left_distrib, R.left_distrib, mul_neg, mul_neg, R.mul_comm v u]
  rw [R.add_assoc, ← R.add_assoc (R.neg (R.mul u v)), neg_add_cancel, R.zero_add]

private lemma mul_mul_mul_comm (a b c d : R.Carrier) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  rw [R.mul_assoc, ← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d, ← R.mul_assoc]

private lemma inSOS_mul {x y : R.Carrier} (hx : InSOS R x) (hy : InSOS R y) :
    InSOS R (R.mul x y) := by
  induction hx with
  | zero =>
    rw [R.mul_comm, mul_zero]
    exact InSOS.zero
  | sq a =>
    induction hy with
    | zero =>
      rw [mul_zero]
      exact InSOS.zero
    | sq b =>
      rw [mul_mul_mul_comm]
      exact InSOS.sq (R.mul a b)
    | add _ _ _ _ ih₁ ih₂ =>
      rw [R.left_distrib]
      exact InSOS.add _ _ ih₁ ih₂
  | add _ _ _ _ ih₁ ih₂ =>
    rw [right_distrib]
    exact InSOS.add _ _ ih₁ ih₂

private lemma part1 :
    IsPreordering R (InSOS R) ∧
    (∀ T : R.Carrier → Prop, IsPreordering R T → ∀ x : R.Carrier, InSOS R x → T x) := by
  refine ⟨⟨InSOS.zero, ?_, InSOS.add, fun _ _ hx hy => inSOS_mul R hx hy, InSOS.sq⟩, ?_⟩
  · rw [← R.one_mul R.one]
    exact InSOS.sq R.one
  · intro T ⟨h0, _, hadd, _, hsq⟩ x hx
    induction hx with
    | zero => exact h0
    | sq a => exact hsq a
    | add _ _ _ _ iha ihb => exact hadd _ _ iha ihb

private lemma polarize {half : R.Carrier}
    (hhalf : R.mul (R.add R.one R.one) half = R.one) (x : R.Carrier) :
    ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v)) := by
  have hd : R.mul (R.add x x) half = x := by
    have h := congrArg (R.mul x) hhalf
    rw [← R.mul_assoc, R.left_distrib, mul_one] at h
    exact h
  refine ⟨R.mul (R.add x R.one) half, R.mul (R.add x (R.neg R.one)) half, ?_⟩
  rw [← sq_sub_sq, ← right_distrib, add_add_add_comm, R.add_neg_cancel, R.add_zero, hd]
  rw [← neg_mul, ← right_distrib, neg_add, neg_neg, add_add_add_comm, R.add_neg_cancel,
    R.zero_add, hhalf, mul_one]

private lemma part2 (h2 : ∃ half : R.Carrier, R.mul (R.add R.one R.one) half = R.one) :
    (∀ x : R.Carrier, ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v))) ∧
    (∀ T : R.Carrier → Prop, IsPreordering R T →
      Support R T R.zero ∧
      (∀ a b : R.Carrier, Support R T a → Support R T b → Support R T (R.add a b)) ∧
      (∀ a : R.Carrier, Support R T a → Support R T (R.neg a)) ∧
      (∀ x a : R.Carrier, Support R T a → Support R T (R.mul x a)) ∧
      (T (R.neg R.one) → ∀ x : R.Carrier, T x)) := by
  obtain ⟨half, hhalf⟩ := h2
  have hpol := polarize R hhalf
  refine ⟨hpol, ?_⟩
  intro T ⟨h0, h1, hadd, hmul, hsq⟩
  have hsneg : ∀ a : R.Carrier, Support R T a → Support R T (R.neg a) := by
    intro a ⟨ha, hna⟩
    exact ⟨hna, by rw [neg_neg]; exact ha⟩
  have hm : ∀ x a : R.Carrier, Support R T a → T (R.mul x a) := by
    intro x a ⟨ha, hna⟩
    obtain ⟨u, v, hx⟩ := hpol x
    rw [hx, right_distrib, neg_mul, ← mul_neg]
    exact hadd _ _ (hmul _ _ (hsq u) ha) (hmul _ _ (hsq v) hna)
  refine ⟨⟨h0, by rw [neg_zero]; exact h0⟩, ?_, hsneg, ?_, ?_⟩
  · intro a b ⟨ha, hna⟩ ⟨hb, hnb⟩
    exact ⟨hadd _ _ ha hb, by rw [neg_add]; exact hadd _ _ hna hnb⟩
  · intro x a ha
    refine ⟨hm x a ha, ?_⟩
    rw [← mul_neg]
    exact hm x _ (hsneg a ha)
  · intro hneg1 x
    have h := hm x R.one ⟨h1, hneg1⟩
    rw [mul_one] at h
    exact h

private lemma part3 (P : R.Carrier → Prop) (hP : IsPrimeCone R P) :
    (∀ a : R.Carrier, P a ∨ P (R.neg a)) ∧
    ¬ Support R P R.one ∧
    (∀ a b : R.Carrier, Support R P (R.mul a b) → Support R P a ∨ Support R P b) := by
  rcases hP with ⟨⟨_, _, _, _, hsq⟩, hnot, hprime⟩
  refine ⟨fun a => hprime a a (hsq a), fun h => hnot h.2, ?_⟩
  intro a b ⟨hab, hnab⟩
  have h1 := hprime a b hab
  have h2 := hprime b a (by rw [R.mul_comm]; exact hab)
  have h3 := hprime (R.neg a) b (by rw [neg_mul]; exact hnab)
  have h4 := hprime b (R.neg a) (by rw [mul_neg, R.mul_comm]; exact hnab)
  rw [neg_neg] at h4
  rcases h1 with ha | hnb
  · rcases h2 with hb | hna
    · rcases h3 with hna | hnb
      · exact Or.inl ⟨ha, hna⟩
      · exact Or.inr ⟨hb, hnb⟩
    · exact Or.inl ⟨ha, hna⟩
  · rcases h4 with hb | ha
    · exact Or.inr ⟨hb, hnb⟩
    · rcases h2 with hb | hna
      · exact Or.inr ⟨hb, hnb⟩
      · exact Or.inl ⟨ha, hna⟩

private lemma part4 (A B : CommRing) (φ : RingHom A B) :
    (∀ a : A.Carrier, InSOS A a → InSOS B (φ.toFun a)) ∧
    (∀ T : B.Carrier → Prop, IsPreordering B T →
      IsPreordering A (fun a => T (φ.toFun a))) ∧
    (∀ P : B.Carrier → Prop, IsPrimeCone B P →
      IsPrimeCone A (fun a => P (φ.toFun a))) := by
  have hpre : ∀ T : B.Carrier → Prop, IsPreordering B T →
      IsPreordering A (fun a => T (φ.toFun a)) := by
    intro T ⟨h0, h1, hadd, hmul, hsq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change T (φ.toFun A.zero)
      rw [φ.map_zero]
      exact h0
    · change T (φ.toFun A.one)
      rw [φ.map_one]
      exact h1
    · intro x y hx hy
      rw [φ.map_add]
      exact hadd _ _ hx hy
    · intro x y hx hy
      rw [φ.map_mul]
      exact hmul _ _ hx hy
    · intro x
      rw [φ.map_mul]
      exact hsq (φ.toFun x)
  refine ⟨?_, hpre, ?_⟩
  · exact (part1 A).2 _ (hpre (InSOS B) (part1 B).1)
  · intro P ⟨hPpre, hnot, hprime⟩
    refine ⟨hpre P hPpre, ?_, ?_⟩
    · intro h
      rw [φ.map_neg, φ.map_one] at h
      exact hnot h
    · intro a b hab
      rw [φ.map_mul] at hab
      rcases hprime (φ.toFun a) (φ.toFun b) hab with ha | hnb
      · exact Or.inl ha
      · right
        change P (φ.toFun (A.neg b))
        rw [φ.map_neg]
        exact hnb

end OMA.S_mo_156092.Sol

theorem OMA.solution : type_of% @OMA.S_mo_156092.main :=
  ⟨OMA.S_mo_156092.Sol.part1,
   OMA.S_mo_156092.Sol.part2,
   OMA.S_mo_156092.Sol.part3,
   OMA.S_mo_156092.Sol.part4⟩
