import OMAStatements.S_mo_212866

namespace OMA.S_mo_212866.Proof

private lemma geomL {A : Type*} [Ring A] (a : A) (n : ℕ) :
    (1 - a) * ∑ r ∈ Finset.range n, a ^ r = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
    abel

private lemma geomR {A : Type*} [Ring A] (a : A) (n : ℕ) :
    (∑ r ∈ Finset.range n, a ^ r) * (1 - a) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
    abel

private lemma assocDefect_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y z : S) :
    assocDefect μ x y z = gerstComp μ μ x y z - hochDiff2 μ x y z := by
  simp only [assocDefect, gerstComp, hochDiff2, map_add, LinearMap.add_apply,
    add_mul, mul_add, mul_assoc]
  abel

private lemma hochDiff3_hochDiff2 {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y z w : S) :
    hochDiff3 (hochDiff2 μ) x y z w = 0 := by
  simp only [hochDiff3, hochDiff2, mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
  abel

private lemma part1 :
    ∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S] (μ : S →ₗ[R] S →ₗ[R] S),
      (∀ x y z : S, assocDefect μ x y z = 0) ↔
      (∀ x y z : S, hochDiff2 μ x y z = gerstComp μ μ x y z) := by
  intro R S _ _ _ μ
  constructor
  · intro h x y z
    have hx := h x y z
    rw [assocDefect_eq, sub_eq_zero] at hx
    exact hx.symm
  · intro h x y z
    rw [assocDefect_eq, h x y z, sub_self]

private lemma part2 :
    ∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S] (μ μ' : S →ₗ[R] S →ₗ[R] S),
      ((∀ a₀ a₁ b₀ b₁ c₀ c₁ : S,
          let mul₁ : S × S → S × S → S × S :=
            fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ p.1 q.1)
          mul₁ (mul₁ (a₀, a₁) (b₀, b₁)) (c₀, c₁) =
            mul₁ (a₀, a₁) (mul₁ (b₀, b₁) (c₀, c₁))) ↔
        (∀ x y z : S, hochDiff2 μ x y z = 0)) ∧
      (∀ φ : S →ₗ[R] S,
        (∀ a₀ a₁ b₀ b₁ : S,
          let f : S × S → S × S := fun p => (p.1, p.2 + φ p.1)
          let mul₁ : S × S → S × S → S × S :=
            fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ p.1 q.1)
          let mul₂ : S × S → S × S → S × S :=
            fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ' p.1 q.1)
          f (mul₁ (a₀, a₁) (b₀, b₁)) = mul₂ (f (a₀, a₁)) (f (b₀, b₁))) ↔
        (∀ x y : S, μ x y - μ' x y = hochDiff1 φ x y)) := by
  intro R S _ _ _ μ μ'
  refine ⟨?_, ?_⟩
  · constructor
    · intro h x y z
      have hs := congr_arg Prod.snd (h x 0 y 0 z 0)
      dsimp only at hs
      simp only [mul_zero, zero_mul, add_zero, zero_add] at hs
      calc hochDiff2 μ x y z
          = (x * μ y z + μ x (y * z)) - (μ x y * z + μ (x * y) z) := by
              simp only [hochDiff2]; abel
        _ = 0 := by rw [← hs, sub_self]
    · intro h a₀ a₁ b₀ b₁ c₀ c₁
      dsimp only
      ext
      · exact mul_assoc a₀ b₀ c₀
      · have hz := h a₀ b₀ c₀
        simp only [hochDiff2] at hz
        simp only [add_mul, mul_add, mul_assoc]
        apply eq_of_sub_eq_zero
        calc _ = -(a₀ * μ b₀ c₀ - μ (a₀ * b₀) c₀ + μ a₀ (b₀ * c₀) - μ a₀ b₀ * c₀) := by abel
          _ = 0 := by rw [hz, neg_zero]
  · intro φ
    constructor
    · intro h x y
      have hs := congr_arg Prod.snd (h x 0 y 0)
      dsimp only at hs
      simp only [mul_zero, zero_mul, add_zero, zero_add] at hs
      calc μ x y - μ' x y
          = (μ x y + φ (x * y)) - μ' x y - φ (x * y) := by abel
        _ = (x * φ y + φ x * y + μ' x y) - μ' x y - φ (x * y) := by rw [hs]
        _ = hochDiff1 φ x y := by simp only [hochDiff1]; abel
    · intro h a₀ a₁ b₀ b₁
      dsimp only
      ext
      · rfl
      · have hz := h a₀ b₀
        simp only [hochDiff1] at hz
        simp only [mul_add, add_mul]
        apply eq_of_sub_eq_zero
        calc _ = (μ a₀ b₀ - μ' a₀ b₀) - (a₀ * φ b₀ - φ (a₀ * b₀) + φ a₀ * b₀) := by abel
          _ = 0 := by rw [hz, sub_self]

private lemma part3 :
    ∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
        (J M : Submodule R S) (_ : J ≤ M) (μ : S →ₗ[R] S →ₗ[R] S),
      (∀ x y : S, μ x y ∈ M) →
      (∀ x y z : S, assocDefect μ x y z ∈ J) →
      (∀ x : S, ∀ j ∈ J, μ x j = 0 ∧ μ j x = 0) →
      (∀ m ∈ M, ∀ x y : S,
        assocDefect μ m x y = 0 ∧ assocDefect μ x m y = 0 ∧ assocDefect μ x y m = 0) →
      (∀ x y z w : S, hochDiff3 (assocDefect μ) x y z w = 0) ∧
      (∀ η : S →ₗ[R] S →ₗ[R] S,
        (∀ x y : S, η x y ∈ J) →
        (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) →
        ∀ x y z : S, assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z) ∧
      ((∃ η : S →ₗ[R] S →ₗ[R] S,
          (∀ x y : S, η x y ∈ J) ∧
          (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) ∧
          (∀ x y z : S, assocDefect (μ + η) x y z = 0)) ↔
       (∃ η : S →ₗ[R] S →ₗ[R] S,
          (∀ x y : S, η x y ∈ J) ∧
          (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) ∧
          (∀ x y z : S, assocDefect μ x y z = hochDiff2 η x y z))) := by
  intro R S _ _ _ J M hJM μ hμM hdefJ hμJ hdefM
  have hshift : ∀ η : S →ₗ[R] S →ₗ[R] S,
      (∀ x y : S, η x y ∈ J) →
      (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) →
      ∀ x y z : S, assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z := by
    intro η hηJ hηM x y z
    have h1 : μ (η x y) z = 0 := (hμJ z _ (hηJ x y)).2
    have h2 : μ x (η y z) = 0 := (hμJ x _ (hηJ y z)).1
    have h3 : η (μ x y) z = 0 := (hηM z _ (hμM x y)).2
    have h4 : η x (μ y z) = 0 := (hηM x _ (hμM y z)).1
    have h5 : η (η x y) z = 0 := (hηM z _ (hJM (hηJ x y))).2
    have h6 : η x (η y z) = 0 := (hηM x _ (hJM (hηJ y z))).1
    simp only [assocDefect, hochDiff2, LinearMap.add_apply, map_add, add_mul, mul_add, mul_assoc,
      h1, h2, h3, h4, h5, h6, add_zero]
    abel
  refine ⟨?_, hshift, ?_⟩
  · intro x y z w
    have h1 : assocDefect μ (μ x y) z w = 0 := (hdefM _ (hμM x y) z w).1
    have h2 : assocDefect μ x (μ y z) w = 0 := (hdefM _ (hμM y z) x w).2.1
    have h3 : assocDefect μ x y (μ z w) = 0 := (hdefM _ (hμM z w) x y).2.2
    have hj1 : μ (assocDefect μ x y z) w = 0 := (hμJ w _ (hdefJ x y z)).2
    have hj2 : μ x (assocDefect μ y z w) = 0 := (hμJ x _ (hdefJ y z w)).1
    have hd : hochDiff3 (hochDiff2 μ) x y z w = 0 := hochDiff3_hochDiff2 μ x y z w
    calc hochDiff3 (assocDefect μ) x y z w
        = hochDiff3 (assocDefect μ) x y z w + hochDiff3 (hochDiff2 μ) x y z w
            - assocDefect μ (μ x y) z w + assocDefect μ x (μ y z) w - assocDefect μ x y (μ z w)
            + μ (assocDefect μ x y z) w + μ x (assocDefect μ y z w) := by
              rw [hd, h1, h2, h3, hj1, hj2]; abel
      _ = 0 := by
              simp only [assocDefect_eq, hochDiff3, gerstComp, hochDiff2,
                map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
                mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
              abel
  · constructor
    · rintro ⟨η, hηJ, hηM, h0⟩
      refine ⟨η, hηJ, hηM, fun x y z => ?_⟩
      have hs := hshift η hηJ hηM x y z
      rw [h0 x y z] at hs
      exact (sub_eq_zero.mp hs.symm)
    · rintro ⟨η, hηJ, hηM, heq⟩
      refine ⟨η, hηJ, hηM, fun x y z => ?_⟩
      rw [hshift η hηJ hηM x y z, heq x y z, sub_self]

private lemma part4 :
    (∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
        (φ : Module.End R S) (N : ℕ) (hN : φ ^ N = 0),
        let g : Module.End R S := 1 + φ
        let gInv : Module.End R S := ∑ r ∈ Finset.range N, (-φ) ^ r
        g * gInv = 1 ∧ gInv * g = 1) ∧
     (∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
        (g : S ≃ₗ[R] S) (μ : S →ₗ[R] S →ₗ[R] S),
        (∀ x y z : S, assocDefect μ x y z = 0) →
        ∃ μ' : S →ₗ[R] S →ₗ[R] S,
          (∀ x y : S, μ' x y = g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y) ∧
          (∀ x y z : S, hochDiff2 μ' x y z = gerstComp μ' μ' x y z)) ∧
     (∀ (R L₁ L₂ M₁ M₂ : Type*) [CommRing R]
        [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup M₁] [AddCommGroup M₂]
        [Module R L₁] [Module R L₂] [Module R M₁] [Module R M₂]
        (dL : L₁ →ₗ[R] L₂) (brL : L₁ →ₗ[R] L₁ →ₗ[R] L₂)
        (dM : M₁ →ₗ[R] M₂) (brM : M₁ →ₗ[R] M₁ →ₗ[R] M₂)
        (f₁ : L₁ →ₗ[R] M₁) (f₂ : L₂ →ₗ[R] M₂),
        (∀ x : L₁, f₂ (dL x) = dM (f₁ x)) →
        (∀ x y : L₁, f₂ (brL x y) = brM (f₁ x) (f₁ y)) →
        ∀ x ∈ mcSet dL brL, f₁ x ∈ mcSet dM brM) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ _ φ N hN
    dsimp only
    have hpow : (-φ) ^ N = 0 := by
      have := neg_pow φ N
      rw [hN, mul_zero] at this
      exact this
    have h1 : (1 - (-φ)) * ∑ r ∈ Finset.range N, (-φ) ^ r = 1 := by
      rw [geomL, hpow, sub_zero]
    have h2 : (∑ r ∈ Finset.range N, (-φ) ^ r) * (1 - (-φ)) = 1 := by
      rw [geomR, hpow, sub_zero]
    rw [sub_neg_eq_add] at h1 h2
    exact ⟨h1, h2⟩
  · intro R S _ _ _ g μ hassoc
    let μ' : S →ₗ[R] S →ₗ[R] S :=
      LinearMap.mk₂ R
        (fun x y => g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y)
        (fun x₁ x₂ y => by
          simp only [map_add, LinearMap.add_apply, add_mul, sub_add_sub_comm]
          abel)
        (fun c x y => by
          simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc]
          rw [← smul_add, map_smul, smul_sub])
        (fun x y₁ y₂ => by
          simp only [map_add, mul_add]
          abel)
        (fun c x y => by
          simp only [map_smul, mul_smul_comm]
          rw [← smul_add, map_smul, smul_sub])
    refine ⟨μ', fun x y => rfl, ?_⟩
    rw [← part1 R S μ']
    intro x y z
    have hmul : ∀ a b : S, a * b + μ' a b = g (g.symm a * g.symm b + μ (g.symm a) (g.symm b)) := by
      intro a b
      show a * b + (g (g.symm a * g.symm b + μ (g.symm a) (g.symm b)) - a * b) = _
      exact add_sub_cancel _ _
    have hass : ∀ a b c : S,
        (a * b + μ a b) * c + μ (a * b + μ a b) c =
          a * (b * c + μ b c) + μ a (b * c + μ b c) :=
      fun a b c => sub_eq_zero.mp (hassoc a b c)
    simp only [assocDefect, hmul, g.symm_apply_apply]
    rw [hass (g.symm x) (g.symm y) (g.symm z), sub_self]
  · intro R L₁ L₂ M₁ M₂ _ _ _ _ _ _ _ _ _ dL brL dM brM f₁ f₂ hd hbr x hx
    change (2:R) • dL x + brL x x = 0 at hx
    show (2:R) • dM (f₁ x) + brM (f₁ x) (f₁ x) = 0
    have h := congr_arg f₂ hx
    rw [map_add, map_smul, map_zero, hd, hbr] at h
    exact h

end OMA.S_mo_212866.Proof

theorem OMA.solution : type_of% @OMA.S_mo_212866.main :=
  ⟨OMA.S_mo_212866.Proof.part1,
   OMA.S_mo_212866.Proof.part2,
   OMA.S_mo_212866.Proof.part3,
   OMA.S_mo_212866.Proof.part4⟩
