import OMAStatements.S_mo_152381

open CategoryTheory

open OMA.S_mo_152381

theorem OMA.solution : type_of% @OMA.S_mo_152381.main := by
  intro C _ _ T _
  have coassoc : ∀ X : C, comult T X ≫ comult T (T.obj X) = comult T X ≫ T.map (comult T X) :=
    fun X => (T.coassoc X).symm
  have nat : ∀ {X Y : C} (g : X ⟶ Y), T.map g ≫ comult T Y = comult T X ≫ T.map (T.map g) :=
    fun g => T.δ.naturality g
  constructor
  · intro b θ _ hθ0
    have hθ : θ ≫ comult T b = θ ≫ T.map θ := hθ0
    have ff : ∀ n, face T b θ n ≫ face T b θ (n + 1) = 0 := by
      intro n
      induction n with
      | zero =>
        show θ ≫ (comult T b - T.map θ) = 0
        rw [Preadditive.comp_sub, hθ, sub_self]
      | succ n ih =>
        have h1 : face T b θ (n + 1) = comult T (pow T b n) - T.map (face T b θ n) := rfl
        have h2 : face T b θ (n + 1 + 1)
            = comult T (T.obj (pow T b n)) - T.map (face T b θ (n + 1)) := rfl
        have h3 : T.map (face T b θ n) ≫ T.map (face T b θ (n + 1)) = 0 := by
          rw [← T.map_comp, ih, Functor.map_zero]
        have h4 : T.map (face T b θ (n + 1))
            = T.map (comult T (pow T b n)) - T.map (T.map (face T b θ n)) := by
          rw [h1, Functor.map_sub]
        have h5 : T.map (face T b θ n) ≫ comult T (T.obj (pow T b n))
            = comult T (pow T b n) ≫ T.map (T.map (face T b θ n)) := nat (face T b θ n)
        rw [h2]
        conv_lhs => arg 1; rw [h1]
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, h3, h5,
          h4, Preadditive.comp_sub, coassoc]
        abel
    refine ⟨fun n f => ?_, fun f => ?_⟩
    · have h1 : face T b θ (n + 1) = comult T (pow T b n) - T.map (face T b θ n) := rfl
      have h2 : θ ≫ T.map (θ ≫ T.map f) = θ ≫ T.map f ≫ comult T (pow T b n) := by
        rw [T.map_comp, ← Category.assoc, ← hθ, Category.assoc, nat f]
      have h3 : f ≫ face T b θ n ≫ face T b θ (n + 1) = 0 := by rw [ff, Limits.comp_zero]
      have h4 : θ ≫ T.map (f ≫ face T b θ n) = θ ≫ T.map f ≫ T.map (face T b θ n) := by
        rw [T.map_comp]
      have h5 : (θ ≫ T.map f) ≫ face T b θ (n + 1)
          = θ ≫ T.map f ≫ comult T (pow T b n) - θ ≫ T.map f ≫ T.map (face T b θ n) := by
        rw [h1, Category.assoc, Preadditive.comp_sub, Preadditive.comp_sub]
      show θ ≫ T.map (θ ≫ T.map f - f ≫ face T b θ n)
        - (θ ≫ T.map f - f ≫ face T b θ n) ≫ face T b θ (n + 1) = 0
      rw [Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc f, h3, h2, h4, h5]
      abel
    · show θ ≫ T.map f - f ≫ θ = 0 ↔ _
      exact sub_eq_zero
  · intro a n f hf
    let b : C := T.obj a
    let θ : b ⟶ T.obj b := comult T a
    let e : (n : ℕ) → (pow T b (n + 1) ⟶ pow T b n) := fun n =>
      Nat.rec (motive := fun n => pow T b (n + 1) ⟶ pow T b n) (T.map (T.ε.app a))
        (fun _ g => T.map g) n
    have e0 : e 0 = T.map (T.ε.app a) := rfl
    have es : ∀ n, e (n + 1) = T.map (e n) := fun _ => rfl
    have de : ∀ n, comult T (pow T b (n + 1)) ≫ T.map (e (n + 1))
        = e (n + 1) ≫ comult T (pow T b n) := by
      intro n
      rw [es]
      exact (nat (e n)).symm
    have key : ∀ n, face T b θ (n + 1) ≫ e (n + 1)
        = e n ≫ face T b θ n + ((-1 : ℤ) ^ (n + 1)) • 𝟙 (pow T b (n + 1)) := by
      intro n
      induction n with
      | zero =>
        have h1 : comult T (T.obj a) ≫ T.map (T.map (T.ε.app a)) = T.map (T.ε.app a) ≫ comult T a :=
          (nat (T.ε.app a)).symm
        have h2 : T.map (comult T a) ≫ T.map (T.map (T.ε.app a)) = 𝟙 (T.obj (T.obj a)) := by
          show T.map (T.δ.app a) ≫ T.map (T.map (T.ε.app a)) = _
          rw [← T.map_comp, T.right_counit, T.map_id]
        show (comult T (T.obj a) - T.map (comult T a)) ≫ T.map (T.map (T.ε.app a))
          = T.map (T.ε.app a) ≫ comult T a + ((-1 : ℤ) ^ 1) • 𝟙 (T.obj (T.obj a))
        rw [Preadditive.sub_comp, h1, h2, pow_one, neg_one_zsmul, sub_eq_add_neg]
      | succ n ih =>
        have h1 : face T b θ (n + 1 + 1)
            = comult T (pow T b (n + 1)) - T.map (face T b θ (n + 1)) := rfl
        have h2 : face T b θ (n + 1) = comult T (pow T b n) - T.map (face T b θ n) := rfl
        have h3 : T.map (face T b θ (n + 1)) ≫ e (n + 1 + 1)
            = e (n + 1) ≫ T.map (face T b θ n)
              + ((-1 : ℤ) ^ (n + 1)) • 𝟙 (pow T b (n + 1 + 1)) := by
          rw [es (n + 1), ← T.map_comp, ih, Functor.map_add, T.map_comp, Functor.map_zsmul,
            T.map_id, es n]
        have h4 : e (n + 1) ≫ face T b θ (n + 1)
            = e (n + 1) ≫ comult T (pow T b n) - e (n + 1) ≫ T.map (face T b θ n) := by
          rw [h2, Preadditive.comp_sub]
        have h5 : comult T (pow T b (n + 1)) ≫ e (n + 1 + 1) = e (n + 1) ≫ comult T (pow T b n) := by
          rw [es (n + 1)]
          exact de n
        rw [h1, Preadditive.sub_comp, h5, h3, h4, pow_succ (-1 : ℤ) (n + 1), mul_neg_one, neg_smul]
        abel
    refine ⟨((-1 : ℤ) ^ (n + 1)) • (f ≫ e n), ?_⟩
    have hd : θ ≫ T.map f = f ≫ face T b θ (n + 1) := sub_eq_zero.mp hf
    have h1 : θ ≫ T.map (f ≫ e n) = f ≫ face T b θ (n + 1) ≫ e (n + 1) := by
      rw [T.map_comp, ← es n, ← Category.assoc, hd, Category.assoc]
    have h2 : d T b θ n (f ≫ e n) = ((-1 : ℤ) ^ (n + 1)) • f := by
      show θ ≫ T.map (f ≫ e n) - (f ≫ e n) ≫ face T b θ n = _
      rw [h1, key, Preadditive.comp_add, Preadditive.comp_zsmul, Category.comp_id,
        Category.assoc, add_sub_cancel_left]
    have h3 : ∀ (k : ℤ) (g : b ⟶ pow T b n), d T b θ n (k • g) = k • d T b θ n g := by
      intro k g
      simp only [d, Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_sub]
    show d T b θ n (((-1 : ℤ) ^ (n + 1)) • (f ≫ e n)) = f
    rw [h3, h2, smul_smul, ← mul_pow]
    simp
