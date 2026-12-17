import OMAStatements.S_arxiv_2311_12479

namespace OMA.OspProof

open OMA.S_arxiv_2311_12479

variable {N : Nat}

private theorem sum_congr {f g : Fin N → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := congrArg sumFin (funext h)

private theorem sum_zero : sumFin (N := N) (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

private theorem sum_add (f g : Fin N → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; omega

private theorem sum_left (c : Int) (f : Fin N → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Int.mul_add]

private theorem sum_right (f : Fin N → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Int.add_mul]

private theorem sum_neg (f : Fin N → Int) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; omega

private theorem sum_comm {M : Nat} (F : Fin N → Fin M → Int) :
    sumFin (fun i => sumFin (fun j => F i j)) = sumFin (fun j => sumFin (fun i => F i j)) := by
  induction N with
  | zero => simp only [sumFin, sum_zero]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i j => F i.succ j), ← sum_add]

private theorem single (a : Fin N) (f : Fin N → Int)
    (h : ∀ i, i ≠ a → f i = 0) : sumFin f = f a := by
  induction N with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases with
    | zero =>
      have ht : (fun i : Fin n => f i.succ) = fun _ => 0 :=
        funext fun i => h _ (Fin.succ_ne_zero i)
      rw [sumFin, ht, sum_zero, Int.add_zero]
    | succ a =>
      rw [sumFin, h _ (Fin.succ_ne_zero a).symm, Int.zero_add]
      exact ih a (fun i => f i.succ) (fun i hi => h _ (by simp [hi]))

private theorem assoc (A B C : SMat N) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, ← sum_right, ← sum_left, Int.mul_assoc]
  exact sum_comm (fun k l => A i l * (B l k * C k j))

private theorem add_mul (A B C : SMat N) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd, Int.add_mul, sum_add]

private theorem mul_add (A B C : SMat N) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd, Int.mul_add, sum_add]

private theorem scale_mul (c : Int) (A B : SMat N) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale, Int.mul_assoc, sum_left]

private theorem mul_scale (c : Int) (A B : SMat N) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← sum_left]
  apply sum_congr
  intro k
  rw [← Int.mul_assoc, Int.mul_comm (A i k) c, Int.mul_assoc]

private theorem trans_mul (A B : SMat N) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  exact sum_congr fun k => Int.mul_comm (A j k) (B k i)

private theorem trans_add (A B : SMat N) :
    matTrans (matAdd A B) = matAdd (matTrans A) (matTrans B) := rfl

private theorem trans_scale (c : Int) (A : SMat N) :
    matTrans (matScale c A) = matScale c (matTrans A) := rfl

private theorem bracket (N : Nat) (p q r : Bool) (A B C : SMat N) :
    superBracket q p B A = matScale (-superSign p q) (superBracket p q A B) ∧
    matAdd
      (matAdd
        (matScale (superSign p r) (superBracket p (xor q r) A (superBracket q r B C)))
        (matScale (superSign q p) (superBracket q (xor r p) B (superBracket r p C A))))
      (matScale (superSign r q) (superBracket r (xor p q) C (superBracket p q A B))) =
      matZero := by
  constructor
  · funext i j
    simp only [superBracket, matAdd, matScale]
    cases p <;> cases q <;> simp [superSign] <;> omega
  · funext i j
    simp only [superBracket, add_mul, mul_add, scale_mul, mul_scale, assoc, matAdd, matScale, matZero]
    cases p <;> cases q <;> cases r <;> simp [superSign] <;> omega

variable {n m : Nat} {p q : Bool} {X Y : SMat (ospDim n m)}

private theorem homog_mul (hX : IsHomog n m p X) (hY : IsHomog n m q Y) :
    IsHomog n m (xor p q) (matMul X Y) := by
  intro i j hij
  rw [matMul, sum_congr (g := fun _ => 0)]
  · exact sum_zero
  · intro k
    by_cases hk : xor (ospParity n m i) (ospParity n m k) = p
    · have hk2 : xor (ospParity n m k) (ospParity n m j) ≠ q := by
        intro hq
        apply hij
        rw [← hk, ← hq]
        cases ospParity n m i <;> cases ospParity n m k <;> cases ospParity n m j <;> rfl
      rw [hY k j hk2, Int.mul_zero]
    · rw [hX i k hk, Int.zero_mul]

private theorem form_eq (hX : IsOsp n m p X) (i j : Fin (ospDim n m)) :
    matMul (matTrans X) (ospForm n m) i j =
      -(superSign p (ospParity n m i) * matMul (ospForm n m) X i j) := by
  have := hX.2 i j
  omega

private theorem entry (A B : SMat N) (i j : Fin N) :
    matMul A B i j = sumFin (fun k => A i k * B k j) := rfl

private theorem product_form (hX : IsOsp n m p X) (hY : IsOsp n m q Y)
    (i j : Fin (ospDim n m)) :
    matMul (matTrans (matMul X Y)) (ospForm n m) i j =
      superSign (xor p q) (ospParity n m i) * superSign p q *
        matMul (ospForm n m) (matMul Y X) i j := by
  have h₁ :
      matMul (matTrans Y) (matMul (matTrans X) (ospForm n m)) i j =
      -(superSign p (ospParity n m i) * superSign p q) *
        matMul (matTrans Y) (matMul (ospForm n m) X) i j := by
    rw [entry _ _ i j, entry _ _ i j, ← sum_left]
    apply sum_congr
    intro k
    by_cases hk : xor (ospParity n m k) (ospParity n m i) = q
    · have hs : superSign p (ospParity n m k) = superSign p (ospParity n m i) * superSign p q := by
        rw [← hk]
        cases ospParity n m k <;> cases ospParity n m i <;> cases p <;> decide
      rw [form_eq hX, hs, Int.mul_neg, Int.neg_mul, ← Int.mul_assoc,
        Int.mul_comm (matTrans Y i k), Int.mul_assoc]
    · simp [matTrans, hY.1 k i hk]
  have h₂ :
      matMul (matMul (matTrans Y) (ospForm n m)) X i j =
      -superSign q (ospParity n m i) * matMul (matMul (ospForm n m) Y) X i j := by
    rw [entry _ _ i j, entry _ _ i j, ← sum_left]
    apply sum_congr
    intro l
    rw [form_eq hY, Int.neg_mul, Int.neg_mul, Int.mul_assoc]
  have hs :
      -(superSign p (ospParity n m i) * superSign p q) * (-superSign q (ospParity n m i)) =
      superSign (xor p q) (ospParity n m i) * superSign p q := by
    cases p <;> cases q <;> cases ospParity n m i <;> decide
  rw [trans_mul, assoc, h₁, ← assoc, h₂, assoc, ← Int.mul_assoc, hs]

private theorem closed (n m : Nat) (p q : Bool) (X Y : SMat (ospDim n m))
    (hX : IsOsp n m p X) (hY : IsOsp n m q Y) :
    IsOsp n m (xor p q) (superBracket p q X Y) := by
  constructor
  · intro i j hij
    have hqp : xor (ospParity n m i) (ospParity n m j) ≠ xor q p := by
      rwa [Bool.xor_comm q p]
    simp [superBracket, matAdd, matScale, homog_mul hX.1 hY.1 i j hij,
      homog_mul hY.1 hX.1 i j hqp]
  · intro i j
    simp only [superBracket, trans_add, trans_scale, add_mul, scale_mul,
      mul_add, mul_scale, matAdd, matScale]
    rw [product_form hX hY i j, product_form hY hX i j]
    cases p <;> cases q <;> cases ospParity n m i <;> simp [superSign] <;> omega

private theorem diag (n m : Nat) (h : Fin n → Int) (d : Fin m → Int)
    (i j : Fin (ospDim n m)) (hij : i ≠ j) :
    ospCartan n m h d i j = 0 := by
  simp [ospCartan, hij]

private theorem diag_left (D A : SMat N) (hD : ∀ i j, i ≠ j → D i j = 0)
    (i j : Fin N) : matMul D A i j = D i i * A i j := by
  rw [matMul]
  apply single i
  intro k hki
  rw [hD i k hki.symm, Int.zero_mul]

private theorem diag_right (A D : SMat N) (hD : ∀ i j, i ≠ j → D i j = 0)
    (i j : Fin N) : matMul A D i j = A i j * D j j := by
  rw [matMul]
  apply single j
  intro k hkj
  rw [hD k j hkj, Int.mul_zero]

private theorem opposite (n m : Nat) (h : Fin n → Int) (d : Fin m → Int)
    (i j : Fin (ospDim n m)) (hJ : ospForm n m i j ≠ 0) :
    ospCartan n m h d i i + ospCartan n m h d j j = 0 := by
  have hi : i.val < 2 * n + 1 + 2 * m := i.isLt
  have hj : j.val < 2 * n + 1 + 2 * m := j.isLt
  simp only [ospCartan, ↓reduceIte]
  unfold ospForm at hJ
  split at hJ
  · rename_i he
    split at hJ
    · by_cases hi₁ : i.val < n
      · have hj₁ : ¬ j.val < n := by omega
        have hj₂ : j.val ≠ n := by omega
        simp only [dif_pos hi₁, dif_neg hj₁, dif_neg hj₂, dif_pos he.2]
        have e : (⟨2 * n - j.val, by omega⟩ : Fin n) = ⟨i.val, hi₁⟩ := by
          apply Fin.ext; dsimp; omega
        rw [e]; omega
      · by_cases hi₂ : i.val = n
        · have hj₁ : ¬ j.val < n := by omega
          have hj₂ : j.val = n := by omega
          simp only [dif_neg hi₁, dif_pos hi₂, dif_neg hj₁, dif_pos hj₂]
          omega
        · have hj₁ : j.val < n := by omega
          simp only [dif_neg hi₁, dif_neg hi₂, dif_pos he.1, dif_pos hj₁]
          have e : (⟨2 * n - i.val, by omega⟩ : Fin n) = ⟨j.val, hj₁⟩ := by
            apply Fin.ext; dsimp; omega
          rw [e]; omega
    · exact absurd rfl hJ
  · split at hJ
    · have hi₁ : ¬ i.val < n := by omega
      have hi₂ : i.val ≠ n := by omega
      have hi₃ : ¬ i.val < 2 * n + 1 := by omega
      have hj₁ : ¬ j.val < n := by omega
      have hj₂ : j.val ≠ n := by omega
      have hj₃ : ¬ j.val < 2 * n + 1 := by omega
      simp only [dif_neg hi₁, dif_neg hi₂, dif_neg hi₃, dif_neg hj₁, dif_neg hj₂, dif_neg hj₃]
      split at hJ
      · have hi₄ : i.val < 2 * n + 1 + m := by omega
        have hj₄ : ¬ j.val < 2 * n + 1 + m := by omega
        simp only [dif_pos hi₄, dif_neg hj₄]
        have e : (⟨j.val - (2 * n + 1 + m), by omega⟩ : Fin m) =
            ⟨i.val - (2 * n + 1), by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [e]; omega
      · split at hJ
        · have hi₄ : ¬ i.val < 2 * n + 1 + m := by omega
          have hj₄ : j.val < 2 * n + 1 + m := by omega
          simp only [dif_neg hi₄, dif_pos hj₄]
          have e : (⟨i.val - (2 * n + 1 + m), by omega⟩ : Fin m) =
              ⟨j.val - (2 * n + 1), by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [e]; omega
        · exact absurd rfl hJ
    · exact absurd rfl hJ

private theorem cartan (n m : Nat) (h₁ h₂ : Fin n → Int) (d₁ d₂ : Fin m → Int) :
    IsOsp n m false (ospCartan n m h₁ d₁) ∧
    superBracket false false (ospCartan n m h₁ d₁) (ospCartan n m h₂ d₂) = matZero := by
  have hD₁ := diag n m h₁ d₁
  have hD₂ := diag n m h₂ d₂
  constructor
  · constructor
    · intro i j hij
      apply hD₁ i j
      intro heq
      subst j
      simp at hij
    · intro i j
      have ht : matTrans (ospCartan n m h₁ d₁) = ospCartan n m h₁ d₁ := by
        funext a b
        by_cases hab : a = b
        · subst b; rfl
        · simp only [matTrans, hD₁ b a (Ne.symm hab), hD₁ a b hab]
      rw [ht, diag_left _ _ hD₁, diag_right _ _ hD₁]
      simp only [superSign, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      by_cases hJ : ospForm n m i j = 0
      · simp [hJ]
      · rw [Int.mul_comm (ospCartan n m h₁ d₁ i i), ← Int.mul_add,
          opposite n m h₁ d₁ i j hJ, Int.mul_zero]
  · funext i j
    simp only [superBracket, matAdd, matScale, matZero, superSign, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    rw [diag_left _ _ hD₁, diag_left _ _ hD₂]
    by_cases hij : i = j
    · subst j
      rw [Int.mul_comm (ospCartan n m h₂ d₂ i i)]
      omega
    · simp [hD₂ i j hij, hD₁ i j hij]

private theorem root_pair (a : Fin n) (c : Fin m) (w : Weight n m) :
    ospPairing n m w (oddRoot n m a c) = -(w.1 a + w.2 c) := by
  simp only [ospPairing, oddRoot]
  have h₁ : sumFin (fun i => w.1 i * if i = a then (-1 : Int) else 0) = -w.1 a := by
    rw [single a]
    · simp
    · intro i hi; simp [hi]
  have h₂ : sumFin (fun j => w.2 j * if j = c then (1 : Int) else 0) = w.2 c := by
    rw [single c]
    · simp
    · intro j hj; simp [hj]
  rw [h₁, h₂]
  omega

private theorem isotropic (n m : Nat) (a : Fin n) (c : Fin m) :
    ospPairing n m (oddRoot n m a c) (oddRoot n m a c) = 0 := by
  rw [root_pair]
  simp [oddRoot]

private theorem pair_add (u v w : Weight n m) :
    ospPairing n m (wAdd u v) w = ospPairing n m u w + ospPairing n m v w := by
  simp only [ospPairing, wAdd, Int.add_mul, sum_add]
  omega

private theorem pair_neg (u v : Weight n m) :
    ospPairing n m u (wNeg v) = -ospPairing n m u v := by
  simp only [ospPairing, wNeg, Int.mul_neg, sum_neg]
  omega

private theorem reflect (n m : Nat) (α w : Weight n m) (hα : ospPairing n m α α = 0) :
    ospPairing n m (oddReflect n m α w) α = ospPairing n m w α ∧
    oddReflect n m (wNeg α) (oddReflect n m α w) = w := by
  unfold oddReflect
  by_cases h₀ : ospPairing n m w α = 0
  · simp [pair_neg, h₀]
  · simp only [h₀, ↓reduceIte]
    have hp : ospPairing n m (wAdd w α) α = ospPairing n m w α := by
      rw [pair_add, hα, Int.add_zero]
    refine ⟨hp, ?_⟩
    have hn : ospPairing n m (wAdd w α) (wNeg α) ≠ 0 := by
      rw [pair_neg, hp]
      omega
    rw [if_neg hn]
    apply Prod.ext
    · funext a; simp only [wAdd, wNeg]; omega
    · funext c; simp only [wAdd, wNeg]; omega

private theorem rank_one (m : Nat) (c : Fin m) (w : Weight 1 m) :
    let z : Fin 1 := ⟨0, by decide⟩
    let α := oddRoot 1 m z c
    ospPairing 1 m w α = -(w.1 z + w.2 c) ∧
    (oddReflect 1 m α w).1 z + (oddReflect 1 m α w).2 c = w.1 z + w.2 c ∧
    (w.1 z + w.2 c = 0 ↔ oddReflect 1 m α w = w) := by
  intro z α
  have hp : ospPairing 1 m w α = -(w.1 z + w.2 c) := root_pair z c w
  refine ⟨hp, ?_, ?_⟩
  · unfold oddReflect
    split
    · rfl
    · simp only [wAdd, α, oddRoot, ↓reduceIte]
      omega
  · unfold oddReflect
    rw [hp]
    split
    · simp; omega
    · constructor
      · intro h; omega
      · intro h
        have hv := congrArg (fun x : Weight 1 m => x.1 z) h
        simp only [wAdd, α, oddRoot, ↓reduceIte] at hv
        omega

end OMA.OspProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_12479.main := by
  exact ⟨OspProof.bracket, OspProof.closed, OspProof.cartan, OspProof.isotropic,
    OspProof.reflect, OspProof.rank_one⟩
