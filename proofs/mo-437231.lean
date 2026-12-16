import OMAStatements.S_mo_437231
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi

open OMA.S_mo_437231

namespace RootProof

variable {r l : Nat} {D : RootDatum r l}

private theorem sumSub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

private theorem sumMul {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih, Int.mul_add]

private theorem comm (x y : Fin r → Int) : pair x y = pair y x :=
  congrArg finSum (funext fun i => Int.mul_comm (x i) (y i))

private theorem subR (x y z : Fin r → Int) :
    pair x (vecSub y z) = pair x y - pair x z := by
  simp only [pair, vecSub, Int.mul_sub, sumSub]

private theorem mulR (x : Fin r → Int) (c : Int) (y : Fin r → Int) :
    pair x (vecSmul c y) = c * pair x y := by
  unfold pair vecSmul
  rw [← sumMul]
  exact congrArg finSum (funext fun i => Int.mul_left_comm (x i) c (y i))

private theorem dual (i : Fin l) (b x : Fin r → Int) :
    pair b (weylRefl D i x) = pair (weylDualRefl D i b) x := by
  unfold weylRefl weylDualRefl
  rw [subR, mulR, comm (vecSub _ _), subR, mulR, comm x b, comm x (D.alpha i),
    Int.mul_comm]

private theorem flipPair (i : Fin l) (x : Fin r → Int) :
    pair (D.alpha i) (weylRefl D i x) = -pair (D.alpha i) x := by
  unfold weylRefl
  rw [subR, mulR, D.pair_diag]
  omega

private theorem invol (i : Fin l) (x : Fin r → Int) :
    weylRefl D i (weylRefl D i x) = x := by
  rw [weylRefl, flipPair]
  funext k
  simp only [weylRefl, vecSub, vecSmul, Int.neg_mul]
  omega

private theorem linear (i : Fin l) (x y : Fin r → Int) (c : Int) :
    weylRefl D i (vecSub x (vecSmul c y)) =
      vecSub (weylRefl D i x) (vecSmul c (weylRefl D i y)) := by
  unfold weylRefl
  rw [subR, mulR]
  funext k
  simp only [vecSub, vecSmul, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  omega

-- Follow a positive root until a simple reflection can be deleted.
private theorem shorten (R : FiniteRootSystem D) (x : Fin r → Int) (hx : IsDom D x)
    (w : List (Fin l)) (b : Fin r → Int) (hb : R.isPos b = true)
    (hn : pair b (weylAct D w x) < 0) :
    ∃ t : List (Fin l), t.length < w.length ∧
      weylAct D t x = vecSub (weylAct D w x)
        (vecSmul (pair b (weylAct D w x)) (R.coroot b)) := by
  induction w generalizing b with
  | nil => exact False.elim ((Int.not_lt_of_ge (R.pos_nonneg_dom b x hb hx)) hn)
  | cons i w ih =>
    simp only [weylAct] at hn ⊢
    by_cases e : b = D.alpha i
    · subst b
      rw [R.coroot_simple]
      exact ⟨w, Nat.lt_succ_self _, (invol (D := D) i _).symm⟩
    rw [dual] at hn
    obtain ⟨t, ht, he⟩ := ih _ (R.refl_pos_other i b hb e) hn
    refine ⟨i :: t, Nat.succ_lt_succ ht, ?_⟩
    rw [weylAct, he, linear, R.coroot_refl i b (.inl hb), invol, dual]

private theorem uniqueDom (R : FiniteRootSystem D) (w : List (Fin l)) (x : Fin r → Int)
    (hx : IsDom D x) (hy : IsDom D (weylAct D w x)) : weylAct D w x = x := by
  induction h : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases w with
    | nil => rfl
    | cons i w =>
      have hi := hy i
      rw [weylAct, flipPair] at hi
      obtain ⟨t, ht, he⟩ : ∃ t : List (Fin l), t.length < n ∧
          weylAct D t x = weylAct D (i :: w) x := by
        by_cases hz : pair (D.alpha i) (weylAct D w x) = 0
        · refine ⟨w, by simp at h; omega, ?_⟩
          funext k
          simp [weylAct, weylRefl, vecSub, vecSmul, hz]
        obtain ⟨t, ht, he⟩ := shorten R x hx w _ (R.alpha_pos i) (by omega)
        rw [R.coroot_simple] at he
        exact ⟨t, by simp at h; omega, he⟩
      rw [← he] at hy ⊢
      exact ih _ ht t hy rfl

private theorem labels (E : RootDatum r l) (x y : Fin r → Int) :
    dynkinLabel E x = dynkinLabel E y ↔ IsCentral E (vecSub x y) := by
  simp only [funext_iff, dynkinLabel, IsCentral, subR, sub_eq_zero]

private theorem conjEq (R : FiniteRootSystem D) {x y : Fin r → Int}
    (hx : IsDom D x) (hy : IsDom D y) (h : WConjugate D x y) : y = x := by
  obtain ⟨w, rfl⟩ := h
  exact uniqueDom R w x hx hy

private theorem criterion (R : FiniteRootSystem D) (hs : IsSemisimple D)
    (x y : Fin r → Int) (hx : IsDom D x) (hy : IsDom D y) :
    WConjugate D x y ↔ dynkinLabel D x = dynkinLabel D y := by
  constructor
  · intro h
    rw [conjEq R hx hy h]
  · intro h
    have hz := hs _ ((labels D x y).mp h)
    refine ⟨[], ?_⟩
    change x = y
    funext i
    exact sub_eq_zero.mp (congrFun hz i)

private theorem act_append (E : RootDatum r l) (w t : List (Fin l)) (x : Fin r → Int) :
    weylAct E (w ++ t) x = weylAct E w (weylAct E t x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, weylAct, ih]

private theorem pair2 (x y : Fin 2 → Int) :
    pair x y = x 0 * y 0 + x 1 * y 1 := by
  change 0 + x 0 * y 0 + x 1 * y 1 = _
  omega

private theorem reach (E : RootDatum 2 2) (f : (Fin 2 → Int) → Nat)
    (step : ∀ x i, pair (E.alpha i) x < 0 → f (weylRefl E i x) < f x)
    (x : Fin 2 → Int) : ∃ w, IsDom E (weylAct E w x) := by
  induction hn : f x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : IsDom E x
    · exact ⟨[], h⟩
    unfold IsDom at h
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    have lt := step x i (by omega)
    rw [hn] at lt
    obtain ⟨w, hw⟩ := ih _ lt _ rfl
    exact ⟨w ++ [i], by rw [act_append]; exact hw⟩

private theorem slReach (x : Fin 2 → Int) : ∃ w, IsDom sl3Datum (weylAct sl3Datum w x) := by
  refine reach sl3Datum (fun v =>
    (v 1 - 2 * v 0).toNat + (v 0 - 2 * v 1).toNat + (-v 0 - v 1).toNat) ?_ x
  intro v i h
  fin_cases i <;>
    simp [weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2] at h ⊢ <;> omega

private theorem gReach (x : Fin 2 → Int) : ∃ w, IsDom g2Datum (weylAct g2Datum w x) := by
  refine reach g2Datum (fun v =>
    (3 * v 1 - 2 * v 0).toNat + (v 0 - 2 * v 1).toNat + (v 1 - v 0).toNat +
      (v 0 - 3 * v 1).toNat + (-v 1).toNat + (-v 0).toNat) ?_ x
  intro v i h
  fin_cases i <;>
    simp [weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2] at h ⊢ <;> omega

private theorem twoExt {x y : Fin 2 → Int} (h : x 0 = y 0) (k : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h
  · exact k

private theorem signs {p : (Fin 2 → Int) → Bool} {b : Fin 2 → Int}
    (h : p b = true ∨ p (vecNeg b) = true) :
    ∃ c, p c = true ∧ (b = c ∨ b = vecNeg c) := by
  rcases h with hp | hn
  · exact ⟨b, hp, .inl rfl⟩
  · exact ⟨vecNeg b, hn, .inr (by funext i; simp [vecNeg])⟩

private def glRoots : FiniteRootSystem gl2Datum where
  isPos b := decide (b = vec2 1 (-1))
  coroot b := b
  coroot_simple _ := rfl
  coroot_refl i b _ := by
    unfold weylDualRefl weylRefl
    rw [comm]
    rfl
  alpha_pos _ := by rfl
  pos_nonneg_dom b x h hx := by
    rw [of_decide_eq_true h]
    exact hx 0
  pos_neg_disjoint b h := by
    rw [of_decide_eq_true h]
    decide
  refl_pos_other _ _ h ne := (ne (of_decide_eq_true h)).elim

private def slPos (b : Fin 2 → Int) : Bool :=
  decide (b ∈ [vec2 2 (-1), vec2 (-1) 2, vec2 1 1])

private def slCoroot (b : Fin 2 → Int) : Fin 2 → Int :=
  vec2 ((2 * b 0 + b 1) / 3) ((b 0 + 2 * b 1) / 3)

private def slRoots : FiniteRootSystem sl3Datum where
  isPos := slPos
  coroot := slCoroot
  coroot_simple i := by fin_cases i <;> exact twoExt rfl rfl
  coroot_refl i b h := by
    obtain ⟨c, hc, rfl | rfl⟩ := signs h <;>
      simp [slPos] at hc <;> rcases hc with rfl | rfl | rfl <;>
      fin_cases i <;> exact twoExt rfl rfl
  alpha_pos i := by fin_cases i <;> rfl
  pos_nonneg_dom b x h hx := by
    have h0 := hx 0
    have h1 := hx 1
    simp [slPos] at h
    rcases h with rfl | rfl | rfl <;>
      simp [pair2, sl3Datum, vec2] at h0 h1 ⊢ <;> omega
  pos_neg_disjoint b h := by
    simp [slPos] at h
    rcases h with rfl | rfl | rfl <;> rfl
  refl_pos_other i b h ne := by
    simp [slPos] at h
    rcases h with rfl | rfl | rfl <;> fin_cases i <;>
      first | exact (ne rfl).elim | rfl

private def gPos (b : Fin 2 → Int) : Bool :=
  decide (b ∈ [vec2 2 (-3), vec2 (-1) 2, vec2 1 (-1), vec2 (-1) 3, vec2 0 1, vec2 1 0])

private def gCoroot (b : Fin 2 → Int) : Fin 2 → Int :=
  let d : Int := if b 1 % 3 = 0 then 3 else 1
  vec2 (3 * (2 * b 0 + b 1) / d) ((3 * b 0 + 2 * b 1) / d)

private def gRoots : FiniteRootSystem g2Datum where
  isPos := gPos
  coroot := gCoroot
  coroot_simple i := by fin_cases i <;> exact twoExt rfl rfl
  coroot_refl i b h := by
    obtain ⟨c, hc, rfl | rfl⟩ := signs h <;>
      simp [gPos] at hc <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases i <;> exact twoExt rfl rfl
  alpha_pos i := by fin_cases i <;> rfl
  pos_nonneg_dom b x h hx := by
    have h0 := hx 0
    have h1 := hx 1
    simp [gPos] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [pair2, g2Datum, vec2] at h0 h1 ⊢ <;> omega
  pos_neg_disjoint b h := by
    simp [gPos] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refl_pos_other i b h ne := by
    simp [gPos] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      first | exact (ne rfl).elim | rfl

private theorem rigid (σ : Fin 2 → Fin 2) (h : IsDiagramAut g2Datum σ) :
    ∀ i, σ i = i := by
  have off : ∀ i j, cartanEntry g2Datum i j = cartanEntry g2Datum 0 1 →
      i = 0 ∧ j = 1 := by decide
  obtain ⟨h0, h1⟩ := off _ _ (h.2.2 0 1)
  intro i
  fin_cases i
  · exact h0
  · exact h1

end RootProof

open RootProof

theorem OMA.solution : type_of% @OMA.S_mo_437231.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r l D ⟨R⟩
    exact ⟨uniqueDom R, labels D, criterion R⟩
  · have hx : IsDom gl2Datum (vec2 1 0) := by unfold IsDom; decide
    have hy : IsDom gl2Datum (vec2 2 1) := by unfold IsDom; decide
    refine ⟨⟨glRoots⟩, ?_, hx, hy, ?_, ?_⟩
    · intro hs
      have hc : IsCentral gl2Datum (vec2 1 1) := by unfold IsCentral; decide
      exact absurd (congrFun (hs _ hc) 0) (by decide)
    · funext i
      rfl
    · intro h
      exact absurd (congrFun (conjEq glRoots hx hy h) 0) (by decide)
  · have hx : IsDom sl3Datum (vec2 2 1) := by unfold IsDom; decide
    have hy : IsDom sl3Datum (vec2 1 2) := by unfold IsDom; decide
    have ha : IsDiagramAut sl3Datum sl3DiagAut := by unfold IsDiagramAut; decide
    refine ⟨⟨slRoots⟩, ?_, slReach, ha, hx, hy, ⟨sl3DiagAut, ha, ?_⟩, ?_⟩
    · intro x hc
      have h0 := hc 0
      have h1 := hc 1
      simp [pair2, sl3Datum, vec2] at h0 h1
      apply twoExt <;> unfold vecZero <;> omega
    · decide
    · intro h
      exact absurd (congrFun (conjEq slRoots hx hy h) 0) (by decide)
  · have hx : IsDom g2Datum (vec2 2 1) := by unfold IsDom; decide
    have hy : IsDom g2Datum (g2SpecialIsog (vec2 2 1)) := by unfold IsDom; decide
    refine ⟨⟨gRoots⟩, ?_, gReach, rigid, ?_, ?_, ?_, hx, hy, rfl, rfl, ?_⟩
    · intro x hc
      have h0 := hc 0
      have h1 := hc 1
      simp [pair2, g2Datum, vec2] at h0 h1
      apply twoExt <;> unfold vecZero <;> omega
    · intro x
      exact twoExt rfl rfl
    · intro x
      apply twoExt <;>
        simp [g2SpecialIsog, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2] <;> omega
    · intro x
      apply twoExt <;>
        simp [g2SpecialIsog, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2] <;> omega
    · intro h
      exact absurd (congrFun (conjEq gRoots hx hy h) 0) (by decide)
