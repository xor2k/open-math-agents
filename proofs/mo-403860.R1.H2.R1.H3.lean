import OMAReductions.R_mo_403860_R1_H2_R1

/-!
# Proof of `mo-403860.R1.H2.R1.H3`

We prove that `Turing.TM2ComputableInPolyTime id id` on `List Bool → List Bool` is closed under
1-bit tagged conditional composition: given polynomial-time TM2 machines for `prep` and `step`, we
construct a combined `FinTM2` that simulates `prep` on its disjoint stack space, pops the leading
tag bit of `prep s`, halts with empty output on `[]`, reverses twice to copy the tail directly to
the output stack on `false :: rest`, and reverses twice onto the input stack of `step` before
simulating `step` on `true :: rest`.

A static bound on the maximum number of `push` instructions per statement bounds `(prep s).length`
by a polynomial `L` in `s.length`, yielding a polynomial total runtime `P + 2 * L + 3 + Q ∘ L`.
-/

namespace MO403860H3Proof

open Turing StateTransition

private lemma iterate_bind_none {α : Type*} (f : α → Option α) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_bind_none f n

private lemma polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushCount q
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | load a q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · simp only [Bool.cond_false]
      exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [Bool.cond_true]
      exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [TM2.stepAux, pushCount]
  | halt =>
    simp [TM2.stepAux, pushCount]

private def maxPush (M : FinTM2) : ℕ :=
  letI : Fintype M.Λ := M.ΛFin
  Finset.univ.sup fun l : M.Λ => pushCount (M.m l)

private lemma pushCount_le_maxPush (M : FinTM2) (l : M.Λ) :
    pushCount (M.m l) ≤ maxPush M := by
  exact @Finset.le_sup ℕ M.Λ _ _ (@Finset.univ M.Λ M.ΛFin) (fun l : M.Λ => pushCount (M.m l)) l
    (@Finset.mem_univ M.Λ M.ΛFin l)

private lemma iterate_step_stk_length_le (M : FinTM2) (k : M.K) :
    ∀ (n : ℕ) (c c' : M.Cfg),
      (flip bind M.step)^[n] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + maxPush M * n
  | 0, c, c', h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; simp
  | n + 1, ⟨cl, cv, cs⟩, c', h => by
    rw [Function.iterate_succ_apply] at h
    cases cl with
    | none =>
      change (flip bind M.step)^[n] none = some c' at h
      rw [iterate_bind_none] at h
      exact absurd h (by simp)
    | some l =>
      change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) cv cs)) = some c' at h
      have ih := iterate_step_stk_length_le M k n (TM2.stepAux (M.m l) cv cs) c' h
      have h1 := stepAux_stk_length_le (M.m l) cv cs k
      have h2 := pushCount_le_maxPush M l
      have hmul : maxPush M * (n + 1) = maxPush M * n + maxPush M := by ring
      dsimp only
      omega

private abbrev CombK (M₁ M₂ : FinTM2) : Type := M₁.K ⊕ M₂.K ⊕ Unit

private def combΓ (M₁ M₂ : FinTM2) : CombK M₁ M₂ → Type
  | Sum.inl k => M₁.Γ k
  | Sum.inr (Sum.inl k) => M₂.Γ k
  | Sum.inr (Sum.inr ()) => Bool

private abbrev CombΛ (M₁ M₂ : FinTM2) : Type := M₁.Λ ⊕ M₂.Λ ⊕ Fin 5

private abbrev Combσ (M₁ M₂ : FinTM2) : Type := M₁.σ × M₂.σ × Option Bool

private abbrev lblDispatch : Fin 5 := 0
private abbrev lblRevFalse : Fin 5 := 1
private abbrev lblCopyToOut : Fin 5 := 2
private abbrev lblRevTrue : Fin 5 := 3
private abbrev lblCopyToIn2 : Fin 5 := 4

private def lift1 (M₁ M₂ : FinTM2) :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (combΓ M₁ M₂) (CombΛ M₁ M₂) (Combσ M₁ M₂)
  | .push k f q => .push (Sum.inl k) (fun st => f st.1) (lift1 M₁ M₂ q)
  | .peek k f q => .peek (Sum.inl k) (fun st o => (f st.1 o, st.2.1, st.2.2)) (lift1 M₁ M₂ q)
  | .pop k f q => .pop (Sum.inl k) (fun st o => (f st.1 o, st.2.1, st.2.2)) (lift1 M₁ M₂ q)
  | .load a q => .load (fun st => (a st.1, st.2.1, st.2.2)) (lift1 M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun st => f st.1) (lift1 M₁ M₂ q₁) (lift1 M₁ M₂ q₂)
  | .goto f => .goto (fun st => Sum.inl (f st.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr lblDispatch))

private def lift2 (M₁ M₂ : FinTM2) :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (combΓ M₁ M₂) (CombΛ M₁ M₂) (Combσ M₁ M₂)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun st => f st.2.1) (lift2 M₁ M₂ q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun st o => (st.1, f st.2.1 o, st.2.2)) (lift2 M₁ M₂ q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun st o => (st.1, f st.2.1 o, st.2.2)) (lift2 M₁ M₂ q)
  | .load a q => .load (fun st => (st.1, a st.2.1, st.2.2)) (lift2 M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun st => f st.2.1) (lift2 M₁ M₂ q₁) (lift2 M₁ M₂ q₂)
  | .goto f => .goto (fun st => Sum.inr (Sum.inl (f st.2.1)))
  | .halt => .halt

private def combProg {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step) :
    CombΛ P.tm Q.tm → TM2.Stmt (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
  | Sum.inl l => lift1 P.tm Q.tm (P.tm.m l)
  | Sum.inr (Sum.inl l) => lift2 P.tm Q.tm (Q.tm.m l)
  | Sum.inr (Sum.inr ⟨0, _⟩) =>
    .pop (Sum.inl P.tm.k₁) (fun st o => (st.1, st.2.1, o.map P.outputAlphabet))
      (.branch (fun st => st.2.2.isSome)
        (.branch (fun st => st.2.2.getD false)
          (.load (fun st => (st.1, st.2.1, none))
            (.goto (fun _ => Sum.inr (Sum.inr lblRevTrue))))
          (.load (fun st => (st.1, st.2.1, none))
            (.goto (fun _ => Sum.inr (Sum.inr lblRevFalse)))))
        .halt)
  | Sum.inr (Sum.inr ⟨1, _⟩) =>
    .pop (Sum.inl P.tm.k₁) (fun st o => (st.1, st.2.1, o.map P.outputAlphabet))
      (.branch (fun st => st.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun st => st.2.2.getD false)
          (.load (fun st => (st.1, st.2.1, none))
            (.goto (fun _ => Sum.inr (Sum.inr lblRevFalse)))))
        (.goto (fun _ => Sum.inr (Sum.inr lblCopyToOut))))
  | Sum.inr (Sum.inr ⟨2, _⟩) =>
    .pop (Sum.inr (Sum.inr ())) (fun st o => (st.1, st.2.1, o))
      (.branch (fun st => st.2.2.isSome)
        (.push (Sum.inr (Sum.inl Q.tm.k₁))
          (fun st => Q.outputAlphabet.invFun (st.2.2.getD false))
          (.load (fun st => (st.1, st.2.1, none))
            (.goto (fun _ => Sum.inr (Sum.inr lblCopyToOut)))))
        .halt)
  | Sum.inr (Sum.inr ⟨3, _⟩) =>
    .pop (Sum.inl P.tm.k₁) (fun st o => (st.1, st.2.1, o.map P.outputAlphabet))
      (.branch (fun st => st.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun st => st.2.2.getD false)
          (.load (fun st => (st.1, st.2.1, none))
            (.goto (fun _ => Sum.inr (Sum.inr lblRevTrue)))))
        (.goto (fun _ => Sum.inr (Sum.inr lblCopyToIn2))))
  | Sum.inr (Sum.inr ⟨4, _⟩) =>
    .pop (Sum.inr (Sum.inr ())) (fun st o => (st.1, st.2.1, o))
      (.branch (fun st => st.2.2.isSome)
        (.push (Sum.inr (Sum.inl Q.tm.k₀))
          (fun st => Q.inputAlphabet.invFun (st.2.2.getD false))
          (.load (fun st => (st.1, st.2.1, none))
            (.goto (fun _ => Sum.inr (Sum.inr lblCopyToIn2)))))
        (.goto (fun _ => Sum.inr (Sum.inl Q.tm.main))))

private abbrev combTM {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step) : FinTM2 where
  K := CombK P.tm Q.tm
  kDecidableEq := @instDecidableEqSum _ _ P.tm.kDecidableEq
    (@instDecidableEqSum _ _ Q.tm.kDecidableEq inferInstance)
  kFin := @instFintypeSum _ _ P.tm.kFin (@instFintypeSum _ _ Q.tm.kFin inferInstance)
  k₀ := Sum.inl P.tm.k₀
  k₁ := Sum.inr (Sum.inl Q.tm.k₁)
  Γ := combΓ P.tm Q.tm
  Λ := CombΛ P.tm Q.tm
  main := Sum.inl P.tm.main
  ΛFin := @instFintypeSum _ _ P.tm.ΛFin (@instFintypeSum _ _ Q.tm.ΛFin inferInstance)
  σ := Combσ P.tm Q.tm
  initialState := (P.tm.initialState, Q.tm.initialState, none)
  σFin := @instFintypeProd _ _ P.tm.σFin (@instFintypeProd _ _ Q.tm.σFin inferInstance)
  Γk₀Fin := P.tm.Γk₀Fin
  m := combProg P Q

private def embedStk1 (M₁ M₂ : FinTM2) (S : ∀ k, List (M₁.Γ k)) :
    ∀ k : CombK M₁ M₂, List (combΓ M₁ M₂ k)
  | Sum.inl k => S k
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ()) => []

private def embed1 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (c : P.tm.Cfg) : (combTM P Q).Cfg where
  l := match c.l with
    | some l => some (Sum.inl l)
    | none => some (Sum.inr (Sum.inr lblDispatch))
  var := (c.var, Q.tm.initialState, none)
  stk := embedStk1 P.tm Q.tm c.stk

private def embedStk2 (M₁ M₂ : FinTM2) (S : ∀ k, List (M₂.Γ k)) :
    ∀ k : CombK M₁ M₂, List (combΓ M₁ M₂ k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) => S k
  | Sum.inr (Sum.inr ()) => []

private def embed2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (c : Q.tm.Cfg) : (combTM P Q).Cfg where
  l := c.l.map (fun l => Sum.inr (Sum.inl l))
  var := (P.tm.initialState, c.var, none)
  stk := embedStk2 P.tm Q.tm c.stk

private lemma update_embedStk1 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (S : ∀ k, List (P.tm.Γ k)) (k : P.tm.K) (xs : List (P.tm.Γ k)) :
    @Function.update (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x)) (combTM P Q).kDecidableEq
      (embedStk1 P.tm Q.tm S) (Sum.inl k) xs =
    embedStk1 P.tm Q.tm
      (@Function.update P.tm.K (fun x => List (P.tm.Γ x)) P.tm.kDecidableEq S k xs) := by
  funext x
  rcases x with k' | k' | ⟨⟩
  · by_cases hk : k' = k
    · subst hk
      exact (@Function.update_self (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
        (combTM P Q).kDecidableEq (Sum.inl k') xs (embedStk1 P.tm Q.tm S)).trans
        (@Function.update_self P.tm.K (fun x => List (P.tm.Γ x)) P.tm.kDecidableEq k' xs S).symm
    · exact (@Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
        (combTM P Q).kDecidableEq (Sum.inl k') (Sum.inl k) (by simp [hk]) xs (embedStk1 P.tm Q.tm S)).trans
        (@Function.update_of_ne P.tm.K (fun x => List (P.tm.Γ x)) P.tm.kDecidableEq k' k hk xs S).symm
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inl k')) (Sum.inl k) (by simp) xs (embedStk1 P.tm Q.tm S)
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inr ())) (Sum.inl k) (by simp) xs (embedStk1 P.tm Q.tm S)

private lemma update_embedStk2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (S : ∀ k, List (Q.tm.Γ k)) (k : Q.tm.K) (xs : List (Q.tm.Γ k)) :
    @Function.update (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x)) (combTM P Q).kDecidableEq
      (embedStk2 P.tm Q.tm S) (Sum.inr (Sum.inl k)) xs =
    embedStk2 P.tm Q.tm
      (@Function.update Q.tm.K (fun x => List (Q.tm.Γ x)) Q.tm.kDecidableEq S k xs) := by
  funext x
  rcases x with k' | k' | ⟨⟩
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inl k') (Sum.inr (Sum.inl k)) (by simp) xs (embedStk2 P.tm Q.tm S)
  · by_cases hk : k' = k
    · subst hk
      exact (@Function.update_self (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
        (combTM P Q).kDecidableEq (Sum.inr (Sum.inl k')) xs (embedStk2 P.tm Q.tm S)).trans
        (@Function.update_self Q.tm.K (fun x => List (Q.tm.Γ x)) Q.tm.kDecidableEq k' xs S).symm
    · exact (@Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
        (combTM P Q).kDecidableEq (Sum.inr (Sum.inl k')) (Sum.inr (Sum.inl k)) (by simp [hk])
        xs (embedStk2 P.tm Q.tm S)).trans
        (@Function.update_of_ne Q.tm.K (fun x => List (Q.tm.Γ x)) Q.tm.kDecidableEq k' k hk xs S).symm
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl k)) (by simp)
      xs (embedStk2 P.tm Q.tm S)

private lemma stepAux_lift1 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (q : TM2.Stmt P.tm.Γ P.tm.Λ P.tm.σ)
    (v : P.tm.σ) (S : ∀ k, List (P.tm.Γ k)) :
    @TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
      (combTM P Q).kDecidableEq (lift1 P.tm Q.tm q) (v, Q.tm.initialState, none)
      (embedStk1 P.tm Q.tm S) =
    embed1 P Q (@TM2.stepAux P.tm.K P.tm.Γ P.tm.Λ P.tm.σ P.tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    exact (congrArg
      (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
        (combTM P Q).kDecidableEq (lift1 P.tm Q.tm q) (v, Q.tm.initialState, none))
      (update_embedStk1 P Q S k (f v :: S k))).trans
      (ih v (@Function.update P.tm.K (fun x => List (P.tm.Γ x)) P.tm.kDecidableEq S k (f v :: S k)))
  | peek k f q ih =>
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    exact (congrArg
      (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
        (combTM P Q).kDecidableEq (lift1 P.tm Q.tm q) (f v (S k).head?, Q.tm.initialState, none))
      (update_embedStk1 P Q S k (S k).tail)).trans
      (ih (f v (S k).head?)
        (@Function.update P.tm.K (fun x => List (P.tm.Γ x)) P.tm.kDecidableEq S k (S k).tail))
  | load a q ih =>
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift1, TM2.stepAux]
    cases f v
    · simp only [Bool.cond_false]; exact ih₂ v S
    · simp only [Bool.cond_true]; exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma stepAux_lift2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (q : TM2.Stmt Q.tm.Γ Q.tm.Λ Q.tm.σ)
    (v : Q.tm.σ) (S : ∀ k, List (Q.tm.Γ k)) :
    @TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
      (combTM P Q).kDecidableEq (lift2 P.tm Q.tm q) (P.tm.initialState, v, none)
      (embedStk2 P.tm Q.tm S) =
    embed2 P Q (@TM2.stepAux Q.tm.K Q.tm.Γ Q.tm.Λ Q.tm.σ Q.tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    exact (congrArg
      (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
        (combTM P Q).kDecidableEq (lift2 P.tm Q.tm q) (P.tm.initialState, v, none))
      (update_embedStk2 P Q S k (f v :: S k))).trans
      (ih v (@Function.update Q.tm.K (fun x => List (Q.tm.Γ x)) Q.tm.kDecidableEq S k (f v :: S k)))
  | peek k f q ih =>
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    exact (congrArg
      (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
        (combTM P Q).kDecidableEq (lift2 P.tm Q.tm q) (P.tm.initialState, f v (S k).head?, none))
      (update_embedStk2 P Q S k (S k).tail)).trans
      (ih (f v (S k).head?)
        (@Function.update Q.tm.K (fun x => List (Q.tm.Γ x)) Q.tm.kDecidableEq S k (S k).tail))
  | load a q ih =>
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift2, TM2.stepAux]
    cases f v
    · simp only [Bool.cond_false]; exact ih₂ v S
    · simp only [Bool.cond_true]; exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma sim1 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step) :
    ∀ (n : ℕ) (c c' : P.tm.Cfg),
      (flip bind P.tm.step)^[n] (some c) = some c' →
      (flip bind (combTM P Q).step)^[n] (some (embed1 P Q c)) = some (embed1 P Q c')
  | 0, c, c', h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; rfl
  | n + 1, ⟨cl, cv, cs⟩, c', h => by
    rw [Function.iterate_succ_apply] at h ⊢
    cases cl with
    | none =>
      change (flip bind P.tm.step)^[n] none = some c' at h
      rw [iterate_bind_none] at h
      exact absurd h (by simp)
    | some l =>
      change (flip bind P.tm.step)^[n]
        (some (@TM2.stepAux P.tm.K P.tm.Γ P.tm.Λ P.tm.σ P.tm.kDecidableEq (P.tm.m l) cv cs)) =
        some c' at h
      have hstepC : flip bind (combTM P Q).step (some (embed1 P Q ⟨some l, cv, cs⟩)) =
          some (embed1 P Q (@TM2.stepAux P.tm.K P.tm.Γ P.tm.Λ P.tm.σ P.tm.kDecidableEq (P.tm.m l) cv cs)) :=
        congrArg some (stepAux_lift1 P Q (P.tm.m l) cv cs)
      rw [hstepC]
      exact sim1 P Q n _ c' h

private lemma sim2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step) :
    ∀ (n : ℕ) (c c' : Q.tm.Cfg),
      (flip bind Q.tm.step)^[n] (some c) = some c' →
      (flip bind (combTM P Q).step)^[n] (some (embed2 P Q c)) = some (embed2 P Q c')
  | 0, c, c', h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; rfl
  | n + 1, ⟨cl, cv, cs⟩, c', h => by
    rw [Function.iterate_succ_apply] at h ⊢
    cases cl with
    | none =>
      change (flip bind Q.tm.step)^[n] none = some c' at h
      rw [iterate_bind_none] at h
      exact absurd h (by simp)
    | some l =>
      change (flip bind Q.tm.step)^[n]
        (some (@TM2.stepAux Q.tm.K Q.tm.Γ Q.tm.Λ Q.tm.σ Q.tm.kDecidableEq (Q.tm.m l) cv cs)) =
        some c' at h
      have hstepC : flip bind (combTM P Q).step (some (embed2 P Q ⟨some l, cv, cs⟩)) =
          some (embed2 P Q (@TM2.stepAux Q.tm.K Q.tm.Γ Q.tm.Λ Q.tm.σ Q.tm.kDecidableEq (Q.tm.m l) cv cs)) :=
        congrArg some (stepAux_lift2 P Q (Q.tm.m l) cv cs)
      rw [hstepC]
      exact sim2 P Q n _ c' h

private def stk1Tmp {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (P.tm.Γ P.tm.k₁)) (tmp : List Bool) :
    ∀ k : CombK P.tm Q.tm, List (combΓ P.tm Q.tm k)
  | Sum.inl k =>
    @dite (List (P.tm.Γ k)) (k = P.tm.k₁) (P.tm.kDecidableEq k P.tm.k₁)
      (fun h => by rw [h]; exact xs) (fun _ => [])
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ()) => tmp

private def stkTmp2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (k₂ : Q.tm.K) (zs : List (Q.tm.Γ k₂)) (tmp : List Bool) :
    ∀ k : CombK P.tm Q.tm, List (combΓ P.tm Q.tm k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) =>
    @dite (List (Q.tm.Γ k)) (k = k₂) (Q.tm.kDecidableEq k k₂)
      (fun h => by rw [h]; exact zs) (fun _ => [])
  | Sum.inr (Sum.inr ()) => tmp

private lemma stk1Tmp_k1 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (P.tm.Γ P.tm.k₁)) (tmp : List Bool) :
    stk1Tmp P Q xs tmp (Sum.inl P.tm.k₁) = xs :=
  dif_pos rfl

private lemma stkTmp2_k2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (k₂ : Q.tm.K) (zs : List (Q.tm.Γ k₂)) (tmp : List Bool) :
    stkTmp2 P Q k₂ zs tmp (Sum.inr (Sum.inl k₂)) = zs :=
  dif_pos rfl

private lemma stepAux_pop_eq {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (f : σ → Option (Γ k) → σ) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ j, List (Γ j)) {L : List (Γ k)} (hL : S k = L) :
    TM2.stepAux (.pop k f q) v S =
      TM2.stepAux q (f v L.head?) (Function.update S k L.tail) := by
  simp only [TM2.stepAux, hL]

private lemma update_stk1Tmp_inl {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs xs' : List (P.tm.Γ P.tm.k₁)) (tmp : List Bool) :
    @Function.update (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x)) (combTM P Q).kDecidableEq
      (stk1Tmp P Q xs tmp) (Sum.inl P.tm.k₁) xs' = stk1Tmp P Q xs' tmp := by
  funext x
  rcases x with k | k | ⟨⟩
  · by_cases hk : k = P.tm.k₁
    · subst hk
      exact (@Function.update_self (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
        (combTM P Q).kDecidableEq (Sum.inl P.tm.k₁) xs' (stk1Tmp P Q xs tmp)).trans
        (stk1Tmp_k1 P Q xs' tmp).symm
    · have h1 := @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
        (combTM P Q).kDecidableEq (Sum.inl k) (Sum.inl P.tm.k₁) (by simp [hk]) xs'
        (stk1Tmp P Q xs tmp)
      have h2 : stk1Tmp P Q xs tmp (Sum.inl k) = [] := dif_neg hk
      have h3 : stk1Tmp P Q xs' tmp (Sum.inl k) = [] := dif_neg hk
      exact h1.trans (h2.trans h3.symm)
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inl k)) (Sum.inl P.tm.k₁) (by simp) xs'
      (stk1Tmp P Q xs tmp)
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inr ())) (Sum.inl P.tm.k₁) (by simp) xs'
      (stk1Tmp P Q xs tmp)

private lemma update_stk1Tmp_tmp {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (P.tm.Γ P.tm.k₁)) (tmp tmp' : List Bool) :
    @Function.update (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x)) (combTM P Q).kDecidableEq
      (stk1Tmp P Q xs tmp) (Sum.inr (Sum.inr ())) tmp' = stk1Tmp P Q xs tmp' := by
  funext x
  rcases x with k | k | ⟨⟩
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inl k) (Sum.inr (Sum.inr ())) (by simp) tmp'
      (stk1Tmp P Q xs tmp)
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr ())) (by simp) tmp'
      (stk1Tmp P Q xs tmp)
  · exact @Function.update_self (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inr ())) tmp' (stk1Tmp P Q xs tmp)

private lemma update_stkTmp2_tmp {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (k₂ : Q.tm.K) (zs : List (Q.tm.Γ k₂)) (tmp tmp' : List Bool) :
    @Function.update (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x)) (combTM P Q).kDecidableEq
      (stkTmp2 P Q k₂ zs tmp) (Sum.inr (Sum.inr ())) tmp' = stkTmp2 P Q k₂ zs tmp' := by
  funext x
  rcases x with k | k | ⟨⟩
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inl k) (Sum.inr (Sum.inr ())) (by simp) tmp'
      (stkTmp2 P Q k₂ zs tmp)
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr ())) (by simp) tmp'
      (stkTmp2 P Q k₂ zs tmp)
  · exact @Function.update_self (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inr ())) tmp' (stkTmp2 P Q k₂ zs tmp)

private lemma update_stkTmp2_inr {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (k₂ : Q.tm.K) (zs zs' : List (Q.tm.Γ k₂)) (tmp : List Bool) :
    @Function.update (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x)) (combTM P Q).kDecidableEq
      (stkTmp2 P Q k₂ zs tmp) (Sum.inr (Sum.inl k₂)) zs' = stkTmp2 P Q k₂ zs' tmp := by
  funext x
  rcases x with k | k | ⟨⟩
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inl k) (Sum.inr (Sum.inl k₂)) (by simp) zs'
      (stkTmp2 P Q k₂ zs tmp)
  · by_cases hk : k = k₂
    · subst hk
      exact (@Function.update_self (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
        (combTM P Q).kDecidableEq (Sum.inr (Sum.inl k)) zs' (stkTmp2 P Q k zs tmp)).trans
        (stkTmp2_k2 P Q k zs' tmp).symm
    · have h1 := @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
        (combTM P Q).kDecidableEq (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k₂)) (by simp [hk]) zs'
        (stkTmp2 P Q k₂ zs tmp)
      have h2 : stkTmp2 P Q k₂ zs tmp (Sum.inr (Sum.inl k)) = [] := dif_neg hk
      have h3 : stkTmp2 P Q k₂ zs' tmp (Sum.inr (Sum.inl k)) = [] := dif_neg hk
      exact h1.trans (h2.trans h3.symm)
  · exact @Function.update_of_ne (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
      (combTM P Q).kDecidableEq (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl k₂)) (by simp) zs'
      (stkTmp2 P Q k₂ zs tmp)

private lemma stk1Tmp_nil_eq_stkTmp2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (k₂ : Q.tm.K) (tmp : List Bool) :
    stk1Tmp P Q [] tmp = stkTmp2 P Q k₂ [] tmp := by
  funext x
  rcases x with k | k | ⟨⟩
  · by_cases hk : k = P.tm.k₁
    · subst hk; exact stk1Tmp_k1 P Q [] tmp
    · exact dif_neg hk
  · by_cases hk : k = k₂
    · subst hk; exact (stkTmp2_k2 P Q k [] tmp).symm
    · have h : stkTmp2 P Q k₂ [] tmp (Sum.inr (Sum.inl k)) = [] := dif_neg hk
      exact h.symm
  · rfl

private lemma embed1_initList {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (P.tm.Γ P.tm.k₀)) :
    embed1 P Q (initList P.tm xs) = initList (combTM P Q) xs := by
  simp only [embed1, initList]
  congr 1
  funext x
  rcases x with k | k | ⟨⟩
  · by_cases hk : k = P.tm.k₀
    · subst hk
      have h1 : @dite (List (P.tm.Γ P.tm.k₀)) (P.tm.k₀ = P.tm.k₀) (P.tm.kDecidableEq P.tm.k₀ P.tm.k₀)
          (fun h => by rw [h]; exact xs) (fun _ => []) = xs := dif_pos rfl
      have h2 : @dite (List (combΓ P.tm Q.tm (Sum.inl P.tm.k₀))) (Sum.inl P.tm.k₀ = Sum.inl P.tm.k₀)
          ((combTM P Q).kDecidableEq (Sum.inl P.tm.k₀) (Sum.inl P.tm.k₀))
          (fun h => by rw [h]; exact xs) (fun _ => []) = xs := dif_pos rfl
      exact h1.trans h2.symm
    · have h1 : @dite (List (P.tm.Γ k)) (k = P.tm.k₀) (P.tm.kDecidableEq k P.tm.k₀)
          (fun h => by rw [h]; exact xs) (fun _ => []) = [] := dif_neg hk
      have h2 : @dite (List (combΓ P.tm Q.tm (Sum.inl k))) (Sum.inl k = Sum.inl P.tm.k₀)
          ((combTM P Q).kDecidableEq (Sum.inl k) (Sum.inl P.tm.k₀))
          (fun h => by rw [h]; exact xs) (fun _ => []) = [] := dif_neg (by simp [hk])
      exact h1.trans h2.symm
  · have h2 : @dite (List (combΓ P.tm Q.tm (Sum.inr (Sum.inl k))))
        (Sum.inr (Sum.inl k) = Sum.inl P.tm.k₀)
        ((combTM P Q).kDecidableEq (Sum.inr (Sum.inl k)) (Sum.inl P.tm.k₀))
        (fun h => by rw [h]; exact xs) (fun _ => []) = [] := dif_neg (by simp)
    exact h2.symm
  · have h2 : @dite (List (combΓ P.tm Q.tm (Sum.inr (Sum.inr ()))))
        (Sum.inr (Sum.inr ()) = Sum.inl P.tm.k₀)
        ((combTM P Q).kDecidableEq (Sum.inr (Sum.inr ())) (Sum.inl P.tm.k₀))
        (fun h => by rw [h]; exact xs) (fun _ => []) = [] := dif_neg (by simp)
    exact h2.symm

private lemma embed1_haltList {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (P.tm.Γ P.tm.k₁)) :
    embed1 P Q (haltList P.tm xs) =
      ⟨some (Sum.inr (Sum.inr lblDispatch)), (P.tm.initialState, Q.tm.initialState, none),
        stk1Tmp P Q xs []⟩ := by
  simp only [embed1, haltList]
  congr 1
  funext x
  rcases x with k | k | ⟨⟩
  · rfl
  · rfl
  · rfl

private lemma embed2_initList {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (Q.tm.Γ Q.tm.k₀)) :
    embed2 P Q (initList Q.tm xs) =
      ⟨some (Sum.inr (Sum.inl Q.tm.main)), (P.tm.initialState, Q.tm.initialState, none),
        stkTmp2 P Q Q.tm.k₀ xs []⟩ := by
  simp only [embed2, initList]
  congr 1
  funext x
  rcases x with k | k | ⟨⟩
  · rfl
  · rfl
  · rfl

private lemma embed2_haltList {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (Q.tm.Γ Q.tm.k₁)) :
    embed2 P Q (haltList Q.tm xs) = haltList (combTM P Q) xs := by
  simp only [embed2, haltList, Option.map_none]
  congr 1
  funext x
  rcases x with k | k | ⟨⟩
  · have h2 : @dite (List (combΓ P.tm Q.tm (Sum.inl k)))
        (Sum.inl k = Sum.inr (Sum.inl Q.tm.k₁))
        ((combTM P Q).kDecidableEq (Sum.inl k) (Sum.inr (Sum.inl Q.tm.k₁)))
        (fun h => by rw [h]; exact xs) (fun _ => []) = [] := dif_neg (by simp)
    exact h2.symm
  · by_cases hk : k = Q.tm.k₁
    · subst hk
      have h1 : @dite (List (Q.tm.Γ Q.tm.k₁)) (Q.tm.k₁ = Q.tm.k₁) (Q.tm.kDecidableEq Q.tm.k₁ Q.tm.k₁)
          (fun h => by rw [h]; exact xs) (fun _ => []) = xs := dif_pos rfl
      have h2 : @dite (List (combΓ P.tm Q.tm (Sum.inr (Sum.inl Q.tm.k₁))))
          (Sum.inr (Sum.inl Q.tm.k₁) = Sum.inr (Sum.inl Q.tm.k₁))
          ((combTM P Q).kDecidableEq (Sum.inr (Sum.inl Q.tm.k₁)) (Sum.inr (Sum.inl Q.tm.k₁)))
          (fun h => by rw [h]; exact xs) (fun _ => []) = xs := dif_pos rfl
      exact h1.trans h2.symm
    · have h1 : @dite (List (Q.tm.Γ k)) (k = Q.tm.k₁) (Q.tm.kDecidableEq k Q.tm.k₁)
          (fun h => by rw [h]; exact xs) (fun _ => []) = [] := dif_neg hk
      have h2 : @dite (List (combΓ P.tm Q.tm (Sum.inr (Sum.inl k))))
          (Sum.inr (Sum.inl k) = Sum.inr (Sum.inl Q.tm.k₁))
          ((combTM P Q).kDecidableEq (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl Q.tm.k₁)))
          (fun h => by rw [h]; exact xs) (fun _ => []) = [] := dif_neg (by simp [hk])
      exact h1.trans h2.symm
  · have h2 : @dite (List (combΓ P.tm Q.tm (Sum.inr (Sum.inr ()))))
        (Sum.inr (Sum.inr ()) = Sum.inr (Sum.inl Q.tm.k₁))
        ((combTM P Q).kDecidableEq (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl Q.tm.k₁)))
        (fun h => by rw [h]; exact xs) (fun _ => []) = [] := dif_neg (by simp)
    exact h2.symm

private lemma haltList_eq_stkTmp2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (Q.tm.Γ Q.tm.k₁)) :
    (⟨none, (P.tm.initialState, Q.tm.initialState, none), stkTmp2 P Q Q.tm.k₁ xs []⟩ : (combTM P Q).Cfg) =
      haltList (combTM P Q) xs := by
  rw [← embed2_haltList P Q xs]
  simp only [embed2, haltList, Option.map_none]
  congr 1
  funext x
  rcases x with k | k | ⟨⟩
  · rfl
  · rfl
  · rfl

private lemma step_revFalse_nil {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (tmp : List Bool) :
    flip bind (combTM P Q).step
      (some ⟨some (Sum.inr (Sum.inr lblRevFalse)),
        (P.tm.initialState, Q.tm.initialState, none), stk1Tmp P Q [] tmp⟩) =
    some ⟨some (Sum.inr (Sum.inr lblCopyToOut)),
      (P.tm.initialState, Q.tm.initialState, none), stk1Tmp P Q [] tmp⟩ := by
  change some (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
    (combTM P Q).kDecidableEq (combProg P Q (Sum.inr (Sum.inr lblRevFalse)))
    (P.tm.initialState, Q.tm.initialState, none) (stk1Tmp P Q [] tmp)) = _
  dsimp only [combProg, lblRevFalse]
  rw [@stepAux_pop_eq (CombK P.tm Q.tm) (combTM P Q).kDecidableEq (combΓ P.tm Q.tm)
    (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm) (Sum.inl P.tm.k₁) _ _ _ _ ([] : List (P.tm.Γ P.tm.k₁))
    (stk1Tmp_k1 P Q [] tmp)]
  exact congrArg (fun S => (some ⟨some (Sum.inr (Sum.inr lblCopyToOut)),
    (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg))
    (update_stk1Tmp_inl P Q [] [] tmp)

private lemma step_revFalse_cons {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (x : P.tm.Γ P.tm.k₁) (xs : List (P.tm.Γ P.tm.k₁)) (tmp : List Bool) :
    flip bind (combTM P Q).step
      (some ⟨some (Sum.inr (Sum.inr lblRevFalse)),
        (P.tm.initialState, Q.tm.initialState, none), stk1Tmp P Q (x :: xs) tmp⟩) =
    some ⟨some (Sum.inr (Sum.inr lblRevFalse)),
      (P.tm.initialState, Q.tm.initialState, none),
      stk1Tmp P Q xs (P.outputAlphabet x :: tmp)⟩ := by
  change some (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
    (combTM P Q).kDecidableEq (combProg P Q (Sum.inr (Sum.inr lblRevFalse)))
    (P.tm.initialState, Q.tm.initialState, none) (stk1Tmp P Q (x :: xs) tmp)) = _
  dsimp only [combProg, lblRevFalse]
  rw [@stepAux_pop_eq (CombK P.tm Q.tm) (combTM P Q).kDecidableEq (combΓ P.tm Q.tm)
    (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm) (Sum.inl P.tm.k₁) _ _ _ _ (x :: xs)
    (stk1Tmp_k1 P Q (x :: xs) tmp)]
  have h1 := update_stk1Tmp_inl P Q (x :: xs) xs tmp
  have h2 : @Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
      (combTM P Q).kDecidableEq
      (@Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
        (combTM P Q).kDecidableEq (stk1Tmp P Q (x :: xs) tmp) (Sum.inl P.tm.k₁) xs)
      (Sum.inr (Sum.inr ()))
      (P.outputAlphabet x ::
        (@Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
          (combTM P Q).kDecidableEq (stk1Tmp P Q (x :: xs) tmp) (Sum.inl P.tm.k₁) xs)
          (Sum.inr (Sum.inr ()))) =
      stk1Tmp P Q xs (P.outputAlphabet x :: tmp) := by
    rw [h1]
    exact update_stk1Tmp_tmp P Q xs tmp (P.outputAlphabet x :: tmp)
  exact congrArg (fun S => (some ⟨some (Sum.inr (Sum.inr lblRevFalse)),
    (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg)) h2

private lemma eval_revFalse {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (P.tm.Γ P.tm.k₁)) :
    ∀ tmp : List Bool,
      (flip bind (combTM P Q).step)^[xs.length + 1]
        (some ⟨some (Sum.inr (Sum.inr lblRevFalse)),
          (P.tm.initialState, Q.tm.initialState, none), stk1Tmp P Q xs tmp⟩) =
      some ⟨some (Sum.inr (Sum.inr lblCopyToOut)),
        (P.tm.initialState, Q.tm.initialState, none),
        stk1Tmp P Q [] ((xs.map P.outputAlphabet).reverse ++ tmp)⟩ := by
  induction xs with
  | nil =>
    intro tmp
    simpa only [List.length_nil, zero_add, Function.iterate_one, List.map_nil, List.reverse_nil,
      List.nil_append] using step_revFalse_nil P Q tmp
  | cons x xs ih =>
    intro tmp
    rw [List.length_cons, show xs.length + 1 + 1 = (xs.length + 1) + 1 by omega,
      Function.iterate_succ_apply, step_revFalse_cons P Q x xs tmp, ih (P.outputAlphabet x :: tmp)]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

private lemma step_revTrue_nil {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (tmp : List Bool) :
    flip bind (combTM P Q).step
      (some ⟨some (Sum.inr (Sum.inr lblRevTrue)),
        (P.tm.initialState, Q.tm.initialState, none), stk1Tmp P Q [] tmp⟩) =
    some ⟨some (Sum.inr (Sum.inr lblCopyToIn2)),
      (P.tm.initialState, Q.tm.initialState, none), stk1Tmp P Q [] tmp⟩ := by
  change some (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
    (combTM P Q).kDecidableEq (combProg P Q (Sum.inr (Sum.inr lblRevTrue)))
    (P.tm.initialState, Q.tm.initialState, none) (stk1Tmp P Q [] tmp)) = _
  dsimp only [combProg, lblRevTrue]
  rw [@stepAux_pop_eq (CombK P.tm Q.tm) (combTM P Q).kDecidableEq (combΓ P.tm Q.tm)
    (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm) (Sum.inl P.tm.k₁) _ _ _ _ ([] : List (P.tm.Γ P.tm.k₁))
    (stk1Tmp_k1 P Q [] tmp)]
  exact congrArg (fun S => (some ⟨some (Sum.inr (Sum.inr lblCopyToIn2)),
    (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg))
    (update_stk1Tmp_inl P Q [] [] tmp)

private lemma step_revTrue_cons {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (x : P.tm.Γ P.tm.k₁) (xs : List (P.tm.Γ P.tm.k₁)) (tmp : List Bool) :
    flip bind (combTM P Q).step
      (some ⟨some (Sum.inr (Sum.inr lblRevTrue)),
        (P.tm.initialState, Q.tm.initialState, none), stk1Tmp P Q (x :: xs) tmp⟩) =
    some ⟨some (Sum.inr (Sum.inr lblRevTrue)),
      (P.tm.initialState, Q.tm.initialState, none),
      stk1Tmp P Q xs (P.outputAlphabet x :: tmp)⟩ := by
  change some (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm)
    (combTM P Q).kDecidableEq (combProg P Q (Sum.inr (Sum.inr lblRevTrue)))
    (P.tm.initialState, Q.tm.initialState, none) (stk1Tmp P Q (x :: xs) tmp)) = _
  dsimp only [combProg, lblRevTrue]
  rw [@stepAux_pop_eq (CombK P.tm Q.tm) (combTM P Q).kDecidableEq (combΓ P.tm Q.tm)
    (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm) (Sum.inl P.tm.k₁) _ _ _ _ (x :: xs)
    (stk1Tmp_k1 P Q (x :: xs) tmp)]
  have h1 := update_stk1Tmp_inl P Q (x :: xs) xs tmp
  have h2 : @Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
      (combTM P Q).kDecidableEq
      (@Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
        (combTM P Q).kDecidableEq (stk1Tmp P Q (x :: xs) tmp) (Sum.inl P.tm.k₁) xs)
      (Sum.inr (Sum.inr ()))
      (P.outputAlphabet x ::
        (@Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
          (combTM P Q).kDecidableEq (stk1Tmp P Q (x :: xs) tmp) (Sum.inl P.tm.k₁) xs)
          (Sum.inr (Sum.inr ()))) =
      stk1Tmp P Q xs (P.outputAlphabet x :: tmp) := by
    rw [h1]
    exact update_stk1Tmp_tmp P Q xs tmp (P.outputAlphabet x :: tmp)
  exact congrArg (fun S => (some ⟨some (Sum.inr (Sum.inr lblRevTrue)),
    (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg)) h2

private lemma eval_revTrue {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (xs : List (P.tm.Γ P.tm.k₁)) :
    ∀ tmp : List Bool,
      (flip bind (combTM P Q).step)^[xs.length + 1]
        (some ⟨some (Sum.inr (Sum.inr lblRevTrue)),
          (P.tm.initialState, Q.tm.initialState, none), stk1Tmp P Q xs tmp⟩) =
      some ⟨some (Sum.inr (Sum.inr lblCopyToIn2)),
        (P.tm.initialState, Q.tm.initialState, none),
        stk1Tmp P Q [] ((xs.map P.outputAlphabet).reverse ++ tmp)⟩ := by
  induction xs with
  | nil =>
    intro tmp
    simpa only [List.length_nil, zero_add, Function.iterate_one, List.map_nil, List.reverse_nil,
      List.nil_append] using step_revTrue_nil P Q tmp
  | cons x xs ih =>
    intro tmp
    rw [List.length_cons, show xs.length + 1 + 1 = (xs.length + 1) + 1 by omega,
      Function.iterate_succ_apply, step_revTrue_cons P Q x xs tmp, ih (P.outputAlphabet x :: tmp)]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

private lemma step_copyToOut_nil {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (acc : List (Q.tm.Γ Q.tm.k₁)) :
    flip bind (combTM P Q).step
      (some ⟨some (Sum.inr (Sum.inr lblCopyToOut)),
        (P.tm.initialState, Q.tm.initialState, none), stkTmp2 P Q Q.tm.k₁ acc []⟩) =
    some ⟨none, (P.tm.initialState, Q.tm.initialState, none), stkTmp2 P Q Q.tm.k₁ acc []⟩ := by
  exact congrArg (fun S => (some ⟨none, (P.tm.initialState, Q.tm.initialState, none), S⟩ :
    Option (combTM P Q).Cfg)) (update_stkTmp2_tmp P Q Q.tm.k₁ acc [] [])

private lemma step_copyToOut_cons {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (b : Bool) (tmp : List Bool) (acc : List (Q.tm.Γ Q.tm.k₁)) :
    flip bind (combTM P Q).step
      (some ⟨some (Sum.inr (Sum.inr lblCopyToOut)),
        (P.tm.initialState, Q.tm.initialState, none), stkTmp2 P Q Q.tm.k₁ acc (b :: tmp)⟩) =
    some ⟨some (Sum.inr (Sum.inr lblCopyToOut)),
      (P.tm.initialState, Q.tm.initialState, none),
      stkTmp2 P Q Q.tm.k₁ (Q.outputAlphabet.invFun b :: acc) tmp⟩ := by
  have h1 := update_stkTmp2_tmp P Q Q.tm.k₁ acc (b :: tmp) tmp
  have h2 : @Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
      (combTM P Q).kDecidableEq
      (@Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
        (combTM P Q).kDecidableEq (stkTmp2 P Q Q.tm.k₁ acc (b :: tmp)) (Sum.inr (Sum.inr ())) tmp)
      (Sum.inr (Sum.inl Q.tm.k₁))
      (Q.outputAlphabet.invFun b ::
        (@Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
          (combTM P Q).kDecidableEq (stkTmp2 P Q Q.tm.k₁ acc (b :: tmp)) (Sum.inr (Sum.inr ())) tmp)
          (Sum.inr (Sum.inl Q.tm.k₁))) =
      stkTmp2 P Q Q.tm.k₁ (Q.outputAlphabet.invFun b :: acc) tmp := by
    rw [h1, stkTmp2_k2 P Q Q.tm.k₁ acc tmp]
    exact update_stkTmp2_inr P Q Q.tm.k₁ acc (Q.outputAlphabet.invFun b :: acc) tmp
  exact congrArg (fun S => (some ⟨some (Sum.inr (Sum.inr lblCopyToOut)),
    (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg)) h2

private lemma eval_copyToOut {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (tmp : List Bool) :
    ∀ acc : List (Q.tm.Γ Q.tm.k₁),
      (flip bind (combTM P Q).step)^[tmp.length + 1]
        (some ⟨some (Sum.inr (Sum.inr lblCopyToOut)),
          (P.tm.initialState, Q.tm.initialState, none), stkTmp2 P Q Q.tm.k₁ acc tmp⟩) =
      some ⟨none, (P.tm.initialState, Q.tm.initialState, none),
        stkTmp2 P Q Q.tm.k₁ ((tmp.map Q.outputAlphabet.invFun).reverse ++ acc) []⟩ := by
  induction tmp with
  | nil =>
    intro acc
    simpa only [List.length_nil, zero_add, Function.iterate_one, List.map_nil, List.reverse_nil,
      List.nil_append] using step_copyToOut_nil P Q acc
  | cons b tmp ih =>
    intro acc
    rw [List.length_cons, show tmp.length + 1 + 1 = (tmp.length + 1) + 1 by omega,
      Function.iterate_succ_apply, step_copyToOut_cons P Q b tmp acc,
      ih (Q.outputAlphabet.invFun b :: acc)]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

private lemma step_copyToIn2_nil {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (acc : List (Q.tm.Γ Q.tm.k₀)) :
    flip bind (combTM P Q).step
      (some ⟨some (Sum.inr (Sum.inr lblCopyToIn2)),
        (P.tm.initialState, Q.tm.initialState, none), stkTmp2 P Q Q.tm.k₀ acc []⟩) =
    some ⟨some (Sum.inr (Sum.inl Q.tm.main)), (P.tm.initialState, Q.tm.initialState, none),
      stkTmp2 P Q Q.tm.k₀ acc []⟩ := by
  exact congrArg (fun S => (some ⟨some (Sum.inr (Sum.inl Q.tm.main)),
    (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg))
    (update_stkTmp2_tmp P Q Q.tm.k₀ acc [] [])

private lemma step_copyToIn2_cons {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (b : Bool) (tmp : List Bool) (acc : List (Q.tm.Γ Q.tm.k₀)) :
    flip bind (combTM P Q).step
      (some ⟨some (Sum.inr (Sum.inr lblCopyToIn2)),
        (P.tm.initialState, Q.tm.initialState, none), stkTmp2 P Q Q.tm.k₀ acc (b :: tmp)⟩) =
    some ⟨some (Sum.inr (Sum.inr lblCopyToIn2)),
      (P.tm.initialState, Q.tm.initialState, none),
      stkTmp2 P Q Q.tm.k₀ (Q.inputAlphabet.invFun b :: acc) tmp⟩ := by
  have h1 := update_stkTmp2_tmp P Q Q.tm.k₀ acc (b :: tmp) tmp
  have h2 : @Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
      (combTM P Q).kDecidableEq
      (@Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
        (combTM P Q).kDecidableEq (stkTmp2 P Q Q.tm.k₀ acc (b :: tmp)) (Sum.inr (Sum.inr ())) tmp)
      (Sum.inr (Sum.inl Q.tm.k₀))
      (Q.inputAlphabet.invFun b ::
        (@Function.update (CombK P.tm Q.tm) (fun k => List (combΓ P.tm Q.tm k))
          (combTM P Q).kDecidableEq (stkTmp2 P Q Q.tm.k₀ acc (b :: tmp)) (Sum.inr (Sum.inr ())) tmp)
          (Sum.inr (Sum.inl Q.tm.k₀))) =
      stkTmp2 P Q Q.tm.k₀ (Q.inputAlphabet.invFun b :: acc) tmp := by
    rw [h1, stkTmp2_k2 P Q Q.tm.k₀ acc tmp]
    exact update_stkTmp2_inr P Q Q.tm.k₀ acc (Q.inputAlphabet.invFun b :: acc) tmp
  exact congrArg (fun S => (some ⟨some (Sum.inr (Sum.inr lblCopyToIn2)),
    (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg)) h2

private lemma eval_copyToIn2 {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step)
    (tmp : List Bool) :
    ∀ acc : List (Q.tm.Γ Q.tm.k₀),
      (flip bind (combTM P Q).step)^[tmp.length + 1]
        (some ⟨some (Sum.inr (Sum.inr lblCopyToIn2)),
          (P.tm.initialState, Q.tm.initialState, none), stkTmp2 P Q Q.tm.k₀ acc tmp⟩) =
      some ⟨some (Sum.inr (Sum.inl Q.tm.main)), (P.tm.initialState, Q.tm.initialState, none),
        stkTmp2 P Q Q.tm.k₀ ((tmp.map Q.inputAlphabet.invFun).reverse ++ acc) []⟩ := by
  induction tmp with
  | nil =>
    intro acc
    simpa only [List.length_nil, zero_add, Function.iterate_one, List.map_nil, List.reverse_nil,
      List.nil_append] using step_copyToIn2_nil P Q acc
  | cons b tmp ih =>
    intro acc
    rw [List.length_cons, show tmp.length + 1 + 1 = (tmp.length + 1) + 1 by omega,
      Function.iterate_succ_apply, step_copyToIn2_cons P Q b tmp acc,
      ih (Q.inputAlphabet.invFun b :: acc)]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

private lemma map_output_inv_cancel {prep : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (L : List Bool) :
    (L.map P.outputAlphabet.invFun).map P.outputAlphabet = L := by
  rw [List.map_map]
  have : (P.outputAlphabet : P.tm.Γ P.tm.k₁ → Bool) ∘ P.outputAlphabet.invFun = id := by
    funext b; exact P.outputAlphabet.right_inv b
  rw [this, List.map_id]

private lemma initList_stk_length_le (M : FinTM2) (xs : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M xs).stk k).length ≤ xs.length := by
  simp only [initList]
  by_cases hk : k = M.k₀
  · subst hk; simp
  · rw [dif_neg hk]; simp

private noncomputable def combComputable {prep step : List Bool → List Bool}
    (P : TM2ComputableInPolyTime id id prep) (Q : TM2ComputableInPolyTime id id step) :
    TM2ComputableInPolyTime id id
      (fun s : List Bool =>
        match prep s with
        | false :: rest => rest
        | true :: rest => step rest
        | [] => []) := by
  let Lpoly : Polynomial ℕ := Polynomial.X + Polynomial.C (maxPush P.tm) * P.time
  let totalTime : Polynomial ℕ :=
    P.time + Polynomial.C 2 * Lpoly + Polynomial.C 3 + Q.time.comp Lpoly
  refine
    { tm := combTM P Q
      inputAlphabet := P.inputAlphabet
      outputAlphabet := Q.outputAlphabet
      time := totalTime
      outputsFun := fun s => ?_ }
  have hp := P.outputsFun s
  have hsim1 :
      (flip bind (combTM P Q).step)^[hp.steps]
        (some (initList (combTM P Q) (s.map P.inputAlphabet.invFun))) =
      some ⟨some (Sum.inr (Sum.inr lblDispatch)),
        (P.tm.initialState, Q.tm.initialState, none),
        stk1Tmp P Q ((prep s).map P.outputAlphabet.invFun) []⟩ := by
    have h := sim1 P Q hp.steps _ _ hp.evals_in_steps
    rwa [embed1_initList, embed1_haltList] at h
  have hlen_prep : (prep s).length ≤ Lpoly.eval s.length := by
    have hstk := iterate_step_stk_length_le P.tm P.tm.k₁ hp.steps _ _ hp.evals_in_steps
    simp only [id_eq] at hstk
    have hleft : ((haltList P.tm ((prep s).map P.outputAlphabet.invFun)).stk P.tm.k₁).length =
        (prep s).length := by
      simp [haltList]
    have hinit : ((initList P.tm (s.map P.inputAlphabet.invFun)).stk P.tm.k₁).length ≤ s.length := by
      simpa using initList_stk_length_le P.tm (s.map P.inputAlphabet.invFun) P.tm.k₁
    have hsteps : hp.steps ≤ P.time.eval s.length := hp.steps_le_m
    have hmul : maxPush P.tm * hp.steps ≤ maxPush P.tm * P.time.eval s.length :=
      Nat.mul_le_mul_left _ hsteps
    have hL : Lpoly.eval s.length = s.length + maxPush P.tm * P.time.eval s.length := by
      simp [Lpoly]
    omega
  have hT_eval :
      totalTime.eval s.length =
        P.time.eval s.length + 2 * Lpoly.eval s.length + 3 + Q.time.eval (Lpoly.eval s.length) := by
    simp [totalTime, Polynomial.eval_comp]
  have h1_le : hp.steps ≤ P.time.eval s.length := hp.steps_le_m
  cases hps : prep s with
  | nil =>
    have hdisp :
        (flip bind (combTM P Q).step)^[1]
          (some ⟨some (Sum.inr (Sum.inr lblDispatch)),
            (P.tm.initialState, Q.tm.initialState, none),
            stk1Tmp P Q [] []⟩) =
        some (haltList (combTM P Q) []) := by
      have hpop := @stepAux_pop_eq (CombK P.tm Q.tm) (combTM P Q).kDecidableEq (combΓ P.tm Q.tm)
        (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm) (Sum.inl P.tm.k₁)
        (fun st o => (st.1, st.2.1, o.map P.outputAlphabet))
        (.branch (fun st => st.2.2.isSome)
          (.branch (fun st => st.2.2.getD false)
            (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevTrue))))
            (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevFalse)))))
          .halt)
        (P.tm.initialState, Q.tm.initialState, none)
        (stk1Tmp P Q [] [])
        ([] : List (P.tm.Γ P.tm.k₁))
        (stk1Tmp_k1 P Q [] [])
      refine (congrArg some hpop).trans ?_
      refine (congrArg (fun S => (some ⟨none, (P.tm.initialState, Q.tm.initialState, none), S⟩ :
        Option (combTM P Q).Cfg)) (update_stk1Tmp_inl P Q [] [] [])).trans ?_
      refine (congrArg (fun S => (some ⟨none, (P.tm.initialState, Q.tm.initialState, none), S⟩ :
        Option (combTM P Q).Cfg)) (stk1Tmp_nil_eq_stkTmp2 P Q Q.tm.k₁ [])).trans ?_
      exact congrArg some (haltList_eq_stkTmp2 P Q [])
    let heval : EvalsTo (combTM P Q).step
        (initList (combTM P Q) (s.map P.inputAlphabet.invFun))
        (some (haltList (combTM P Q) [])) :=
      EvalsTo.trans (combTM P Q).step _ _ _
        ⟨hp.steps, by simpa [hps] using hsim1⟩
        ⟨1, hdisp⟩
    refine
      { steps := heval.steps
        evals_in_steps := by
          simp only [hps]
          exact heval.evals_in_steps
        steps_le_m := by
          change 1 + hp.steps ≤ totalTime.eval s.length
          omega }
  | cons b rest =>
    have hrest_le : rest.length ≤ Lpoly.eval s.length := by
      rw [hps, List.length_cons] at hlen_prep; omega
    cases b with
    | false =>
      have hdisp :
          (flip bind (combTM P Q).step)^[1]
            (some ⟨some (Sum.inr (Sum.inr lblDispatch)),
              (P.tm.initialState, Q.tm.initialState, none),
              stk1Tmp P Q ((false :: rest).map P.outputAlphabet.invFun) []⟩) =
          some ⟨some (Sum.inr (Sum.inr lblRevFalse)),
            (P.tm.initialState, Q.tm.initialState, none),
            stk1Tmp P Q (rest.map P.outputAlphabet.invFun) []⟩ := by
        have hpop := @stepAux_pop_eq (CombK P.tm Q.tm) (combTM P Q).kDecidableEq (combΓ P.tm Q.tm)
          (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm) (Sum.inl P.tm.k₁)
          (fun st o => (st.1, st.2.1, o.map P.outputAlphabet))
          (.branch (fun st => st.2.2.isSome)
            (.branch (fun st => st.2.2.getD false)
              (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevTrue))))
              (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevFalse)))))
            .halt)
          (P.tm.initialState, Q.tm.initialState, none)
          (stk1Tmp P Q (P.outputAlphabet.invFun false :: rest.map P.outputAlphabet.invFun) [])
          (P.outputAlphabet.invFun false :: rest.map P.outputAlphabet.invFun)
          (stk1Tmp_k1 P Q _ [])
        refine (congrArg some hpop).trans ?_
        have hbr := congrArg
          (fun b : Bool => some (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm)
            (Combσ P.tm Q.tm) (combTM P Q).kDecidableEq
            (.branch (fun st => st.2.2.getD false)
              (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevTrue))))
              (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevFalse)))))
            (P.tm.initialState, Q.tm.initialState, some b)
            (@Function.update (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
              (combTM P Q).kDecidableEq
              (stk1Tmp P Q (P.outputAlphabet.invFun false :: rest.map P.outputAlphabet.invFun) [])
              (Sum.inl P.tm.k₁) (rest.map P.outputAlphabet.invFun))))
          (P.outputAlphabet.right_inv false)
        exact hbr.trans (congrArg (fun S => (some ⟨some (Sum.inr (Sum.inr lblRevFalse)),
          (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg))
          (update_stk1Tmp_inl P Q _ _ []))
      have hrev := eval_revFalse P Q (rest.map P.outputAlphabet.invFun) []
      rw [List.length_map, map_output_inv_cancel P rest, List.append_nil,
        stk1Tmp_nil_eq_stkTmp2 P Q Q.tm.k₁ rest.reverse] at hrev
      have hcopy := eval_copyToOut P Q rest.reverse []
      rw [List.length_reverse, List.map_reverse, List.reverse_reverse, List.append_nil,
        haltList_eq_stkTmp2 P Q (rest.map Q.outputAlphabet.invFun)] at hcopy
      let heval : EvalsTo (combTM P Q).step
          (initList (combTM P Q) (s.map P.inputAlphabet.invFun))
          (some (haltList (combTM P Q) (rest.map Q.outputAlphabet.invFun))) :=
        EvalsTo.trans (combTM P Q).step _ _ _
          (EvalsTo.trans (combTM P Q).step _ _ _
            (EvalsTo.trans (combTM P Q).step _ _ _
              ⟨hp.steps, by simpa [hps] using hsim1⟩
              ⟨1, hdisp⟩)
            ⟨rest.length + 1, hrev⟩)
          ⟨rest.length + 1, hcopy⟩
      refine
        { steps := heval.steps
          evals_in_steps := by simpa [id_eq, hps] using heval.evals_in_steps
          steps_le_m := by
            change (rest.length + 1) + ((rest.length + 1) + (1 + hp.steps)) ≤ totalTime.eval s.length
            omega }
    | true =>
      have hdisp :
          (flip bind (combTM P Q).step)^[1]
            (some ⟨some (Sum.inr (Sum.inr lblDispatch)),
              (P.tm.initialState, Q.tm.initialState, none),
              stk1Tmp P Q ((true :: rest).map P.outputAlphabet.invFun) []⟩) =
          some ⟨some (Sum.inr (Sum.inr lblRevTrue)),
            (P.tm.initialState, Q.tm.initialState, none),
            stk1Tmp P Q (rest.map P.outputAlphabet.invFun) []⟩ := by
        have hpop := @stepAux_pop_eq (CombK P.tm Q.tm) (combTM P Q).kDecidableEq (combΓ P.tm Q.tm)
          (CombΛ P.tm Q.tm) (Combσ P.tm Q.tm) (Sum.inl P.tm.k₁)
          (fun st o => (st.1, st.2.1, o.map P.outputAlphabet))
          (.branch (fun st => st.2.2.isSome)
            (.branch (fun st => st.2.2.getD false)
              (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevTrue))))
              (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevFalse)))))
            .halt)
          (P.tm.initialState, Q.tm.initialState, none)
          (stk1Tmp P Q (P.outputAlphabet.invFun true :: rest.map P.outputAlphabet.invFun) [])
          (P.outputAlphabet.invFun true :: rest.map P.outputAlphabet.invFun)
          (stk1Tmp_k1 P Q _ [])
        refine (congrArg some hpop).trans ?_
        have hbr := congrArg
          (fun b : Bool => some (@TM2.stepAux (CombK P.tm Q.tm) (combΓ P.tm Q.tm) (CombΛ P.tm Q.tm)
            (Combσ P.tm Q.tm) (combTM P Q).kDecidableEq
            (.branch (fun st => st.2.2.getD false)
              (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevTrue))))
              (.load (fun st => (st.1, st.2.1, none)) (.goto (fun _ => Sum.inr (Sum.inr lblRevFalse)))))
            (P.tm.initialState, Q.tm.initialState, some b)
            (@Function.update (CombK P.tm Q.tm) (fun x => List (combΓ P.tm Q.tm x))
              (combTM P Q).kDecidableEq
              (stk1Tmp P Q (P.outputAlphabet.invFun true :: rest.map P.outputAlphabet.invFun) [])
              (Sum.inl P.tm.k₁) (rest.map P.outputAlphabet.invFun))))
          (P.outputAlphabet.right_inv true)
        exact hbr.trans (congrArg (fun S => (some ⟨some (Sum.inr (Sum.inr lblRevTrue)),
          (P.tm.initialState, Q.tm.initialState, none), S⟩ : Option (combTM P Q).Cfg))
          (update_stk1Tmp_inl P Q _ _ []))
      have hrev := eval_revTrue P Q (rest.map P.outputAlphabet.invFun) []
      rw [List.length_map, map_output_inv_cancel P rest, List.append_nil,
        stk1Tmp_nil_eq_stkTmp2 P Q Q.tm.k₀ rest.reverse] at hrev
      have hcopy := eval_copyToIn2 P Q rest.reverse []
      rw [List.length_reverse, List.map_reverse, List.reverse_reverse, List.append_nil,
        ← embed2_initList P Q (rest.map Q.inputAlphabet.invFun)] at hcopy
      have hq := Q.outputsFun rest
      have hsim2 :
          (flip bind (combTM P Q).step)^[hq.steps]
            (some (embed2 P Q (initList Q.tm (rest.map Q.inputAlphabet.invFun)))) =
          some (haltList (combTM P Q) ((step rest).map Q.outputAlphabet.invFun)) := by
        have h := sim2 P Q hq.steps _ _ hq.evals_in_steps
        rwa [embed2_haltList] at h
      have h2_le : hq.steps ≤ Q.time.eval (Lpoly.eval s.length) :=
        hq.steps_le_m.trans (polynomial_eval_mono Q.time hrest_le)
      let heval : EvalsTo (combTM P Q).step
          (initList (combTM P Q) (s.map P.inputAlphabet.invFun))
          (some (haltList (combTM P Q) ((step rest).map Q.outputAlphabet.invFun))) :=
        EvalsTo.trans (combTM P Q).step _ _ _
          (EvalsTo.trans (combTM P Q).step _ _ _
            (EvalsTo.trans (combTM P Q).step _ _ _
              (EvalsTo.trans (combTM P Q).step _ _ _
                ⟨hp.steps, by simpa [hps] using hsim1⟩
                ⟨1, hdisp⟩)
              ⟨rest.length + 1, hrev⟩)
            ⟨rest.length + 1, hcopy⟩)
          ⟨hq.steps, hsim2⟩
      refine
        { steps := heval.steps
          evals_in_steps := by simpa [id_eq, hps] using heval.evals_in_steps
          steps_le_m := by
            change hq.steps + ((rest.length + 1) + ((rest.length + 1) + (1 + hp.steps))) ≤
              totalTime.eval s.length
            omega }

end MO403860H3Proof

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1.H3 := by
  intro prep step ⟨P⟩ ⟨Q⟩
  exact ⟨MO403860H3Proof.combComputable P Q⟩
