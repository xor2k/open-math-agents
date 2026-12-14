import OMAStatements.S_mo_468506
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_468506

namespace OMA.S_mo_468506.Proof

variable {A : Type*} [CommRing A] {n k : ℕ} {P Q : A → A}

private lemma opZero (n : ℕ) : IsDiffOp n (fun _ : A => (0 : A)) := by
  induction n with
  | zero => intro a b; simp
  | succ n ih =>
    intro a
    simpa only [mul_zero, sub_zero] using ih

private lemma opRaise (hp : IsDiffOp n P) : IsDiffOp (n + 1) P := by
  induction n generalizing P with
  | zero =>
    intro a
    simp only [hp a, sub_self]
    exact opZero 0
  | succ n ih =>
    intro a
    exact ih (hp a)

private lemma opAdd (hp : IsDiffOp n P) (hq : IsDiffOp n Q) :
    IsDiffOp n (fun b => P b + Q b) := by
  induction n generalizing P Q with
  | zero =>
    intro a b
    dsimp only
    rw [hp a b, hq a b, mul_add]
  | succ n ih =>
    intro a
    simp only [mul_add, add_sub_add_comm]
    exact ih (hp a) (hq a)

private lemma opMul (c : A) (hp : IsDiffOp n P) : IsDiffOp n (fun b => c * P b) := by
  induction n generalizing P with
  | zero =>
    intro a b
    dsimp only
    rw [hp a b, mul_left_comm]
  | succ n ih =>
    intro a
    simp only [mul_left_comm a c, ← mul_sub]
    exact ih (hp a)

private lemma maskAdd (s : Fin k → Bool) (x y : IterDual A k) :
    evalMask k s (iterAdd k x y) = evalMask k s x + evalMask k s y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : s 0 <;> simp [evalMask, iterAdd, h, ih]

omit [CommRing A] in
private lemma maskBase (s : Fin k → Bool) (x : IterDual A k) (hw : maskWeight k s = 0) :
    evalMask k s x = baseProj k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : s 0 <;> simp [maskWeight, h] at hw
    simpa [evalMask, baseProj, h] using ih (fun i => s i.succ) x.1 hw

private lemma lower (s : Fin k → Bool) (x : IterDual A k) (g : A → IterDual A k)
    (hg : ∀ t, maskWeight k t < maskWeight k s →
      IsDiffOp n (fun b => evalMask k t (g b))) :
    IsDiffOp n (fun b => evalMask k s (iterMul k x (g b)) -
      baseProj k x * evalMask k s (g b)) := by
  induction k with
  | zero =>
    simp only [evalMask, iterMul, baseProj, sub_self]
    exact opZero n
  | succ k ih =>
    let u : Fin k → Bool := fun i => s i.succ
    let p : A → IterDual A k := fun b => (g b).1
    let q : A → IterDual A k := fun b => (g b).2
    cases h : s 0
    · simp [evalMask, iterMul, baseProj, h]
      apply ih u x.1 p
      intro t ht
      simpa [maskWeight, evalMask, p] using
        hg (Fin.cases false t) (by simpa [maskWeight, h, u] using ht)
    · have hp : ∀ t, maskWeight k t ≤ maskWeight k u →
          IsDiffOp n (fun b => evalMask k t (p b)) := by
        intro t ht
        simpa [maskWeight, evalMask, p] using
          hg (Fin.cases false t) (by simpa [maskWeight, h, u, Nat.one_add] using ht)
      have hq : ∀ t, maskWeight k t < maskWeight k u →
          IsDiffOp n (fun b => evalMask k t (q b)) := by
        intro t ht
        simpa [maskWeight, evalMask, q] using
          hg (Fin.cases true t) (by simpa [maskWeight, h, u] using ht)
      have hprod := opAdd (ih u x.2 p (fun t ht => hp t ht.le))
        (opMul (baseProj k x.2) (hp u le_rfl))
      simp only [sub_add_cancel] at hprod
      simpa only [evalMask, iterMul, baseProj, h, if_true, maskAdd,
        add_sub_right_comm, p, q, u] using opAdd (ih u x.1 q hq) hprod

private lemma components (φ : A → IterDual A k) (hφ : IsIterTangentSec k φ)
    (s : Fin k → Bool) : IsDiffOp (maskWeight k s) (fun a => evalMask k s (φ a)) := by
  suffices ∀ m, ∀ t, maskWeight k t ≤ m →
      IsDiffOp m (fun a => evalMask k t (φ a)) from this _ s le_rfl
  intro m
  induction m with
  | zero =>
    intro t ht a b
    simp only [maskBase t _ (Nat.eq_zero_of_le_zero ht), hφ.2.2.2.2]
  | succ m ih =>
    intro t ht a
    have hr := lower (n := m) t (φ a) φ (fun v hv => ih v (by omega))
    simpa only [hφ.2.2.2.1, hφ.2.2.2.2] using hr

private lemma dZero (hd : IsDerivation P) : P 0 = 0 := by
  have h := hd.1 0 0
  simpa using h

private lemma dOne (hd : IsDerivation P) : P 1 = 0 := by
  have h := hd.2 1 1
  simpa using h

private lemma liftSec (D : Fin k → A → A) (hd : ∀ i, IsDerivation (D i)) :
    IsIterTangentSec k (derLift k D) := by
  induction k with
  | zero => exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨hz, ho, ha, hm, hb⟩ := ih (fun i => D i.succ) (fun i => hd i.succ)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [derLift, iterZero, dZero (hd 0), hz]
    · simp only [derLift, iterOne, dOne (hd 0), hz, ho]
    · intro a b
      simp only [derLift, iterAdd, (hd 0).1, ha]
    · intro a b
      simp only [derLift, iterMul, (hd 0).2, ha, hm]
    · exact hb

omit [CommRing A] in
private lemma liftMask (D : Fin k → A → A) (s : Fin k → Bool) (a : A) :
    evalMask k s (derLift k D a) = compMask k s D a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases h : s 0 <;> simp [evalMask, derLift, compMask, h, ih]

private def shift (f : ℕ → A) (i : ℕ) := ((i + 1 : ℕ) : A) * f (i + 1)

private def convSeq (f g : ℕ → A) (m : ℕ) :=
  sumNat (fun i => f i * g (m - i)) (m + 1)

private lemma sumStep (f : ℕ → A) (m : ℕ) :
    sumNat f (m + 1) = sumNat f m + f m := by rw [sumNat]

private lemma sumHead (f : ℕ → A) (m : ℕ) :
    sumNat f (m + 1) = f 0 + sumNat (fun i => f (i + 1)) m := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [sumStep f (m + 1), ih, add_assoc, sumStep _ m]

private lemma sumEq {f g : ℕ → A} (m : ℕ) (h : ∀ i, i < m → f i = g i) :
    sumNat f m = sumNat g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumStep f m, sumStep g m, ih (fun i hi => h i (by omega)), h m (by omega)]

private lemma splitSum (v : ℕ → A) (N m : ℕ) (hm : m ≤ N + 1) :
    (N : A) * sumNat v m =
      sumNat (fun i => ((N - i : ℕ) : A) * v i) m +
      sumNat (fun i => (i : A) * v i) m := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have h : ((N - m : ℕ) : A) + (m : A) = (N : A) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    simp only [sumNat, mul_add, ih (by omega)]
    rw [add_add_add_comm (sumNat _ m) _ (sumNat _ m), ← add_mul, h]

private lemma shiftConv (f g : ℕ → A) (m : ℕ) :
    shift (convSeq f g) m = convSeq f (shift g) m + convSeq (shift f) g m := by
  let v : ℕ → A := fun i => f i * g (m + 1 - i)
  change ((m + 1 : ℕ) : A) * sumNat v (m + 1 + 1) = _
  rw [splitSum v (m + 1) _ le_rfl]
  congr 1
  · rw [sumStep _ (m + 1), Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    apply sumEq
    intro i hi
    have e : m + 1 - i = m - i + 1 := by omega
    dsimp only [v, shift]
    rw [e, mul_left_comm]
  · rw [sumHead _ (m + 1), Nat.cast_zero, zero_mul, zero_add]
    apply sumEq
    intro i _
    dsimp only [v, shift]
    rw [Nat.succ_sub_succ_eq_sub, mul_assoc]

private lemma diagZero (f : ℕ → A) (hf : ∀ m, m ≤ k → f m = 0) :
    diagWeil k f = iterZero k := by
  induction k generalizing f with
  | zero => exact hf 0 le_rfl
  | succ k ih =>
    refine Prod.ext (ih f (fun m hm => hf m (by omega))) (ih (shift f) ?_)
    intro m hm
    rw [shift, hf _ (by omega), mul_zero]

private lemma diagOne (f : ℕ → A) (h : f 0 = 1) (hf : ∀ m, 1 ≤ m → m ≤ k → f m = 0) :
    diagWeil k f = iterOne k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine Prod.ext (ih (fun m hl hm => hf m hl (by omega))) (diagZero (k := k) (shift f) ?_)
    intro m hm
    rw [shift, hf _ (by omega) (by omega), mul_zero]

private lemma diagAdd (f g r : ℕ → A) (hr : ∀ m, m ≤ k → r m = f m + g m) :
    diagWeil k r = iterAdd k (diagWeil k f) (diagWeil k g) := by
  induction k generalizing f g r with
  | zero => exact hr 0 le_rfl
  | succ k ih =>
    refine Prod.ext (ih f g r (fun m hm => hr m (by omega)))
      (ih (shift f) (shift g) (shift r) ?_)
    intro m hm
    simp only [shift, hr (m + 1) (by omega), mul_add]

private lemma diagMul (f g r : ℕ → A) (hr : ∀ m, m ≤ k → r m = convSeq f g m) :
    diagWeil k r = iterMul k (diagWeil k f) (diagWeil k g) := by
  induction k generalizing f g r with
  | zero => simpa [diagWeil, iterMul, convSeq, sumNat] using hr 0 le_rfl
  | succ k ih =>
    refine Prod.ext (ih f g r (fun m hm => hr m (by omega))) ?_
    change diagWeil k (shift r) =
      iterAdd k (iterMul k (diagWeil k f) (diagWeil k (shift g)))
        (iterMul k (diagWeil k (shift f)) (diagWeil k g))
    rw [← ih f (shift g) (convSeq f (shift g)) (fun _ _ => rfl),
        ← ih (shift f) g (convSeq (shift f) g) (fun _ _ => rfl)]
    apply diagAdd
    intro m hm
    rw [← shiftConv, shift, shift, hr _ (by omega)]

private lemma diagBase (k : ℕ) (f : ℕ → A) : baseProj k (diagWeil k f) = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private lemma diagMask (s : Fin k → Bool) (f : ℕ → A) :
    evalMask k s (diagWeil k f) = (natFact (maskWeight k s) : A) * f (maskWeight k s) := by
  induction k generalizing f with
  | zero => simp [evalMask, diagWeil, maskWeight, natFact]
  | succ k ih =>
    cases h : s 0
    · simp [evalMask, diagWeil, maskWeight, h, ih]
    · simp only [evalMask, diagWeil, maskWeight, h, if_true, ih, Nat.one_add,
        natFact, Nat.cast_mul]
      ring

private lemma opSum (f : ℕ → A → A) (m : ℕ) (hf : ∀ i, IsDiffOp n (f i)) :
    IsDiffOp n (fun b => sumNat (fun i => f i b) m) := by
  induction m with
  | zero => exact opZero n
  | succ m ih => exact opAdd ih (hf m)

private lemma hsOp (H : ℕ → A → A) (h : IsHasseSchmidt k H) (m : ℕ) (hm : m ≤ k) :
    IsDiffOp m (H m) := by
  suffices ∀ j, j ≤ m → IsDiffOp m (H j) from this m le_rfl
  induction m with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    intro a b
    rw [h.1, h.1]
  | succ m ih =>
    intro j hj
    by_cases hj' : j ≤ m
    · exact opRaise (ih (by omega) j hj')
    have : j = m + 1 := by omega
    subst j
    intro a
    have e : (fun b => H (m + 1) (a * b) - a * H (m + 1) b) =
        (fun b => sumNat (fun i => H (i + 1) a * H (m - i) b) (m + 1)) := by
      funext b
      rw [h.2.2.2.2 _ hm, sumHead, h.1, Nat.sub_zero, add_sub_cancel_left]
      simp only [Nat.succ_sub_succ_eq_sub]
    rw [e]
    exact opSum (fun i b => H (i + 1) a * H (m - i) b) (m + 1)
      (fun i => opMul _ (ih (by omega) _ (Nat.sub_le m i)))

private lemma hsSymbol (H : ℕ → A → A) (h : IsHasseSchmidt 2 H) (a b : A) :
    H 2 (a * b) - a * H 2 b - H 2 a * b = H 1 a * H 1 b := by
  rw [h.2.2.2.2 2 le_rfl]
  change 0 + H 0 a * H 2 b + H 1 a * H 1 b + H 2 a * H 0 b -
    a * H 2 b - H 2 a * b = _
  rw [h.1, h.1]
  ring

private lemma noSquare (z : ℤ) (h : z * z = 1 + 1) : False := by
  rcases (show z ≤ -2 ∨ (-1 ≤ z ∧ z ≤ 1) ∨ 2 ≤ z by omega) with hz | ⟨hl, hu⟩ | hz
  · nlinarith
  · nlinarith
  · nlinarith

end OMA.S_mo_468506.Proof

open OMA.S_mo_468506.Proof

theorem OMA.solution : type_of% @OMA.S_mo_468506.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A inst k φ h s
    exact components φ h s
  · intro A inst k D hd
    have h := liftSec D hd
    refine ⟨h, liftMask D, fun s => ?_⟩
    simpa only [liftMask] using components _ h s
  · intro A inst k H h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun s a => diagMask s (fun m => H m a), hsOp H h⟩
    · exact diagZero (k := k) (fun m => H m 0) h.2.1
    · exact diagOne (k := k) (fun m => H m 1) (h.1 1) h.2.2.1
    · intro a b
      exact diagAdd (k := k) (fun m => H m a) (fun m => H m b) (fun m => H m (a + b))
        (fun m hm => h.2.2.2.1 m hm a b)
    · intro a b
      exact diagMul (k := k) (fun m => H m a) (fun m => H m b) (fun m => H m (a * b))
        (fun m hm => h.2.2.2.2 m hm a b)
    · intro a
      rw [diagEmbed, diagBase, h.1]
  · intro A inst φ h s01 s10 s11 a b
    have ha : (φ a).1.1 = a := h.2.2.2.2 a
    have hb : (φ b).1.1 = b := h.2.2.2.2 b
    rw [h.2.2.2.1 a b]
    change ((φ a).1.1 * (φ b).2.2 + (φ a).1.2 * (φ b).2.1) +
        ((φ a).2.1 * (φ b).1.2 + (φ a).2.2 * (φ b).1.1) -
        a * (φ b).2.2 - (φ a).2.2 * b =
        (φ a).2.1 * (φ b).1.2 + (φ a).1.2 * (φ b).2.1
    rw [ha, hb]
    ring
  · intro A inst H h
    exact hsSymbol H h
  · intro A inst X Y ev dx dy hc lap DX DY s
    obtain ⟨e1, ea, em, _, _, hx, hy, hxx, _, hyx, _⟩ := hc
    refine ⟨?_, fun _ => rfl, ?_⟩
    · have h1 : IsDiffOp 2 (fun a => dx (dx a)) :=
        components _ (liftSec DX (fun _ => hx)) s
      have h2 : IsDiffOp 2 (fun a => dy (dy a)) :=
        components _ (liftSec DY (fun _ => hy)) s
      exact opAdd h1 h2
    · rintro ⟨H, h, he⟩
      have hsym := hsSymbol H h X X
      have hval : lap (X * X) - X * lap X - lap X * X = 1 + 1 := by
        simp only [lap, hx.2 X X, hy.2 X X, hxx, hyx, mul_one, one_mul,
          zero_mul, mul_zero, hx.1, dZero hy, dOne hx, add_zero, sub_zero]
      rw [he, he, hval] at hsym
      have heq := congrArg ev hsym.symm
      rw [em, ea, e1] at heq
      exact noSquare _ heq
  · refine ⟨MvPolynomial (Fin 2) ℤ, inferInstance, MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.eval (fun _ => 0), MvPolynomial.pderiv 0, MvPolynomial.pderiv 1, ?_⟩
    refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by simp, fun a b => by rw [MvPolynomial.pderiv_mul, add_comm]⟩
    · exact ⟨by simp, fun a b => by rw [MvPolynomial.pderiv_mul, add_comm]⟩
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
