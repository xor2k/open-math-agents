import OMAStatements.S_mo_390130
open OMA.S_mo_390130

private lemma levelUp {M : Type*} [CommSemiring M] [LinearOrder M]
    {s : Bool} {k : ℕ} {α : Type} {p : (α → M) → Prop}
    (h : ArithmeticClass M s k p) : ArithmeticClass M s (k + 1) p := by
  induction h with
  | eq b t r => exact .eq b t r
  | lt b t r => exact .lt b t r
  | conj _ _ hp hq => exact .conj hp hq
  | disj _ _ hp hq => exact .disj hp hq
  | boundedExists t _ hp => exact .boundedExists t hp
  | boundedForall t _ hp => exact .boundedForall t hp
  | existsQ _ hp => exact .existsQ hp
  | forallQ _ hp => exact .forallQ hp
  | previous _ hp => exact .previous hp
  | rename f _ hp => exact .rename f hp

private lemma zeroFlip {M : Type*} [CommSemiring M] [LinearOrder M]
    {s : Bool} {k : ℕ} {α : Type} {p : (α → M) → Prop}
    (h : ArithmeticClass M s k p) : k = 0 → ArithmeticClass M (!s) 0 p := by
  induction h with
  | eq b t r => intro; exact .eq b t r
  | lt b t r => intro; exact .lt b t r
  | conj _ _ hp hq => intro hk; exact .conj (hp hk) (hq hk)
  | disj _ _ hp hq => intro hk; exact .disj (hp hk) (hq hk)
  | boundedExists t _ hp => intro hk; exact .boundedExists t (hp hk)
  | boundedForall t _ hp => intro hk; exact .boundedForall t (hp hk)
  | existsQ => intro hk; cases hk
  | forallQ => intro hk; cases hk
  | previous => intro hk; cases hk
  | rename f _ hp => intro hk; exact .rename f (hp hk)

private def skipBound {α : Type} : Option α → Option (Option α)
  | none => none
  | some i => some (some i)

private def swapBound {α : Type} : Option (Option α) → Option (Option α)
  | none => some none
  | some none => none
  | some (some i) => some (some i)

private lemma valueVar {M : Type*} [CommSemiring M] [LinearOrder M]
    {α : Type} (a : α → M) (i : α) :
    termValue (.var i) a = a i := rfl

private lemma valueRelabel {M : Type*} [CommSemiring M] [LinearOrder M]
    {α β : Type} (a : β → M) (f : α → β) (t : ArithmeticTerm α) :
    termValue (t.relabel f) a = termValue t (a ∘ f) := by
  simp only [termValue, FirstOrder.Language.Term.realize_relabel]

private lemma boundWitness {M : Type*} [CommSemiring M] [LinearOrder M]
    {n : ℕ} {α : Type} {R : (Option α → M) → Prop} (hR : Pi n R) :
    Pi n (fun v : Option α → M => ∃ w < v none, R (extend (v ∘ some) w)) := by
  have h := ArithmeticClass.boundedExists (.var none) (ArithmeticClass.rename skipBound hR)
  have he (v : Option α → M) (w : M) :
      extend v w ∘ skipBound = extend (v ∘ some) w := by
    funext i
    cases i <;> rfl
  simpa only [valueVar, he] using h

private lemma boundWitnessUnder {M : Type*} [CommSemiring M] [LinearOrder M]
    {n : ℕ} {α : Type} {R : (Option (Option α) → M) → Prop} (hR : Pi n R) :
    Pi n (fun v : Option (Option α) → M =>
      ∃ w < v (some none), R (extend (extend (fun i => v (some (some i))) (v none)) w)) := by
  have h := ArithmeticClass.rename swapBound (boundWitness hR)
  have he (v : Option (Option α) → M) :
      (v ∘ swapBound) ∘ some = extend (fun i => v (some (some i))) (v none) := by
    funext i
    cases i <;> rfl
  simpa only [he, Function.comp_apply, swapBound] using h

private lemma boundPair {M : Type*} [CommSemiring M] [LinearOrder M]
    {n : ℕ} {α : Type} {R : (Option (Option α) → M) → Prop} (hR : Pi n R) :
    Pi n (fun v : Option α → M =>
      ∃ x < v none, ∃ w < v none, R (extend (extend (fun i => v (some i)) x) w)) := by
  have h := ArithmeticClass.boundedExists (.var none) (boundWitnessUnder hR)
  simpa only [valueVar, extend, Function.comp] using h

private lemma aboveBoth {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    (x y : M) : ∃ b, x < b ∧ y < b := by
  have hb : max x y < max x y + 1 := lt_add_of_pos_right _ zero_lt_one
  exact ⟨_, (le_max_left x y).trans_lt hb, (le_max_right x y).trans_lt hb⟩

private lemma boundWitnessRestricted {M : Type*} [CommSemiring M] [LinearOrder M]
    {n : ℕ} {α : Type} {R : (Option (Option α) → M) → Prop} (hR : Pi n R)
    (t : ArithmeticTerm α) :
    Pi n (fun v : Option α → M =>
      ∃ x < termValue t (v ∘ some), ∃ w < v none, R (extend (extend (fun i => v (some i)) x) w)) := by
  have h := ArithmeticClass.boundedExists (t.relabel some) (boundWitnessUnder hR)
  simpa only [valueRelabel, extend, Function.comp] using h

private lemma boundWitnessUniversal {M : Type*} [CommSemiring M] [LinearOrder M]
    {n : ℕ} {α : Type} {R : (Option (Option α) → M) → Prop} (hR : Pi n R)
    (t : ArithmeticTerm α) :
    Pi n (fun v : Option α → M =>
      ∀ x < termValue t (v ∘ some), ∃ w < v none, R (extend (extend (fun i => v (some i)) x) w)) := by
  have h := ArithmeticClass.boundedForall (t.relabel some) (boundWitnessUnder hR)
  simpa only [valueRelabel, extend, Function.comp] using h

private def WitnessForm {M : Type*} [CommSemiring M] [LinearOrder M]
    (n : ℕ) {α : Type} (p : (α → M) → Prop) : Prop :=
  ∃ R : (Option α → M) → Prop, Pi n R ∧ ∀ a, p a ↔ ∃ b, R (extend a b)

private lemma witnessOfPi {M : Type*} [CommSemiring M] [LinearOrder M]
    {n : ℕ} {α : Type} {p : (α → M) → Prop} (hp : Pi n p) :
    WitnessForm n p := by
  refine ⟨_, ArithmeticClass.rename some hp, fun a => ?_⟩
  exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

private lemma witnessForm {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    {n : ℕ} (collect : Bounding (M := M) (Pi n))
    {s : Bool} {k : ℕ} {α : Type} {p : (α → M) → Prop}
    (h : ArithmeticClass M s k p) : s = true → k = n + 1 → WitnessForm n p := by
  induction h with
  | eq b t r => intro _ _; exact witnessOfPi (.eq b t r)
  | lt b t r => intro _ _; exact witnessOfPi (.lt b t r)
  | conj _ _ hp hq =>
    intro hs hk
    obtain ⟨R, hR, eR⟩ := hp hs hk
    obtain ⟨S, hS, eS⟩ := hq hs hk
    refine ⟨_, .conj (boundWitness hR) (boundWitness hS), fun a => ?_⟩
    constructor
    · rintro ⟨hpa, hqa⟩
      obtain ⟨x, hx⟩ := (eR a).mp hpa
      obtain ⟨y, hy⟩ := (eS a).mp hqa
      obtain ⟨b, hxb, hyb⟩ := aboveBoth x y
      exact ⟨b, ⟨x, hxb, hx⟩, ⟨y, hyb, hy⟩⟩
    · rintro ⟨_, ⟨x, _, hx⟩, ⟨y, _, hy⟩⟩
      exact ⟨(eR a).mpr ⟨x, hx⟩, (eS a).mpr ⟨y, hy⟩⟩
  | disj _ _ hp hq =>
    intro hs hk
    obtain ⟨R, hR, eR⟩ := hp hs hk
    obtain ⟨S, hS, eS⟩ := hq hs hk
    refine ⟨_, .disj (boundWitness hR) (boundWitness hS), fun a => ?_⟩
    constructor
    · rintro (hpa | hqa)
      · obtain ⟨x, hx⟩ := (eR a).mp hpa
        obtain ⟨b, hxb, _⟩ := aboveBoth x x
        exact ⟨b, Or.inl ⟨x, hxb, hx⟩⟩
      · obtain ⟨y, hy⟩ := (eS a).mp hqa
        obtain ⟨b, hyb, _⟩ := aboveBoth y y
        exact ⟨b, Or.inr ⟨y, hyb, hy⟩⟩
    · rintro ⟨_, h⟩
      rcases h with ⟨x, _, hx⟩ | ⟨y, _, hy⟩
      · exact Or.inl ((eR a).mpr ⟨x, hx⟩)
      · exact Or.inr ((eS a).mpr ⟨y, hy⟩)
  | boundedExists t _ hp =>
    intro hs hk
    obtain ⟨R, hR, eR⟩ := hp hs hk
    refine ⟨_, boundWitnessRestricted hR t, fun a => ?_⟩
    constructor
    · rintro ⟨x, hxt, hx⟩
      obtain ⟨w, hw⟩ := (eR (extend a x)).mp hx
      obtain ⟨b, hwb, _⟩ := aboveBoth w w
      exact ⟨b, x, hxt, w, hwb, hw⟩
    · rintro ⟨_, x, hxt, w, _, hw⟩
      exact ⟨x, hxt, (eR (extend a x)).mpr ⟨w, hw⟩⟩
  | boundedForall t _ hp =>
    intro hs hk
    obtain ⟨R, hR, eR⟩ := hp hs hk
    refine ⟨_, boundWitnessUniversal hR t, fun a => ?_⟩
    constructor
    · intro hall
      exact collect hR a (termValue t a) (fun x hx => (eR (extend a x)).mp (hall x hx))
    · rintro ⟨_, hb⟩ x hx
      obtain ⟨w, _, hw⟩ := hb x hx
      exact (eR (extend a x)).mpr ⟨w, hw⟩
  | existsQ _ hp =>
    intro _ hk
    obtain ⟨R, hR, eR⟩ := hp rfl hk
    refine ⟨_, boundPair hR, fun a => ?_⟩
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨w, hw⟩ := (eR (extend a x)).mp hx
      obtain ⟨b, hxb, hwb⟩ := aboveBoth x w
      exact ⟨b, x, hxb, w, hwb, hw⟩
    · rintro ⟨_, x, _, w, _, hw⟩
      exact ⟨x, (eR (extend a x)).mpr ⟨w, hw⟩⟩
  | forallQ => intro hs; cases hs
  | previous hp _ =>
    intro hs hk
    subst_vars
    exact witnessOfPi (Nat.succ.inj hk ▸ hp)
  | @rename s k α β p f _ hp =>
    intro hs hk
    obtain ⟨R, hR, eR⟩ := hp hs hk
    refine ⟨_, ArithmeticClass.rename (Option.map f) hR, fun a => ?_⟩
    have he (b : M) : extend a b ∘ Option.map f = extend (a ∘ f) b := by
      funext i
      cases i <;> rfl
    simpa only [he] using eR (a ∘ f)

private lemma sigmaBoundingOfPi {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {n : ℕ} (collect : Bounding (M := M) (Pi n)) :
    Bounding (M := M) (Sigma (n + 1)) := by
  intro α p hp a u hall
  obtain ⟨R, hR, eR⟩ := witnessForm collect hp rfl rfl
  have hex (x : M) (hx : x < u) :
      ∃ b, ∃ y < b, ∃ w < b, R (extend (extend (extend a x) y) w) := by
    obtain ⟨y, hy⟩ := hall x hx
    obtain ⟨w, hw⟩ := (eR (extend (extend a x) y)).mp hy
    obtain ⟨b, hyb, hwb⟩ := aboveBoth y w
    exact ⟨b, y, hyb, w, hwb, hw⟩
  obtain ⟨v, hv⟩ := collect (boundPair hR) a u hex
  refine ⟨v, fun x hx => ?_⟩
  obtain ⟨b, hb, y, hy, w, _, hw⟩ := hv x hx
  exact ⟨y, hy.trans hb, (eR (extend (extend a x) y)).mpr ⟨w, hw⟩⟩

private lemma piBoundingOfDelta {M : Type*} [CommSemiring M] [LinearOrder M]
    {n : ℕ} (collect : Bounding (M := M) (Delta (n + 1))) :
    Bounding (M := M) (Pi n) := by
  intro α p hp
  exact collect ⟨ArithmeticClass.previous hp, levelUp hp⟩

private lemma deltaBoundingOfSigma {M : Type*} [CommSemiring M] [LinearOrder M]
    {n : ℕ} (collect : Bounding (M := M) (Sigma n)) :
    Bounding (M := M) (Delta n) := by
  intro α p hp
  exact collect hp.1

theorem OMA.solution : type_of% @OMA.S_mo_390130.main := by
  intro M _ _ _ _ _
  constructor
  · intro n
    refine ⟨?_, deltaBoundingOfSigma⟩
    cases n with
    | zero =>
      intro collect α p hp
      exact collect ⟨hp, zeroFlip hp rfl⟩
    | succ n =>
      intro collect
      exact sigmaBoundingOfPi (piBoundingOfDelta collect)
  · intro n
    exact ⟨piBoundingOfDelta, fun collect => deltaBoundingOfSigma (sigmaBoundingOfPi collect)⟩
