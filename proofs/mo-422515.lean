import OMAStatements.S_mo_422515

open OMA.S_mo_422515

namespace Transport

variable {D : Type} {M : Arithmetic D}

lemma inj (h : Peano M) : Function.Injective (numeral M) := by
  intro m n e
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (h.2.1 _ e.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact (h.2.1 _ e).elim
    | succ n => exact congrArg Nat.succ (ih (h.1 e))

lemma onto (h : Peano M) : Function.Surjective (numeral M) := by
  apply h.2.2.2.2.2.2 (fun a => ∃ n, numeral M n = a)
  · exact ⟨0, rfl⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n+1, rfl⟩

lemma add (h : Peano M) (m n : ℕ) :
    M.add (numeral M m) (numeral M n) = numeral M (m + n) := by
  induction n with
  | zero => exact h.2.2.1 _
  | succ n ih =>
    exact (h.2.2.2.1 _ (numeral M n)).trans (congrArg M.succ ih)

lemma mul (h : Peano M) (m n : ℕ) :
    M.mul (numeral M m) (numeral M n) = numeral M (m * n) := by
  induction n with
  | zero => exact h.2.2.2.2.1 _
  | succ n ih =>
    exact (h.2.2.2.2.2.1 (numeral M m) (numeral M n)).trans
      ((congrArg (fun a => M.add a (numeral M m)) ih).trans (add h (m*n) m))

lemma transfer (h : Peano M) (p : Formula)
    (x : ℕ → D) (X : ℕ → D → Prop) (y : ℕ → ℕ) (Y : ℕ → ℕ → Prop)
    (hx : ∀ i, x i = numeral M (y i))
    (hX : ∀ i n, X i (numeral M n) ↔ Y i n) :
    holds M p x X ↔ holds standard p y Y := by
  induction p generalizing x X y Y with
  | falsum => rfl
  | eq i j =>
    simp only [holds, hx]
    exact (inj h).eq_iff
  | zero i =>
    simp only [holds, hx]
    exact (inj h).eq_iff (a := y i) (b := 0)
  | succ i j =>
    simp only [holds, hx]
    exact (inj h).eq_iff (a := (y i).succ) (b := y j)
  | add i j k =>
    simp only [holds, hx, add h]
    exact (inj h).eq_iff
  | mul i j k =>
    simp only [holds, hx, mul h]
    exact (inj h).eq_iff
  | mem i j =>
    simp only [holds, hx, hX]
  | imp p q ip iq =>
    simp only [holds, ip x X y Y hx hX, iq x X y Y hx hX]
  | allNum i p ih =>
    simp only [holds]
    rw [(onto h).forall]
    apply forall_congr'
    intro a
    apply ih _ _ _ _ _ hX
    intro j
    by_cases e : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne e, hx]
  | allSet i p ih =>
    simp only [holds]
    constructor
    · intro f P
      let Q : D → Prop := fun a => ∃ n, numeral M n = a ∧ P n
      refine (ih x (Function.update X i Q) y (Function.update Y i P) hx ?_).mp (f Q)
      intro j n
      by_cases e : j = i
      · subst j
        simp [Q, (inj h).eq_iff]
      · simp only [Function.update_of_ne e, hX]
    · intro f Q
      let P := fun n => Q (numeral M n)
      refine (ih x (Function.update X i Q) y (Function.update Y i P) hx ?_).mpr (f P)
      intro j n
      by_cases e : j = i
      · subst j
        simp only [Function.update_self, P]
      · simp only [Function.update_of_ne e, hX]

lemma std : Peano standard := by
  refine ⟨fun _ _ e => Nat.succ.inj e, Nat.succ_ne_zero, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro P b s n
  exact Nat.rec b s n

end Transport

theorem OMA.solution : type_of% @OMA.S_mo_422515.main := by
  intro p n
  constructor
  · intro f
    have e : numeral standard n = n := by
      clear f
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg Nat.succ ih
    simpa only [e] using f ℕ standard Transport.std
  · intro f D M h
    exact (Transport.transfer h p (fun _ => numeral M n) (fun _ _ => False)
      (fun _ => n) (fun _ _ => False) (fun _ => rfl) (fun _ _ => Iff.rfl)).mpr f
