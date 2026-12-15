import OMAStatements.S_mo_431226

open OMA.S_mo_431226

namespace TelescopeProof

variable (A : AbGroup) (k : Nat)

lemma mul_zero : nsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nsmul, ih, A.add_zero]

lemma cancel (x y : A.Carrier) : A.add x (A.neg y) = A.zero ↔ x = y := by
  constructor
  · intro h
    calc
      x = A.add x (A.add (A.neg y) y) := by
        rw [A.add_comm (A.neg y), A.add_neg, A.add_zero]
      _ = y := by rw [← A.add_assoc, h, A.zero_add]
  · rintro rfl
    exact A.add_neg x

lemma transport_zero {B : AbGroup} (h : A = B) (x : A.Carrier) :
    (h ▸ x : B.Carrier) = B.zero ↔ x = A.zero := by
  cases h
  exact Iff.rfl

lemma vanish (d : A.Carrier → A.Carrier) (hd : ∀ x, d (nsmul A k x) = x)
    (N : Nat) (c : Nat → A.Carrier) (hc : ∀ m, N ≤ m → c m = A.zero)
    (ht : ∀ m, c (m+1) = nsmul A k (c m)) : c 0 = A.zero := by
  induction N generalizing c with
  | zero => exact hc 0 (Nat.le_refl 0)
  | succ N ih =>
    have h : c 1 = A.zero :=
      ih (fun m => c (m+1)) (fun m hm => hc _ (Nat.succ_le_succ hm))
        (fun m => ht (m+1))
    rw [ht 0] at h
    exact (hd (c 0)).symm.trans ((congrArg d (h.trans (mul_zero A k).symm)).trans (hd _))

lemma reduceSeq (d : A.Carrier → A.Carrier) (hd : ∀ x, nsmul A k (d x) = x)
    (N : Nat) (f : Nat → A.Carrier) (hf : ∀ m, N ≤ m → f m = A.zero) :
    ∃ a, EqModTelescope A k f (singleZero A a) := by
  induction N generalizing f with
  | zero =>
    refine ⟨A.zero, fun _ => A.zero, ⟨0, fun _ _ => rfl⟩, ?_⟩
    intro m
    rw [hf m (Nat.zero_le m)]
    cases m with
    | zero => exact (A.zero_add _).symm
    | succ m =>
      rw [singleZero, telescopeMap, A.zero_add, mul_zero, A.add_neg]
  | succ N ih =>
    obtain ⟨a, c, ⟨M, hc⟩, he⟩ :=
      ih (fun m => f (m+1)) (fun m hm => hf _ (Nat.succ_le_succ hm))
    let b := d (A.neg a)
    let t : Nat → A.Carrier
      | 0 => b
      | m+1 => c m
    refine ⟨A.add (f 0) (A.neg b), t, ⟨M+1, ?_⟩, ?_⟩
    · intro m hm
      cases m with
      | zero => exact False.elim (Nat.not_succ_le_zero M hm)
      | succ m => exact hc m (Nat.le_of_succ_le_succ hm)
    · intro m
      cases m with
      | zero =>
        change f 0 = A.add (A.add (f 0) (A.neg b)) b
        rw [A.add_assoc, A.add_comm (A.neg b), A.add_neg, A.add_zero]
      | succ m =>
        rw [singleZero, A.zero_add]
        refine (he m).trans ?_
        cases m with
        | zero =>
          change A.add a (c 0) = A.add (c 0) (A.neg (nsmul A k (d (A.neg a))))
          have hn : A.neg (A.neg a) = a :=
            (cancel A _ a).mp (by rw [A.add_comm, A.add_neg])
          rw [hd, hn, A.add_comm a]
        | succ m => exact A.zero_add _

end TelescopeProof

open TelescopeProof

theorem OMA.solution : type_of% @OMA.S_mo_431226.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L H n
    exact ⟨L.exact_pi0 H n, L.exact_piM H n, fun w => (L.exact_pi1 H n w).symm⟩
  · intro A k a h m
    induction m with
    | zero => exact h 0
    | succ m ih =>
      have e := (cancel A (a (m+1)) (nsmul A k (a m))).mp (h (m+1))
      rw [ih, mul_zero] at e
      exact e
  · intro L H n hinj
    refine ⟨fun z => (L.exact_piM H n z).mp (hinj _ ?_), L.exact_pi0 H n⟩
    exact (L.exact_pi1 H n _).mpr ⟨z, rfl⟩
  · intro L H n k h1 h2 e1 e2
    constructor
    · intro x
      rw [L.exact_pi0 H n]
      exact exists_congr fun y => by rw [e1 y]
    · intro w
      rw [← L.exact_pi1 H n w, e2 w]
      exact transport_zero _ h2 _
  · intro A k d hr hl
    constructor
    · rintro a ⟨c, ⟨N, hc⟩, he⟩
      have h : a = A.add A.zero (c 0) := he 0
      rw [A.zero_add] at h
      refine h.trans (vanish A k d hl N c hc ?_)
      intro m
      have e := he (m+1)
      rw [singleZero, A.zero_add, telescopeMap] at e
      exact (cancel A _ _).mp e.symm
    · rintro f ⟨N, hf⟩
      exact reduceSeq A k d hr N f hf
