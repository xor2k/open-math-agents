import OMAStatements.S_mo_275693

open OMA.S_mo_275693

namespace BarrattProof

variable {X : PointedSet} {p q : Nat}

def project (a : GammaFilt X p q) : DpSimplex X p q :=
  if h : a.1.val = p then h ▸ a.2 else dpPt X p q

lemma lower (a : GammaFilt X p q) (ha : a.1.val < p) :
    project a = dpPt X p q := by
  simp [project, Nat.ne_of_lt ha]

lemma projectTop (y : DpSimplex X p q) :
    project (X := X) (p := p) (q := q) ⟨⟨p, Nat.lt_succ_self p⟩, y⟩ = y := by
  simp [project]

def descend : FiltQuot X p q → DpSimplex X p q :=
  Quot.lift project (by
    intro a b r
    cases r with
    | collapse_lower b ha hb => rw [lower a ha, lower b hb]
    | collapse_to_top_pt ha => rw [lower a ha]; exact (projectTop _).symm)

def top (y : DpSimplex X p q) : FiltQuot X p q :=
  Quot.mk (FiltQuotRel X p q) ⟨⟨p, Nat.lt_succ_self p⟩, y⟩

lemma retract (x : FiltQuot X p q) : top (descend x) = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨⟨k, hk⟩, y⟩
  by_cases h : k = p
  · subst k
    exact congrArg top (projectTop (p := p) y)
  · have hl : k < p := by omega
    let a : GammaFilt X p q := ⟨⟨k, hk⟩, y⟩
    exact (congrArg top (lower a hl)).trans
      (Quot.sound (FiltQuotRel.collapse_to_top_pt a hl)).symm

lemma sumBound (n : Nat) (f : Fin p → Nat) (h : ∀ i, n ≤ f i) :
    n * p ≤ finSum f := by
  induction p with
  | zero => simp [finSum]
  | succ p ih =>
    rw [finSum, Nat.mul_succ, Nat.add_comm (n * p)]
    exact Nat.add_le_add (h _) (ih (fun i => f i.succ) (fun i => h i.succ))

lemma constantSum (n p : Nat) : finSum (fun _ : Fin p => n) = n * p := by
  induction p with
  | zero => simp [finSum]
  | succ p ih => rw [finSum, ih, Nat.mul_succ, Nat.add_comm]

lemma smash {n : Nat} (H : BarrattEcclesHomology n) (p : Nat) (hp : 1 ≤ p) :
    ∀ i, i < n * p → H.H_smash p i := by
  induction p with
  | zero => omega
  | succ p ih =>
    intro i hi
    by_cases h : p = 0
    · subst p
      exact H.base_vanish i (by simpa using hi)
    have hp' : 1 ≤ p := by omega
    rw [Nat.mul_succ] at hi
    have splitDeg (a b : Nat) (hab : a + b ≤ i) :
        H.H_smash p a ∨ H.H_smash 1 b := by
      by_cases ha : a < n * p
      · exact Or.inl (ih hp' a ha)
      · exact Or.inr (H.base_vanish b (by omega))
    exact H.kunneth_step p i hp' (fun a b e => splitDeg a b (by omega))
      (fun a b e => splitDeg a b (by omega))

lemma extended {n : Nat} (H : BarrattEcclesHomology n) (p i : Nat)
    (hp : 1 ≤ p) (hi : i < n * p) : H.H_Dp p i :=
  H.serre_converge p i fun s t e =>
    H.e2_from_coeff p s t (smash H p hp t (by omega))

end BarrattProof

open BarrattProof

theorem OMA.solution : type_of% @OMA.S_mo_275693.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X p q hp hx z
    refine Quot.inductionOn z ?_
    rintro ⟨w, _ | ⟨f, hf⟩⟩
    · exact Quot.sound (DpRel.base w (fun _ => Perm.id p))
    · exact (hf ⟨0, hp⟩ (hx _)).elim
  · intro X p q _
    exact ⟨descend, top, retract, fun y => projectTop y⟩
  · intro C n p h
    have hs : IsReducedAbove (cwSmashPow C p) (n * p) :=
      fun e => sumBound n (fun i : Fin p => C.dim (e i)) (fun i => h (e i))
    exact ⟨hs, fun c => Nat.le_trans (hs c.2) (Nat.le_add_left _ c.1)⟩
  · intro n H p i hp hi
    exact ⟨smash H p hp i hi, extended H p i hp hi⟩
  · intro n H F _
    have rel (p i : Nat) (hp : 1 ≤ p) (hi : i < 2 * n) : F.H_rel p i := by
      induction p with
      | zero => omega
      | succ p ih =>
        by_cases h : p = 0
        · subst p
          exact F.rel_base i
        have hp' : 1 ≤ p := by omega
        apply F.les_step p i hp' (ih hp')
        apply extended H _ _ hp
        rw [Nat.mul_comm 2] at hi
        exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left n (by omega))
    exact ⟨rel, fun i hi => F.colimit_step i (fun p hp => rel p i hp hi)⟩
  · intro n p
    exact ⟨fun _ => Nat.le_refl n, fun _ => (), constantSum n p⟩
