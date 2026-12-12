import OMAStatements.S_mo_110402
import Mathlib

open OMA.S_mo_110402

namespace MO110402

private lemma atZero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (h : IsAddHom f) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f h)

private lemma lastPiece (G L : Nat → Type)
    [∀ r, AddCommGroup (G r)] [∀ r, AddCommGroup (L r)]
    (ι : ∀ r, L (r + 1) → G (r + 1))
    (inj : ∀ r (x y : L (r + 1)), ι r x = ι r y → x = y)
    (n : Nat) (hn : 1 ≤ n) (h : IsSubsingletonGroup (G n)) :
    IsSubsingletonGroup (L n) := by
  cases n with
  | zero => omega
  | succ r =>
    intro x
    exact inj r x 0 ((h _).trans (h _).symm)

end MO110402

open MO110402

theorem OMA.solution : type_of% @OMA.S_mo_110402.main := by
  intro A B E C D H K _ _ _ _ _ _ _ u δ j v p les pairing
  obtain ⟨_, _, hj, hv, exB, exE, exC, onto⟩ := les
  have crit : IsSubsingletonGroup E ↔
      (∀ y : B, ∃ x : A, u x = y) ∧ (∀ x y : C, v x = v y → x = y) := by
    constructor
    · intro h
      refine ⟨fun y => (exB y).mp (h _), ?_⟩
      intro x y heq
      have hz : v (x - y) = 0 := by
        calc
          v (x - y) = v x - v y := map_sub (AddMonoidHom.mk' v hv) x y
          _ = 0 := sub_eq_zero.mpr heq
      obtain ⟨z, hz'⟩ := (exC _).mp hz
      exact sub_eq_zero.mp (hz'.symm.trans ((congrArg j (h z)).trans (atZero hj)))
    · rintro ⟨sur, inj⟩ z
      have hz : j z = 0 := inj _ _ (((exC _).mpr ⟨z, rfl⟩).trans (atZero hv).symm)
      obtain ⟨y, hy⟩ := (exE z).mp hz
      exact hy.symm.trans ((exB y).mpr (sur y))
  have dual : IsSubsingletonGroup E ↔ IsSubsingletonGroup H := by
    obtain ⟨hl, hr, nl, nr⟩ := pairing
    constructor
    · intro h b
      apply nr b
      intro a
      rw [h a]
      exact atZero (f := fun x => p x b) (fun x y => hl x y b)
    · intro h a
      apply nl a
      intro b
      rw [h b]
      exact atZero (f := p a) (hr a)
  refine ⟨⟨crit, fun h => ⟨hv, (crit.mp h).2, onto⟩⟩,
    ⟨dual, dual.symm.trans crit⟩, ?_⟩
  intro m G L _ _ ι π iso hm filt isom
  obtain ⟨base, hi, _, inj, ex⟩ := filt
  obtain ⟨hiSo, mono, epi⟩ := isom
  have vanish : (∀ r : Nat, 1 ≤ r → r ≤ m - 1 → IsSubsingletonGroup (L r)) →
      IsSubsingletonGroup E := by
    intro pieces
    have step : ∀ n : Nat, n ≤ m - 1 → IsSubsingletonGroup (G n) := by
      intro n
      induction n with
      | zero => exact fun _ => base
      | succ r ih =>
        intro bound x
        obtain ⟨y, hy⟩ := (ex r x).mp (ih (by omega) _)
        rw [← hy, pieces (r + 1) (by omega) bound y]
        exact atZero (hi r)
    apply dual.mpr
    intro b
    obtain ⟨x, rfl⟩ := epi b
    rw [step (m - 1) le_rfl x]
    exact atZero hiSo
  refine ⟨vanish, ?_, ?_⟩
  · rintro ⟨x, hx⟩ h
    have hg : IsSubsingletonGroup (G (m - 1)) := by
      intro y
      exact mono y 0 (((dual.mp h) _).trans ((dual.mp h) _).symm)
    exact hx (lastPiece G L ι inj (m - 1) (by omega) hg x)
  · intro d e s he hs neg
    have bound : ((d : Int) - 4) * (e : Int) < s → IsSubsingletonGroup E := by
      intro h
      apply vanish
      intro r hr _
      apply neg r hr
      exact sub_neg.mpr (lt_of_lt_of_le h (le_mul_of_one_le_left hs (by omega)))
    refine ⟨bound, ?_, ?_⟩
    · intro hd
      apply bound
      exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (by omega) (by omega)) hs
    · intro hd hs'
      apply bound
      subst d
      simpa using (show (0 : Int) < s by omega)
