import OMAStatements.S_mo_233637
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_233637

namespace LocalCohomProof

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma atZero {f : A → B} (h : IsAddHom f) : f 0 = 0 := by
  have e := h 0 0
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero (f 0)).symm)

lemma middle {f : A → B} {g : B → C} (hf : IsAddHom f) (he : IsExactAt f g)
    (ha : IsSubsingletonGroup A) (hc : IsSubsingletonGroup C) :
    IsSubsingletonGroup B := by
  intro b
  obtain ⟨a, rfl⟩ := (he b).mp (hc _)
  rw [ha a, atZero hf]

lemma bound {H : Nat → Type} [∀ i, AddCommGroup (H i)] {t d : Nat}
    (ht : HasDepth H t) (hd : HasDim H d) : t ≤ d :=
  Nat.le_of_not_gt fun h => hd.2 (ht.1 d h)

end LocalCohomProof

open LocalCohomProof

theorem OMA.solution : type_of% @OMA.S_mo_233637.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H inst
    refine ⟨fun _ _ => bound, ?_, ?_, ?_⟩
    · intro a b ha hb
      exact Nat.le_antisymm (Nat.le_of_not_gt fun h => hb.2 (ha.1 b h))
        (Nat.le_of_not_gt fun h => ha.2 (hb.1 a h))
    · intro a b ha hb
      exact Nat.le_antisymm (Nat.le_of_not_gt fun h => ha.2 (hb.1 a h))
        (Nat.le_of_not_gt fun h => hb.2 (ha.1 b h))
    · intro t d ht hd
      constructor
      · rintro rfl i hi
        exact (Nat.lt_or_gt_of_ne hi).elim (ht.1 i) (hd.1 i)
      · exact fun h => Classical.byContradiction fun ne => ht.2 (h t ne)
  · intro H K instH instK iso
    have equiv (i : Nat) : IsSubsingletonGroup (H i) ↔ IsSubsingletonGroup (K i) := by
      obtain ⟨f, hf, inj, surj⟩ := iso i
      constructor
      · intro h y
        obtain ⟨x, rfl⟩ := surj y
        rw [h x, atZero hf]
      · intro h x
        exact inj x 0 ((h _).trans (h _).symm)
    simp only [HasDepth, HasDim, equiv, iff_self, implies_true, and_self]
  · intro R instR H instH s hs
    have ideal (i : Nat) : IsIdeal (Annihilator (s i)) := by
      obtain ⟨_, mul, add, dist⟩ := hs i
      refine ⟨fun x => atZero (f := fun r => s i r x) (fun r u => add r u x), ?_, ?_⟩
      · intro r u hr hu x
        rw [add, hr x, hu x, zero_add]
      · intro r u hu x
        rw [mul, hu x, atZero (f := s i r) (dist r)]
    have one (i : Nat) : IsSubsingletonGroup (H i) ↔ Annihilator (s i) 1 :=
      ⟨fun h x => h _, fun h x => ((hs i).1 x).symm.trans (h x)⟩
    have cm (t d : Nat) (ht : HasDepth H t) (hd : HasDim H d) :
        t = d ↔ ∀ i, i < d → Annihilator (s i) 1 := by
      constructor
      · rintro rfl i hi
        exact (one i).mp (ht.1 i hi)
      · intro h
        exact Nat.le_antisymm (bound ht hd)
          (Nat.le_of_not_gt fun lt => ht.2 ((one t).mpr (h t lt)))
    refine ⟨ideal, ?_, one, ?_, cm, ?_⟩
    · intro d
      exact ⟨fun i _ => (ideal i).1,
        fun x y hx hy i hi => (ideal i).2.1 x y (hx i hi) (hy i hi),
        fun r x hx i hi => (ideal i).2.2 r x (hx i hi)⟩
    · intro i
      exact ⟨fun h r x => h _, fun h => (one i).mpr (h 1)⟩
    · intro t d m p ht hd maximal lower hp proper contains
      have sub (r : R) (hr : m r) : p r := contains r fun i hi => lower i hi r hr
      have rev := (maximal p hp sub).resolve_right proper
      exact ⟨Nat.lt_of_le_of_ne (bound ht hd)
        (fun e => proper (contains 1 ((cm t d ht hd).mp e))), fun r => ⟨rev r, sub r⟩⟩
  · intro H K L instH instK instL α β δ les
    obtain ⟨ha, _, hd, inj, ab, _, da⟩ := les
    refine ⟨fun _ h k i hi => middle (ha i) (ab i) (h i hi) (k i hi), ?_,
      fun _ h k i hi => middle (ha i) (ab i) (h i hi) (k i hi)⟩
    intro t h k i hi
    cases i with
    | zero =>
      intro x
      exact inj x 0 ((h 0 hi _).trans (h 0 hi _).symm)
    | succ i => exact middle (hd i) (da i) (k i hi) (h _ hi)
