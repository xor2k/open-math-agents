import OMAStatements.S_mo_225349
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_225349

theorem pos_iff {L : Sig} (K : Kripke L) (p : Fm L) (hp : Pos p) :
    ∀ w e, (Force K w e p ↔ Sat (K.str w) e p) := by
  induction hp with
  | rel r a => intro w e; simp only [Force, Sat]
  | eq s t => intro w e; simp only [Force, Sat]
  | fls => intro w e; simp only [Force, Sat]
  | and _ _ h1 h2 => intro w e; simp only [Force, Sat, h1, h2]
  | or _ _ h1 h2 => intro w e; simp only [Force, Sat, h1, h2]
  | ex _ h => intro w e; simp only [Force, Sat, h]

theorem geo_imp {L : Sig} (K : Kripke L) (s : Fm L) (hs : Geo s) :
    ∀ w e, Force K w e s → Sat (K.str w) e s := by
  induction hs with
  | pos hp => intro w e h; exact (pos_iff K _ hp w e).1 h
  | imp hp hq =>
    intro w e h
    simp only [Force] at h
    simp only [Sat]
    intro h1
    have h2 := h w (K.refl w)
    simp only [K.tr_refl] at h2
    exact (pos_iff K _ hq w e).1 (h2 ((pos_iff K _ hp w e).2 h1))
  | all _ ih =>
    intro w e h
    simp only [Force] at h
    simp only [Sat]
    intro d
    have h2 := h w (K.refl w) d
    simp only [K.tr_refl] at h2
    exact ih w _ h2

def one {L : Sig} {D : Type} (M : Str L D) : Kripke L where
  W := Unit
  le _ _ := True
  refl _ := trivial
  trans _ _ _ _ _ := trivial
  D _ := D
  str _ := M
  tr _ _ _ d := d
  tr_refl _ _ := rfl
  tr_trans _ _ _ _ _ _ := rfl
  tr_fn _ _ _ _ _ := rfl
  tr_rl _ _ _ _ _ h := h

theorem one_iff {L : Sig} {D : Type} (M : Str L D) (p : Fm L) :
    ∀ (e : ℕ → D), (Force (one M) () e p ↔ Sat M e p) := by
  induction p with
  | rel r a => intro e; exact Iff.rfl
  | eq s t => intro e; exact Iff.rfl
  | fls => intro e; exact Iff.rfl
  | and p q h1 h2 => intro e; exact and_congr (h1 e) (h2 e)
  | or p q h1 h2 => intro e; exact or_congr (h1 e) (h2 e)
  | imp p q h1 h2 =>
    intro e
    exact ⟨fun h x => (h2 e).1 (h () trivial ((h1 e).2 x)),
      fun h _ _ x => (h2 e).2 (h ((h1 e).1 x))⟩
  | all p h =>
    intro e
    exact ⟨fun g d => (h _).1 (g () trivial d), fun g _ _ d => (h _).2 (g d)⟩
  | ex p h => intro e; exact exists_congr fun d => h _

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_225349.main := by
  intro L
  refine ⟨OMA_Helpers.pos_iff, OMA_Helpers.geo_imp, ?_, ?_⟩
  · intro G s hs h K hK w e
    exact OMA_Helpers.geo_imp K s hs w e (h K hK w e)
  · intro G s h D M hM e
    exact h (OMA_Helpers.one M)
      (fun _ e g hg => (OMA_Helpers.one_iff M g e).2 (hM e g hg)) () e
