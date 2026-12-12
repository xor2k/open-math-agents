import OMAStatements.S_mo_68839
import Mathlib.Algebra.Group.Basic

namespace OMA.Mo68839

open OMA.S_mo_68839

private theorem rel_equiv {C : ℕ → Type*} [∀ i, AddCommGroup (C i)]
    (d : ∀ i, C i →+ C (i + 1)) (n : ℕ) : Equivalence (CohomRel d n) := by
  constructor
  · intro x
    exact ⟨0, by rw [map_zero, sub_self]⟩
  · rintro x y ⟨z, hz⟩
    exact ⟨-z, by rw [map_neg, hz, neg_sub]⟩
  · rintro x y z ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [map_add, hu, hv, sub_add_sub_cancel]⟩

variable {C : ℕ → Type*} {D : ℕ → Type*}
  [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]
  (dC : ∀ i, C i →+ C (i + 1)) (dD : ∀ i, D i →+ D (i + 1))
  (f : ∀ i, C i →+ D i)
  (hf : ∀ i x, dD i (f i x) = f (i + 1) (dC i x))

include hf

private theorem map_closed (n : ℕ) (x : Cocycles dC n) :
    dD (n + 1) (f (n + 1) x.1) = 0 := by
  rw [hf, x.2, map_zero]

private def mapCohom (n : ℕ) : Cohom dC n → Cohom dD n :=
  Quot.lift
    (fun x => Quot.mk (CohomRel dD n) ⟨f (n + 1) x.1, map_closed dC dD f hf n x⟩)
    (by
      rintro x y ⟨z, hz⟩
      apply Quot.sound
      refine ⟨f n z, ?_⟩
      change dD n (f n z) = f (n + 1) x.1 - f (n + 1) y.1
      rw [hf, hz, map_sub])

end OMA.Mo68839

open OMA.S_mo_68839 OMA.Mo68839 in
theorem OMA.solution : type_of% @OMA.S_mo_68839.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ C _ d act hc n
    let Hact : G → Cohom d n → Cohom d n :=
      fun g => mapCohom d d (fun i => act i g) (fun i x => hc.2.2.2 i g x) n
    refine ⟨rel_equiv d n, Hact, ?_, ?_, ?_⟩
    · intros
      rfl
    · intro c
      refine Quot.inductionOn c ?_
      intro x
      exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (hc.2.1 (n + 1) x.1))
    · intro g h c
      refine Quot.inductionOn c ?_
      intro x
      exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (hc.2.2.1 (n + 1) g h x.1))
  · intro G _ C D _ _ dC actC dD actD hC hD f hf n HactC HactD hactC hactD
    let Hf := mapCohom dC dD f hf.1 n
    have Hf_mk (x : Cocycles dC n) (hx : dD (n + 1) (f (n + 1) x.1) = 0) :
        Hf (Quot.mk _ x) = Quot.mk _ ⟨f (n + 1) x.1, hx⟩ := rfl
    have heq : ∀ g c, Hf (HactC g c) = HactD g (Hf c) := by
      intro g c
      refine Quot.inductionOn c ?_
      intro x
      have hc := map_closed dC dC (fun i => actC i g) (fun i y => hC.2.2.2 i g y) n x
      have hz := map_closed dC dD f hf.1 n x
      have hfc := map_closed dC dD f hf.1 n ⟨actC (n + 1) g x.1, hc⟩
      have hdf := map_closed dD dD (fun i => actD i g) (fun i y => hD.2.2.2 i g y) n
        ⟨f (n + 1) x.1, hz⟩
      rw [hactC g x hc, Hf_mk _ hfc, Hf_mk x hz, hactD g _ hdf]
      exact congrArg (Quot.mk (CohomRel dD n)) (Subtype.ext (hf.2 (n + 1) g x.1))
    refine ⟨Hf, Hf_mk, heq, ?_, ?_⟩
    · intro f' Hf' Hf'_mk hclosed hhom c
      obtain ⟨h, hh⟩ := hhom
      refine Quot.inductionOn c ?_
      intro x
      rw [Hf_mk x (map_closed dC dD f hf.1 n x), Hf'_mk x (hclosed x)]
      apply Quot.sound
      refine ⟨h n x.1, ?_⟩
      have hhx := hh x.1
      rw [x.2, map_zero, add_zero] at hhx
      exact hhx.symm
    · intro Hinv hl hr g c
      calc
        Hinv (HactD g c) = Hinv (HactD g (Hf (Hinv c))) :=
          congrArg (fun y => Hinv (HactD g y)) (hr c).symm
        _ = Hinv (Hf (HactC g (Hinv c))) := by rw [heq]
        _ = _ := hl _
  · intro G _ C _ d act hc
    constructor
    · intro n x hx g
      rw [← hc.2.2.2 n g x, hx g]
    · intro n Hact hact x hx g
      have hg := map_closed d d (fun i => act i g) (fun i y => hc.2.2.2 i g y) n x
      rw [hact g x hg]
      exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (hx g))
  · intro G _ C _ d act π hc hp
    let dLim (n : ℕ) (s : InvLim C π n) : InvLim C π (n + 1) :=
      ⟨fun k => d k n (s.1 k), fun k => by rw [← (hp k).1, s.2 k]⟩
    let actLim (n : ℕ) (g : G) (s : InvLim C π n) : InvLim C π n :=
      ⟨fun k => act k n g (s.1 k), fun k => by rw [(hp k).2, s.2 k]⟩
    refine ⟨dLim, actLim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · intros
      rfl
    · intro n s k
      exact (hc k).1 n (s.1 k)
    · intro n s
      exact Subtype.ext (funext fun k => (hc k).2.1 n (s.1 k))
    · intro n g h s
      exact Subtype.ext (funext fun k => (hc k).2.2.1 n g h (s.1 k))
    · intro n g s
      exact Subtype.ext (funext fun k => (hc k).2.2.2 n g (s.1 k))
    · intro m n Hactm hm s hs g hgs
      exact hm g ⟨s.1 m, hs m⟩ hgs
