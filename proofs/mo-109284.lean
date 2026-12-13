import OMAStatements.S_mo_109284
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_109284

namespace WritheProof

private lemma flip_val (s : Sign) : s.flip.val = -s.val := by
  cases s <;> rfl

private lemma differences (cs : List Crossing) :
    othersSelfWrithe true false cs - othersSelfWrithe false false cs = interArcWrithe cs ∧
    othersSelfWrithe false false cs - othersSelfWrithe true true cs = interArcWrithe cs := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨a, b, s⟩ := c
    cases a <;> cases b <;>
      simp [othersSelfWrithe, interArcWrithe, sameComp, unorientedFactor] at ih ⊢ <;>
      omega

private lemma mirror_sum (p r : Bool) (cs : List Crossing) :
    othersSelfWrithe p r (cs.map (fun c => { c with sign := c.sign.flip })) =
      -othersSelfWrithe p r cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [othersSelfWrithe, List.map_cons, List.sum_cons, flip_val] at ih ⊢
    rw [ih]
    split_ifs <;> simp [mul_neg] <;> omega

private lemma no_pairs (cs : List Crossing)
    (h : ∀ c ∈ cs, ¬((c.s1 = Strand.p1 ∧ c.s2 = Strand.p2) ∨
      (c.s1 = Strand.p2 ∧ c.s2 = Strand.p1))) :
    interArcWrithe cs = 0 := by
  unfold interArcWrithe
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨⟨a, b, s⟩, hc, rfl⟩ := List.mem_map.mp hx
  have hn := h _ hc
  cases a <;> cases b <;> simp at hn ⊢

end WritheProof

open WritheProof

theorem OMA.solution : type_of% @OMA.S_mo_109284.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, s, cs⟩
    constructor
    · cases p <;> simp [selfWrithe, FocusedLink.flipCenter, meanWrithe, flip_val] <;> omega
    · cases p <;> simp [meanWrithe, orientedSmoothWrithe, unorientedSmoothWrithe] <;>
        exact differences cs
  · intro D
    refine ⟨rfl, ?_, mirror_sum _ _ _, mirror_sum _ _ _, mirror_sum _ _ _, ?_⟩
    · simp only [selfWrithe, FocusedLink.mirror, flip_val, mirror_sum]
      split <;> omega
    · rw [← (differences D.mirror.others).1, ← (differences D.others).1]
      simp only [FocusedLink.mirror, mirror_sum]
      omega
  · intro cs extra h
    have hz : interArcWrithe extra = 0 := by
      apply no_pairs
      rintro ⟨a, b, s⟩ hc
      have hd := h _ hc
      cases a <;> cases b <;> simp [isDisjointCrossing] at hd ⊢
    unfold interArcWrithe at hz ⊢
    rw [List.map_append, List.sum_append, hz, add_zero]
  · rintro ⟨p, s, cs⟩ h
    have hz := no_pairs cs h
    have hd := differences cs
    cases p <;> simp [meanWrithe, orientedSmoothWrithe, unorientedSmoothWrithe, hz] <;>
      omega
  · intro s ext
    cases s <;> simp [interArcWrithe, Sign.flip, Sign.val] <;> omega
  · decide
