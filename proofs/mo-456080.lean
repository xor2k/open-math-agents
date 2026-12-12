import OMAStatements.S_mo_456080

namespace OMA.S_mo_456080.H
open OMA.S_mo_456080

theorem homog (x : Cochain) (d : Nat) (h : IsHomog x d) :
    (d = 0 ∧ ∃ a b : Rat, x = (a, b, 0)) ∨ (d = 1 ∧ ∃ c : Rat, x = (0, 0, c)) := by
  obtain ⟨a, b, c⟩ := x
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left; exact ⟨h1, a, b, by simp_all⟩
  · right; exact ⟨h1, c, by simp_all⟩

end OMA.S_mo_456080.H

open OMA.S_mo_456080 in
theorem OMA.solution : type_of% @OMA.S_mo_456080.main := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_,?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨a, b, c⟩; simp [diff, cZero]
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [cup, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩; simp [cup, cOne]
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [diff, cup, cAdd, cSgn, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [diff, cup, cup1, cAdd, cSub, cSgn, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [cup, cup1, cAdd, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro H
    have := H e0 e01 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
    simp [cup, e0, e01, cSmul, koszulSign] at this
  · simp [cup, e0, e01]
  · intro x y dx dy hx hy
    rcases H.homog x dx hx with ⟨rfl, a, b, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
    rcases H.homog y dy hy with ⟨rfl, a', b', rfl⟩ | ⟨rfl, c', rfl⟩ <;>
    · simp only [symCup, cup, cAdd, cSmul, koszulSign, Prod.mk.injEq]
      norm_num
      try (refine ⟨?_, ?_⟩ <;> ring)
      try ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [diff, symCup, cup, cSmul, cAdd, cSgn, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [diff, symCup, cup, cup1, cSmul, cAdd, cSub, cSgn, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro h
    have h3 := congrArg (fun p : Cochain => p.2.2) h
    simp only [symCup, cup, e0, e01, cSmul, cAdd] at h3
    norm_num at h3
    have h5 := congrArg (· * 4) h3
    ring_nf at h5
    norm_num at h5
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [diff, m3, symCup, cup, cSmul, cAdd, cSub, cSgn, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro x y z dx dy dz hx hy hz
    rcases H.homog x dx hx with ⟨rfl, a, b, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
    rcases H.homog y dy hy with ⟨rfl, a', b', rfl⟩ | ⟨rfl, c', rfl⟩ <;>
    rcases H.homog z dz hz with ⟨rfl, a'', b'', rfl⟩ | ⟨rfl, c'', rfl⟩ <;>
    · simp only [m3, cAdd, cSmul, koszulSign, cZero, Prod.mk.injEq]
      norm_num
      try (constructor <;> ring)
  · intro q; simp [diff, sdrI, cZero]
  · rfl
  · intro q r
    simp only [sdrI, cup, symCup, cSmul, cAdd, Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> first | ring | norm_num
  · rintro ⟨a, b, c⟩; simp [sdrP, diff]
  · intro q; simp only [sdrP, sdrI]; ring
  · rintro ⟨a, b, c⟩
    simp only [diff, sdrH, sdrI, sdrP, cAdd, cSub, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
