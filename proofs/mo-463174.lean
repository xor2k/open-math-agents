import OMAStatements.S_mo_463174

/-!
Source: https://mathoverflow.net/questions/463174
Credit: @Kay0k1

First two columns for a coinduced coefficient module in the proposed
second-stage group cohomology. With translation on the G argument and
arbitrary additive coefficients, invariants are exactly constant functions
and every inhomogeneous 1-cocycle has an explicit primitive. A commuting
action on a second coordinate is allowed via arbitrary function coefficients.
No identification of Morava coefficients or spectral sequence convergence.
-/

open OMA.S_mo_463174

theorem OMA.solution : type_of% @OMA.S_mo_463174.main := by
  intro G _ _ A _
  constructor
  · intro f
    constructor
    · intro h
      exact ⟨f 1, fun x => by simpa using h x 1⟩
    · rintro ⟨a,ha⟩ g x
      rw [ha,ha]
  · intro c
    constructor
    · intro hc
      have h (g x : G) : c (x*g) 1 = c x 1 + c g x := by simpa using hc x g 1
      refine ⟨fun x => c x 1, ?_, ?_, ?_⟩
      · have he := h 1 1
        rw [one_mul] at he
        exact add_left_cancel (show c 1 1 + c 1 1 = c 1 1 + 0 by rw [add_zero]; exact he.symm)
      · intro g x
        dsimp only
        rw [h]
        abel
      · intro d hd x
        dsimp only
        rw [hd,one_mul,sub_add_cancel]
    · rintro ⟨b,_,hb,_⟩ g k x
      rw [hb,hb,hb,mul_assoc]
      abel
