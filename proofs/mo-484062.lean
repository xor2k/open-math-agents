import OMAStatements.S_mo_484062

/-!
Source: https://mathoverflow.net/questions/484062
Credit: @Kay0k1

Preservation criterion for ordinary diamond under small chain-condition
forcing. A ground diamond guesses codes for membership witnesses indexed
below kappa. Evaluate each guess against the generic filter restricted
to the guessing stage. This yields extension diamond provided extension
clubs contain ground clubs, the pairing map is closed on a ground club,
and each new subset has a ground code with bounded witness indices at
each coordinate. The latter bounds model small deciding antichains.
The club and name facts are hypotheses, not a forcing construction.
No Laver diamond preservation is asserted.
-/

open OMA.S_mo_484062

theorem OMA.solution : type_of% @OMA.S_mo_484062.main := by
  intro K inst old new clubs more pair G d diamond refineClub inter closed names
  intro X hX C hC
  obtain ⟨Y,hY,b,hb,eval,bound⟩ := names X hX
  obtain ⟨B,hB,sub⟩ := refineClub C hC
  obtain ⟨a,⟨ha,hpair,hbound⟩,guess⟩ :=
    diamond Y hY _ (inter B hB _ (inter _ closed _ hb))
  refine ⟨a,sub ha,?_⟩
  intro i hi
  rw [eval i]
  constructor
  · rintro ⟨_,p,hp,ltp,hcode⟩
    exact ⟨p,hp,(guess _ (hpair i hi p ltp)).mp hcode⟩
  · rintro ⟨p,hp,hcode⟩
    have ltp := lt_of_le_of_lt (bound i p hcode) (hbound i hi)
    exact ⟨hi,p,hp,ltp,(guess _ (hpair i hi p ltp)).mpr hcode⟩
