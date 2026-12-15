import OMAStatements.S_mo_383949
import Mathlib.Data.Int.Cast.Lemmas

open OMA.S_mo_383949

namespace Whitney

private theorem factor {R : Type} [CommRing R] {H : CohomGrading R}
    {S₁ S₂ S : Type} [CommRing S₁] [CommRing S₂] [CommRing S]
    {G₁ : GysinData H S₁} {G₂ : GysinData H S₂} {G : GysinData H S}
    (C : GysinSumCover G₁ G₂ G) :
    ∃ c : R, H.deg c 0 ∧ G₁.euler * G₂.euler = c * G.euler := by
  apply G.gysin_exact
  · rw [C.rank_eq, Nat.mul_add]
    exact H.deg_mul G₁.euler_deg G₂.euler_deg
  · rw [map_mul]
    apply C.cup_vanish
    · rw [C.res₁_comp, G₁.pull_euler]
    · rw [C.res₂_comp, G₂.pull_euler]

end Whitney

theorem OMA.solution : type_of% @OMA.S_mo_383949.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ H S₁ S₂ S _ _ _ G₁ G₂ G C
    exact Whitney.factor C
  · intro R _ H S _ G sec h
    simpa only [G.pull_euler, map_zero] using (h G.euler).symm
  · intro RB _ HB S₁ S₂ S _ _ _ G₁ G₂ G C hdeg RT _ fStar hf ht RX _ gStar
    obtain ⟨c, hc, he⟩ := Whitney.factor C
    obtain ⟨k, rfl⟩ := hdeg c hc
    have h := congrArg fStar he
    rw [map_mul, map_mul, map_intCast, ← hf] at h
    have hk : k = 1 := by
      apply sub_eq_zero.mp
      apply ht
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← h, sub_self]
    rw [hk, Int.cast_one, one_mul] at he
    rw [← map_mul, he]
