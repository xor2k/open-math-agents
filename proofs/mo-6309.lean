import OMAStatements.S_mo_6309
import Mathlib

open OMA.S_mo_6309

theorem OMA.solution : type_of% @OMA.S_mo_6309.main := by
  constructor
  · intro X _ hp ι _ A hc hA x y
    classical
    funext i j
    have hint (z : X) : ∃ k : ℤ, A z i j = k := by
      obtain ⟨k, hk⟩ := hA z i (fun l => if l = j then 1 else 0)
      exact ⟨k, by simpa [mul_ite] using hk⟩
    choose f hf using hint
    have cf : Continuous f := by
      apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
      simpa only [Function.comp_def, ← hf] using hc i j
    rw [hf x, hf y, hp.constant cf (x := x) (y := y)]
  · intro a
    constructor
    · constructor
      · intro h
        have h01 : congruent (0, 1) (0, 0) :=
          ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
        simpa [shear] using (h _ _ h01).1
      · rintro ⟨k, rfl⟩ x y ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
        refine ⟨⟨m + k * n, ?_⟩, ⟨n, hn⟩⟩
        simp only [shear, Int.cast_add, Int.cast_mul, ← hm, ← hn]
        ring
    · exact ⟨(1, 0), by simp, by simp [shear]⟩
