import OMAStatements.S_mo_471469
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_471469.main := by
  intro K A B C D _ _ _ _ _ _ _ _ _ p q r f g hp hq hc s t hs ht hf hg x y
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨b,hb⟩ := hg x hx
    have h : - (q y + q b) = t • x :=
      neg_eq_iff_add_eq_zero.mpr (by rw [hb] at hy; rw [← hy]; abel)
    let u := t⁻¹ • (-(y+b))
    have hu : q u = x := by
      change q (t⁻¹ • (-(y+b))) = x
      rw [map_smul, map_neg, map_add, h, smul_smul, inv_mul_cancel₀ ht, one_smul]
    let z := y - f u
    have hz : q z = 0 := by
      have he := hc u
      rw [hu] at he
      simp [z, map_sub, eq_neg_of_add_eq_zero_left hy, eq_neg_of_add_eq_zero_left he]
    obtain ⟨a,ha⟩ := hf z hz
    refine ⟨u + s⁻¹ • z, -(s⁻¹ • a), ?_, ?_⟩
    · simp [hz, hu]
    · simp only [map_neg,map_smul,map_add,ha,smul_add,smul_smul,inv_mul_cancel₀ hs,one_smul]
      dsimp [z]
      abel
  · rintro ⟨u,v,rfl,rfl⟩
    exact ⟨hq u, by simp [hp, hc]⟩

