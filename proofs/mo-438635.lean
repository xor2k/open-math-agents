import OMAStatements.S_mo_438635
open Lean.Grind

theorem OMA.solution : type_of% @OMA.S_mo_438635.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y z h
    have sq (a : Int) : 0 ≤ a*a := by
      by_cases ha : 0 ≤ a
      · exact Int.mul_nonneg ha ha
      have hn : 0 ≤ -a := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn
    have hx := sq x
    have hy := sq y
    have hz := sq z
    have vanish (a : Int) (hh : a*a = 0) : a = 0 :=
      (Int.mul_eq_zero.mp hh).elim id id
    exact ⟨vanish _ (by omega),vanish _ (by omega),vanish _ (by omega)⟩
  · intro K inst i x y z hi h hn
    constructor
    · by_cases hx : x = 0
      · by_cases hy : y = 0
        · have hz : z*z = 0 := by rw [hx,hy] at h; grind
          have hne : z ≠ 0 := by grind
          have hinv := Field.mul_inv_cancel hne
          grind
        · exact Or.inr hy
      · exact Or.inl hx
    · grind
  · intro K inst u v w h hn
    by_cases hu : u = 0
    · right
      refine ⟨?_,by rw [←h]; grind⟩
      intro hv
      have hw : w ≠ 0 := by grind
      have := Field.mul_inv_cancel hw
      grind
    · exact Or.inl ⟨hu,by rw [h]⟩
  · intro G Bk BX BY mul d cx cy pull add bound exactness const b
    obtain ⟨hi,lo,hb⟩ := bound b
    have vanish (g : G) : d b g = 0 := by
      have rep (n : Nat) : ∃ u, d b u = ((n:Int)+1)*d b g := by
        induction n with
        | zero => exact ⟨g,by simp⟩
        | succ n ih =>
          obtain ⟨u,hu⟩ := ih
          exact ⟨mul u g,by rw [add,hu,Int.natCast_succ]; grind⟩
      obtain ⟨u,hu⟩ := rep (hi.toNat + (-lo).toNat)
      have hh := hb u
      by_cases hpos : 0 < d b g
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d b g by omega)
          (show 0 ≤ ((↑(hi.toNat + (-lo).toNat) : Int)+1) by omega)
        omega
      by_cases hneg : d b g < 0
      · have := Int.mul_le_mul_of_nonneg_left (show d b g ≤ -1 by omega)
          (show 0 ≤ ((↑(hi.toNat + (-lo).toNat) : Int)+1) by omega)
        omega
      omega
    obtain ⟨a,ha⟩ := exactness b vanish
    exact ⟨cy a,(const a).trans ha⟩
