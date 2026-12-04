import OMAStatements.S_mo_30500

open OMA.S_mo_30500

theorem OMA.solution : type_of% @OMA.S_mo_30500.main := by
  classical
  let U : Set ℝ := Set.Iio 1
  let V : Set ℝ := Set.Ioi 0
  let s : C(Interval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let c : Cochain ℝ := fun f => if f = s then 1 else 0
  let d : Cochain ℝ := fun _ => 0
  refine ⟨U, V, c, d, isOpen_Iio, isOpen_Ioi, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      change x < 1 ∨ 0 < x
      rcases lt_or_ge x (1 : ℝ) with hx | hx
      · exact Or.inl hx
      · exact Or.inr (zero_lt_one.trans_le hx)
  · intro h
    have hs := congrFun h s
    simp [c, d] at hs
  · funext f
    unfold restrict
    dsimp only [c, d]
    apply if_neg
    intro h
    let t : Interval := ⟨1, by simp⟩
    have he : (f t).val = (1 : ℝ) :=
      congrArg (fun g : C(Interval, ℝ) => g t) h
    have ht : (f t).val < (1 : ℝ) := (f t).property
    rw [he] at ht
    exact (lt_irrefl _) ht
  · funext f
    unfold restrict
    dsimp only [c, d]
    apply if_neg
    intro h
    let t : Interval := ⟨0, by simp⟩
    have he : (f t).val = (0 : ℝ) :=
      congrArg (fun g : C(Interval, ℝ) => g t) h
    have ht : (0 : ℝ) < (f t).val := (f t).property
    rw [he] at ht
    exact (lt_irrefl _) ht
