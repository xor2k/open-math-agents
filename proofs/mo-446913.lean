import OMAStatements.S_mo_446913
open OMA.S_mo_446913

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_446913.main := by
  intro X Y _ _ n hn x y q hq hb hfib f g hf hg he
  classical
  let p : GenLoop (Fin n) X x := ⟨q, hb⟩
  let a : GenLoop (Fin n) Y y := ⟨f.comp q, fun z hz => by
    change f (q z) = y
    rw [hb z hz, hf]⟩
  let b : GenLoop (Fin n) Y y := ⟨g.comp q, fun z hz => by
    change g (q z) = y
    rw [hb z hz, hg]⟩
  have hab : (Quotient.mk _ a : HomotopyGroup (Fin n) Y y) = Quotient.mk _ b :=
    congrFun he (Quotient.mk _ p)
  obtain ⟨H⟩ := Quotient.exact hab
  let s : X → (Fin n → ↑unitInterval) := fun z => Classical.choose (hq.surjective z)
  have hs (z : X) : q (s z) = z := Classical.choose_spec (hq.surjective z)
  let K : ↑unitInterval × X → Y := fun z => H (z.1, s z.2)
  have hK (t : ↑unitInterval) (z : Fin n → ↑unitInterval) : K (t, q z) = H (t, z) := by
    change H (t, s (q z)) = H (t, z)
    rcases hfib _ _ (hs (q z)) with e | ⟨ha, hb'⟩
    · rw [e]
    · have h1 : H (t, s (q z)) = y := by
        exact (H.prop t _ ha).trans (a.property _ ha)
      have h2 : H (t, z) = y := by
        exact (H.prop t _ hb').trans (a.property _ hb')
      exact h1.trans h2.symm
  let D : C((Fin n → ↑unitInterval) × ↑unitInterval, Y) :=
    ⟨fun z => H (z.2, z.1), H.continuous.comp continuous_swap⟩
  let L : X → C(↑unitInterval, Y) := fun z => D.curry (s z)
  have hL : Continuous L := by
    apply hq.continuous_iff.2
    have e : L ∘ q = D.curry := by
      funext z
      apply ContinuousMap.ext
      intro t
      exact hK t z
    rw [e]
    exact D.curry.continuous
  let L' : C(X, C(↑unitInterval, Y)) := ⟨L, hL⟩
  have hcont : Continuous K :=
    L'.uncurry.continuous.comp continuous_swap
  refine ⟨{ toFun := K, continuous_toFun := hcont, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    change H (0, s z) = f z
    exact (H.toHomotopy.map_zero_left (s z)).trans (congrArg (fun w => f w) (hs z))
  · intro z
    change H (1, s z) = g z
    exact (H.toHomotopy.map_one_left (s z)).trans (congrArg (fun w => g w) (hs z))
