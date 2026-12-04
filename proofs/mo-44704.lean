import OMAStatements.S_mo_44704

open OMA.S_mo_44704

theorem OMA.solution : type_of% @OMA.S_mo_44704.main := by
  rintro ⟨n, g, overArc, positive, hrel, huniv⟩
  have hgen : ∀ i : Fin (n + 1), g i = g 0 := by
    intro i
    refine Fin.induction ?_ ?_ i
    · rfl
    · intro j hj
      have hstep := hrel.1 j
      have heq : g j.castSucc = g j.succ := by
        split at hstep <;> exact hstep
      exact heq.symm.trans hj
  obtain ⟨f, _, huniq⟩ := huniv Bool g hrel
  have hid : (fun x : Bool => x) = f :=
    huniq _ ⟨by intros; rfl, by intros; rfl⟩
  have hconst : (fun _ : Bool => g 0) = f :=
    huniq _ ⟨by intros; rfl, fun i => (hgen i).symm⟩
  have heq := hid.trans hconst.symm
  have hfalse : false = g 0 := congrFun heq false
  have htrue : true = g 0 := congrFun heq true
  exact Bool.noConfusion (hfalse.trans htrue.symm)
