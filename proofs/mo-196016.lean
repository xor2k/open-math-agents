import OMAStatements.S_mo_196016

open OMA.S_mo_196016

namespace HgaProof

variable {V A M : Type}

private lemma cancel (D : F2VecData V) (x y z : V) :
    D.add (D.add x y) (D.add y z) = D.add x z := by
  rw [D.add_assoc, ← D.add_assoc y y, D.add_self, D.zero_add]

private lemma mapZero (D : F2VecData V) (E : F2VecData M) (f : V → M)
    (hf : ∀ x y, f (D.add x y) = E.add (f x) (f y)) :
    f D.zero = E.zero := by
  simpa only [D.add_self, E.add_self] using hf D.zero D.zero

variable (H : HomotopyGAlgF2 A) (N : LeftDGModF2 H.toDGAlgF2 M)

private lemma commCycle (a b : A) (ha : H.d a = H.zero) (hb : H.d b = H.zero) :
    H.add (H.mul a b) (H.mul b a) = H.d (H.cup1 a b) := by
  have hl := mapZero H.toF2VecData H.toF2VecData (fun x => H.cup1 x b)
    (fun x y => H.cup1_add_left x y b)
  have hr := mapZero H.toF2VecData H.toF2VecData (H.cup1 a) (H.cup1_add_right a)
  rw [← H.cup1_comm_htpy, ha, hb, hl, hr, H.add_self, H.add_comm, H.zero_add]

private lemma actZero (a : A) : N.act a N.zero = N.zero :=
  mapZero N.toF2VecData N.toF2VecData (N.act a) (N.act_add_right a)

private lemma swap (m : M) (a b : A) (hm : N.dM m = N.zero)
    (ha : H.d a = H.zero) (hb : H.d b = H.zero) :
    HomEq N.toF2VecData N.dM (N.act a (N.act b m)) (N.act (H.mul b a) m) := by
  refine ⟨N.act (H.cup1 a b) m, ?_⟩
  rw [N.dM_act, hm, actZero, N.add_comm (N.act (H.d _) m), N.zero_add,
    ← commCycle H a b ha hb, N.act_add_left, N.act_mul a b]

end HgaProof

open HgaProof

theorem OMA.solution : type_of% @OMA.S_mo_196016.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A M H N
    refine ⟨N.act_one, ?_⟩
    intro m a b
    unfold rightAssocHtpy rightAct
    rw [N.dM_act, cancel, ← N.act_add_left, ← N.act_add_left,
      H.cup1_comm_htpy, N.act_add_left, N.act_mul b a]
  · intro A M H N
    refine ⟨fun a b ha hb => ⟨H.cup1 a b, commCycle H a b ha hb⟩,
      fun m a b hm ha hb => swap H N m b a hm hb ha, ?_⟩
    rintro m n a b hm hb ⟨u, hu⟩ ⟨v, hv⟩
    have hz := mapZero H.toF2VecData N.toF2VecData (fun x => N.act x u)
      (fun x y => N.act_add_left x y u)
    refine ⟨N.add (N.act v m) (N.act b u), ?_⟩
    unfold rightAct
    rw [N.dM_add, N.dM_act, N.dM_act, hm, hb, hz, N.zero_add, actZero,
      N.add_comm (N.act (H.d v) m), N.zero_add, ← hv, ← hu,
      N.act_add_left, N.act_add_right, cancel]
  · intro A M H N
    constructor
    · intro m a b c
      unfold rightAssocHtpy
      rw [H.hirsch, N.act_add_left, N.act_mul, N.act_mul]
    · intro m a c hm ha hc
      unfold rightAct
      rw [← N.act_mul a c]
      exact swap H N m c a hm hc ha
  · exact ⟨fun h => Bool.false_ne_true (congrArg Vec5.z h.symm),
      fun h => Bool.false_ne_true (congrArg Vec5.z h), rfl, ⟨witnessW, rfl⟩⟩
