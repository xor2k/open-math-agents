import OMAStatements.S_mo_225681

namespace OMA.Sol

open OMA.S_mo_225681

private lemma grp_inv_inv (G : Grp) (g : G.Carrier) : G.inv (G.inv g) = g := by
  have h : G.mul (G.inv g) (G.inv (G.inv g)) = G.mul (G.inv g) g := by
    rw [G.mul_inv, G.inv_mul]
  have h' := congrArg (G.mul g) h
  rw [← G.mul_assoc g (G.inv g), ← G.mul_assoc g (G.inv g),
    G.mul_inv, G.one_mul, G.one_mul] at h'
  exact h'

private lemma grp_mul_right_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h' := congrArg (fun x => G.mul x (G.inv c)) h
  change G.mul (G.mul a c) (G.inv c) = G.mul (G.mul b c) (G.inv c) at h'
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h'
  exact h'

private lemma frob_inverses (G H : Grp) (ι : GrpHom H G) (M : GMod H) :
    (∀ α, frobConst G H ι M (frobEval G H ι M α) = α) ∧
    (∀ m, frobEval G H ι M (frobConst G H ι M m) = m) := by
  constructor
  · intro α
    apply Subtype.ext
    apply Subtype.ext
    funext g
    have h := congrArg (fun x => x.1 G.one) (α.2 (G.inv g))
    change α.1.1 (G.mul (G.inv (G.inv g)) G.one) = α.1.1 G.one at h
    rw [grp_inv_inv, G.mul_one] at h
    exact h.symm
  · intro m
    apply Subtype.ext
    rfl

private lemma frob_natural (G H : Grp) (ι : GrpHom H G)
    (M N : GMod H) (f : GModHom M N)
    (α : Invariants (indMod G H ι M)) :
    frobEval G H ι N (invMap (indMap G H ι f) α) =
      invMap f (frobEval G H ι M α) := by
  apply Subtype.ext
  rfl

private lemma split_reductive_trivial (H : Grp) (hH : IsSplitLinearlyReductive H) :
    ∀ h : H.Carrier, h = H.one := by
  let M : GMod H := ⟨H.Carrier, H.mul, H.one_mul, H.mul_assoc⟩
  let N : GMod H := ⟨Unit, fun _ _ => (), fun _ => rfl, fun _ _ _ => rfl⟩
  let f : GModHom M N := ⟨fun _ => (), fun _ _ => rfl⟩
  have hf : IsSplitSurj f := ⟨fun _ => H.one, fun _ => rfl⟩
  let y : Invariants N := ⟨(), fun _ => rfl⟩
  obtain ⟨x, _⟩ := hH M N f hf y
  intro h
  exact grp_mul_right_cancel H ((x.2 h).trans (H.one_mul x.1).symm)

private lemma exact_of_split_reductive (G H : Grp) (ι : GrpHom H G)
    (hH : IsSplitLinearlyReductive H) : IsExactInd G H ι := by
  have htriv := split_reductive_trivial H hH
  intro M N f hf β
  obtain ⟨sec, hsec⟩ := hf
  refine ⟨⟨fun g => sec (β.1 g), fun h g => ?_⟩, ?_⟩
  · rw [htriv h, ι.map_one, G.mul_one, M.act_one]
  · apply Subtype.ext
    funext g
    exact hsec (β.1 g)

private lemma criterion (G H : Grp) (ι : GrpHom H G) (hG : IsLinearlyReductive G) :
    (IsExactInd G H ι ↔ IsSplitLinearlyReductive H) ∧
    ¬ (¬ IsSplitLinearlyReductive H ∧ IsExactInd G H ι) := by
  have hiff : IsExactInd G H ι ↔ IsSplitLinearlyReductive H := by
    constructor
    · intro hInd M N f hf y
      obtain ⟨x, hx⟩ := hG (indMod G H ι M) (indMod G H ι N) (indMap G H ι f)
        (hInd M N f hf) (frobConst G H ι N y)
      refine ⟨frobEval G H ι M x, ?_⟩
      rw [← frob_natural G H ι M N f x, hx]
      exact (frob_inverses G H ι N).2 y
    · exact exact_of_split_reductive G H ι
  exact ⟨hiff, fun ⟨hn, he⟩ => hn (hiff.mp he)⟩

private abbrev intGrp : Grp where
  Carrier := Int
  one := 0
  mul := (· + ·)
  inv := (-·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

private lemma unipotent_example :
    ∃ (M N : GMod intGrp) (f : GModHom M N),
      IsSplitSurj f ∧
      (∃ y : Invariants N, ∀ x : Invariants M, invMap f x ≠ y) ∧
      ¬ IsSplitLinearlyReductive intGrp := by
  let M : GMod intGrp :=
    { Carrier := Int × Int
      act := fun n p => (p.1 + n * p.2, p.2)
      act_one := fun p => by
        change (p.1 + 0 * p.2, p.2) = p
        simp
      act_mul := fun n m p => by
        change (p.1 + (n + m) * p.2, p.2) = (p.1 + m * p.2 + n * p.2, p.2)
        rw [Int.add_mul]
        ac_rfl }
  let N : GMod intGrp := ⟨Int, fun _ y => y, fun _ => rfl, fun _ _ _ => rfl⟩
  let f : GModHom M N := ⟨Prod.snd, fun _ _ => rfl⟩
  have hf : IsSplitSurj f := ⟨fun y => (0, y), fun _ => rfl⟩
  let y : Invariants N := ⟨1, fun _ => rfl⟩
  have hno : ∀ x : Invariants M, invMap f x ≠ y := by
    intro x h
    have hy : x.1.2 = 1 := congrArg Subtype.val h
    have hx : x.1.1 + 1 * x.1.2 = x.1.1 := congrArg Prod.fst (x.2 1)
    omega
  exact ⟨M, N, f, hf, ⟨y, hno⟩, fun hU => by
    obtain ⟨x, hx⟩ := hU M N f hf y
    exact hno x hx⟩

private def identityHom (G : Grp) : GrpHom G G :=
  ⟨id, rfl, fun _ _ => rfl⟩

private lemma exact_identity (G : Grp) : IsExactInd G G (identityHom G) := by
  intro M N f hf β
  obtain ⟨sec, hsec⟩ := hf
  refine ⟨⟨fun g => M.act (G.inv g) (sec (β.1 G.one)), fun h g => ?_⟩, ?_⟩
  · change M.act h (M.act (G.inv (G.mul g h)) (sec (β.1 G.one))) =
      M.act (G.inv g) (sec (β.1 G.one))
    rw [← M.act_mul]
    have hmul : G.mul h (G.inv (G.mul g h)) = G.inv g := by
      have heq : G.mul g (G.mul h (G.inv (G.mul g h))) = G.mul g (G.inv g) := by
        rw [← G.mul_assoc, G.mul_inv, G.mul_inv]
      have heq' := congrArg (G.mul (G.inv g)) heq
      rw [← G.mul_assoc (G.inv g) g, ← G.mul_assoc (G.inv g) g,
        G.inv_mul, G.one_mul, G.one_mul] at heq'
      exact heq'
    rw [hmul]
  · apply Subtype.ext
    funext g
    change f.toFun (M.act (G.inv g) (sec (β.1 G.one))) = β.1 g
    rw [f.map_act, hsec]
    have h := β.2 g G.one
    change N.act g (β.1 (G.mul G.one g)) = β.1 G.one at h
    rw [G.one_mul] at h
    have h' := congrArg (N.act (G.inv g)) h
    rw [← N.act_mul, G.inv_mul, N.act_one] at h'
    exact h'.symm

end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_mo_225681.main := by
  obtain ⟨M, N, f, hf, hy, hn⟩ := OMA.Sol.unipotent_example
  exact ⟨OMA.Sol.frob_inverses, OMA.Sol.frob_natural, OMA.Sol.exact_of_split_reductive,
    OMA.Sol.criterion, ⟨OMA.Sol.intGrp, M, N, f, hf, hy, hn⟩,
    ⟨OMA.Sol.intGrp, OMA.Sol.intGrp, OMA.Sol.identityHom _, hn, OMA.Sol.exact_identity _⟩⟩
