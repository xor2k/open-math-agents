import OMAStatements.S_mo_361408

namespace OMA.S_mo_361408.Proof

variable {R : RingData} {M N : RMod R}

private lemma cancelLeft (M : RMod R) {u v w : M.carrier}
    (h : M.add u v = M.add u w) : v = w := by
  have e := congrArg (M.add (M.neg u)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at e
  exact e

private lemma subZero (M : RMod R) (x y : M.carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    apply cancelLeft M (u := M.neg y)
    rw [M.add_comm (M.neg y) x, h, M.add_left_neg]
  · intro h
    rw [h, M.add_comm, M.add_left_neg]

private lemma mapZero (f : RHom M N) : f.toFun M.zero = N.zero :=
  (kerMod f).zero.property

private lemma mapDiff (f : RHom M N) (x y : M.carrier) (h : f.toFun x = f.toFun y) :
    f.toFun (M.add x (M.neg y)) = N.zero := by
  rw [f.map_add, h, ← f.map_add, M.add_comm, M.add_left_neg, mapZero]

private lemma injOfKer (f : RHom M N)
    (h : ∀ x, f.toFun x = N.zero → x = M.zero) : IsRInjective f := by
  intro x y he
  exact (subZero M x y).mp (h _ (mapDiff f x y he))

private lemma part1 (R : RingData) (D : MayerVietorisCoverData R) :
    IsShortExact (mvCokerToPi2 D) (mvPi2ToKer D) ∧
    ((IsTrivialMod D.H2A ∧ IsTrivialMod D.H2B) → IsRBijective (mvPi2ToKer D)) ∧
    (IsRBijective (mvPi2ToKer D) ↔ IsZeroRHom D.j2) ∧
    (IsZeroRHom D.j2 ↔ IsRSurjective D.alpha2) ∧
    (IsRSurjective D.alpha2 ↔ IsTrivialMod (cokerMod D.alpha2)) := by
  have hinj : IsRInjective (mvCokerToPi2 D) := by
    intro q₁ q₂ hq
    induction q₁ using Quot.ind with
    | _ y₁ =>
      induction q₂ using Quot.ind with
      | _ y₂ =>
        change D.j2.toFun y₁ = D.j2.toFun y₂ at hq
        obtain ⟨x, hx⟩ := (D.exact_H2AB _).mp (mapDiff D.j2 y₁ y₂ hq)
        exact Quot.sound ⟨x, hx.symm⟩
  have hsurj : IsRSurjective (mvPi2ToKer D) := by
    intro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := (D.exact_H1C c).mp hc
    exact ⟨x, Subtype.ext hx⟩
  have hex : IsExactAt (mvCokerToPi2 D) (mvPi2ToKer D) := by
    intro y
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := (D.exact_pi2 y).mp (congrArg Subtype.val hy)
      exact ⟨Quot.mk (CokerRel D.alpha2) z, hz⟩
    · rintro ⟨q, hq⟩
      induction q using Quot.ind with
      | _ z => exact Subtype.ext ((D.exact_pi2 y).mpr ⟨z, hq⟩)
  have bij : IsRBijective (mvPi2ToKer D) ↔ IsZeroRHom D.j2 := by
    constructor
    · intro ⟨hi, _⟩ z
      apply hi
      rw [mapZero]
      exact Subtype.ext ((D.exact_pi2 _).mpr ⟨z, rfl⟩)
    · intro hj
      refine ⟨injOfKer _ ?_, hsurj⟩
      intro y hy
      obtain ⟨z, hz⟩ := (D.exact_pi2 y).mp (congrArg Subtype.val hy)
      exact hz.symm.trans (hj z)
  refine ⟨⟨hinj, hsurj, hex⟩, ?_, bij, ?_, ?_⟩
  · intro ⟨ha, hb⟩
    apply bij.mpr
    intro y
    have hz : y = (directSum D.H2A D.H2B).zero := Prod.ext (ha y.1) (hb y.2)
    rw [hz, mapZero]
  · exact ⟨fun h y => (D.exact_H2AB y).mp (h y), fun h y => (D.exact_H2AB y).mpr (h y)⟩
  · constructor
    · intro hs q
      induction q using Quot.ind with
      | _ y =>
        apply Quot.sound
        obtain ⟨x, hx⟩ := hs ((directSum D.H2A D.H2B).add y
          ((directSum D.H2A D.H2B).neg (directSum D.H2A D.H2B).zero))
        exact ⟨x, hx.symm⟩
    · intro ht y
      apply (D.exact_H2AB y).mp
      have e := congrArg (mvCokerToPi2 D).toFun (ht (Quot.mk (CokerRel D.alpha2) y))
      exact e.trans (mapZero D.j2)

private lemma part2a (R : RingData) (C : ChainComplex3 R) (ht : IsTrivialMod C.C2) :
    IsTrivialMod (chainH2 C) ∧ IsRBijective (chainH1Proj C) := by
  refine ⟨fun x => Subtype.ext (ht x.val), ?_, ?_⟩
  · have rel : ∀ x y, CokerRel (chainD2Lift C) x y → x = y := by
      intro x y ⟨c, hc⟩
      apply (subZero (kerMod C.d1) x y).mp
      exact hc.trans ((congrArg (chainD2Lift C).toFun (ht c)).trans (mapZero _))
    let undo : (chainH1 C).carrier → (kerMod C.d1).carrier := Quot.lift id rel
    intro x y he
    exact congrArg undo he
  · intro q
    induction q using Quot.ind with
    | _ x => exact ⟨x, rfl⟩

private lemma part2b (R : RingData) (T : ThreePieceAsphericalData R) :
    ((IsTrivialMod (chainH2 T.row0) ∨ IsRInjective T.d2) → IsRBijective T.filtIncl) ∧
    (IsTrivialMod (chainH1 T.row1) → IsRBijective T.filtProj) := by
  obtain ⟨hi, hs, he⟩ := T.filt_exact
  constructor
  · intro h
    have hk : IsTrivialMod (kerMod T.d2) := by
      intro ⟨x, hx⟩
      rcases h with ht | hd
      · exact Subtype.ext (ht x)
      · exact Subtype.ext (hd x _ (hx.trans (mapZero T.d2).symm))
    exact ⟨hi, fun y => (he y).mp (hk _)⟩
  · intro ht
    refine ⟨injOfKer _ ?_, hs⟩
    intro y hy
    obtain ⟨x, hx⟩ := (he y).mp hy
    rw [← hx, ht x, mapZero]

private def zeroMod : RMod intRing where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

private def intMod : RMod intRing where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

private lemma nontrivialInt : ¬ IsTrivialMod intMod := by
  intro h
  have e : (1 : Int) = 0 := h (1 : Int)
  cases e

private def zeroHom (M N : RMod R) : RHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := by
    apply cancelLeft N (u := N.smul r N.zero)
    rw [← N.smul_add, N.zero_add, N.add_comm, N.zero_add]

private def idHom (M : RMod R) : RHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

private lemma zeroId (M N : RMod R) : IsExactAt (zeroHom M N) (idHom N) :=
  fun _ => ⟨fun h => ⟨M.zero, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

private lemma idZero (M N : RMod R) : IsExactAt (idHom M) (zeroHom M N) :=
  fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

private lemma part3a :
    ∃ D : MayerVietorisCoverData intRing,
      IsTrivialMod D.H2A ∧ IsTrivialMod D.H2B ∧
      ¬ IsTrivialMod D.pi2X ∧ IsRBijective (mvPi2ToKer D) := by
  let D : MayerVietorisCoverData intRing := {
    H2C := zeroMod
    H2A := zeroMod
    H2B := zeroMod
    pi2X := intMod
    H1C := intMod
    H1A := zeroMod
    H1B := zeroMod
    alpha2 := zeroHom _ _
    j2 := zeroHom _ _
    bdry := idHom _
    psi1 := zeroHom _ _
    exact_H2AB := fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
    exact_pi2 := zeroId _ _
    exact_H1C := idZero _ _
  }
  exact ⟨D, fun _ => rfl, fun _ => rfl, nontrivialInt,
    (part1 _ D).2.1 ⟨fun _ => rfl, fun _ => rfl⟩⟩

private lemma part3b :
    ∃ D : MayerVietorisCoverData intRing,
      IsTrivialMod (kerMod D.psi1) ∧ ¬ IsTrivialMod D.pi2X ∧
      ¬ IsRBijective (mvPi2ToKer D) := by
  let D : MayerVietorisCoverData intRing := {
    H2C := zeroMod
    H2A := intMod
    H2B := zeroMod
    pi2X := intMod
    H1C := zeroMod
    H1A := zeroMod
    H1B := zeroMod
    alpha2 := zeroHom _ _
    j2 := ⟨fun p => p.1, fun _ _ => rfl, fun _ _ => rfl⟩
    bdry := zeroHom _ _
    psi1 := zeroHom _ _
    exact_H2AB := by
      intro y
      constructor
      · intro h
        exact ⟨(), Prod.ext h.symm rfl⟩
      · rintro ⟨_, h⟩
        exact (congrArg Prod.fst h).symm
    exact_pi2 := fun y => ⟨fun _ => ⟨(y, ()), rfl⟩, fun _ => rfl⟩
    exact_H1C := fun _ => ⟨fun _ => ⟨intMod.zero, rfl⟩, fun _ => rfl⟩
  }
  refine ⟨D, fun _ => rfl, nontrivialInt, ?_⟩
  intro h
  exact nontrivialInt (fun x => (part1 _ D).2.2.1.mp h (x, ()))

private def row (M : RMod intRing) : ChainComplex3 intRing where
  C2 := M
  C1 := zeroMod
  C0 := zeroMod
  d2 := zeroHom _ _
  d1 := zeroHom _ _
  dd_zero _ := rfl

private lemma part3c :
    ∃ T : ThreePieceAsphericalData intRing,
      IsTrivialMod (chainH1 T.row1) ∧ ¬ IsTrivialMod (chainH2 T.row0) ∧
      ¬ IsTrivialMod T.pi2X ∧ IsRBijective T.filtProj := by
  let r0 := row intMod
  let r1 := row zeroMod
  let d := zeroHom (chainH2 r0) (chainH0 r1)
  have ht : IsTrivialMod (chainH1 r1) := by
    intro q
    induction q using Quot.ind with
    | _ x => rfl
  let T : ThreePieceAsphericalData intRing := {
    row0 := r0
    row1 := r1
    pi2X := kerMod d
    d2 := d
    filtIncl := zeroHom _ _
    filtProj := idHom _
    filt_exact := ⟨fun x y _ => (ht x).trans (ht y).symm,
      fun y => ⟨y, rfl⟩, zeroId _ _⟩
  }
  refine ⟨T, ht, ?_, ?_, (part2b _ T).2 ht⟩
  · intro h
    exact nontrivialInt (fun x => congrArg Subtype.val (h ⟨x, rfl⟩))
  · intro h
    exact nontrivialInt (fun x => congrArg (fun z => z.val.val) (h ⟨⟨x, rfl⟩, rfl⟩))

end OMA.S_mo_361408.Proof

open OMA.S_mo_361408.Proof

theorem OMA.solution : type_of% @OMA.S_mo_361408.main :=
  ⟨part1, ⟨part2a, part2b⟩, ⟨part3a, part3b, part3c⟩⟩
