import OMAStatements.S_mo_141670

namespace OMA.Mo141670Proof

open OMA.S_mo_141670

variable {n : ℕ}

private theorem end_ext {d : Data n} {f g : C d}
    (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (AddMonoidHom.ext h)

private theorem eval_mul (d : Data n) (f g : C d) :
    ev d (f * g) = f.val (ev d g) := rfl

private abbrev regular (R : Type) [Ring R] (h : Nat.card R = n) : Data n where
  A := R
  group := inferInstance
  size := h
  point := 1
  ops := Set.range (AddMonoidHom.mulRight : R → AddMonoid.End R)

private def leftRep (R : Type) [Ring R] (h : Nat.card R = n) :
    R →+* C (regular R h) where
  toFun a := ⟨AddMonoidHom.mulLeft a, by
    apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨b, rfl⟩
    ext x
    change (a * x) * b = a * (x * b)
    exact mul_assoc _ _ _⟩
  map_zero' := by
    apply end_ext
    intro x
    change 0 * x = 0
    exact zero_mul _
  map_one' := by
    apply end_ext
    intro x
    change 1 * x = x
    exact one_mul _
  map_add' a b := by
    apply end_ext
    intro x
    change (a + b) * x = a * x + b * x
    exact add_mul _ _ _
  map_mul' a b := by
    apply end_ext
    intro x
    change (a * b) * x = a * (b * x)
    exact mul_assoc _ _ _

private theorem left_eval (R : Type) [Ring R] (h : Nat.card R = n) (a : R) :
    ev (regular R h) (leftRep R h a) = a :=
  mul_one a

private theorem left_surj (R : Type) [Ring R] (h : Nat.card R = n) :
    Function.Surjective (leftRep R h) := by
  intro f
  refine ⟨ev (regular R h) f, end_ext fun x => ?_⟩
  have hc := Subring.mem_centralizer_iff.mp f.property
    (AddMonoidHom.mulRight x) ⟨x, rfl⟩
  have hx := congrArg (fun g : AddMonoid.End R => g 1) hc
  change f.val 1 * x = f.val (1 * x) at hx
  rw [one_mul] at hx
  exact hx

private theorem regular_good (R : Type) [Ring R] (h : Nat.card R = n)
    [IsLocalRing R] (hnc : ∃ a b : R, a * b ≠ b * a) : Good (regular R h) := by
  refine ⟨⟨?_, fun a => ⟨leftRep R h a, left_eval R h a⟩⟩, ?_, ?_⟩
  · intro f g hfg
    obtain ⟨a, rfl⟩ := left_surj R h f
    obtain ⟨b, rfl⟩ := left_surj R h g
    rw [left_eval, left_eval] at hfg
    rw [hfg]
  · obtain ⟨a, b, hab⟩ := hnc
    refine ⟨leftRep R h a, leftRep R h b, 1, ?_⟩
    change a * (b * 1) ≠ b * (a * 1)
    simpa only [mul_one] using hab
  · intro f
    obtain ⟨a, rfl⟩ := left_surj R h f
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := a) (b := 1 - a) (by abel) with ha | ha
    · exact Or.inl (IsUnit.isUnit_iff_mulLeft_bijective.mp ha)
    · right
      have hb := IsUnit.isUnit_iff_mulLeft_bijective.mp ha
      change Function.Bijective (fun x : R => x - a * x)
      simpa only [sub_mul, one_mul] using hb

private theorem unit_of_bijective (d : Data n) (hd : Function.Bijective (ev d))
    (f : C d) (hf : Function.Bijective f.val) : IsUnit f := by
  apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
  constructor
  · intro a b hab
    apply hd.1
    apply hf.1
    exact congrArg (ev d) hab
  · intro b
    obtain ⟨x, hx⟩ := hf.2 (ev d b)
    obtain ⟨a, ha⟩ := hd.2 x
    exact ⟨a, hd.1 ((eval_mul d f a).trans ((congrArg f.val ha).trans hx))⟩

theorem target_of_good {R : Type} [Ring R] {d : Data n}
    (hd : Good d) (i : R ≃+* C d) : Target n R := by
  obtain ⟨hev, ⟨f, g, x, hx⟩, hu⟩ := hd
  have hc : f * g ≠ g * f := fun h =>
    hx (congrArg (fun k : C d => k.val x) h)
  let : Nontrivial R := ⟨⟨i.symm (f * g), i.symm (g * f),
    fun h => hc (i.symm.injective h)⟩⟩
  have hl : IsLocalRing R := by
    constructor
    intro a b hab
    have hb : b = 1 - a := by
      rw [← hab]
      abel
    rcases hu (i a) with ha | ha
    · left
      simpa using (unit_of_bijective d hev (i a) ha).map i.symm.toMonoidHom
    · right
      have hh : i b = 1 - i a := by rw [hb, map_sub, map_one]
      change Function.Bijective ((1 - i a : C d).val) at ha
      rw [← hh] at ha
      simpa using (unit_of_bijective d hev (i b) ha).map i.symm.toMonoidHom
  refine ⟨?_, hl, ?_⟩
  · exact (Nat.card_congr (i.toEquiv.trans (Equiv.ofBijective (ev d) hev))).trans d.size
  · refine ⟨i.symm f, i.symm g, ?_⟩
    intro h
    apply hc
    simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg i h

theorem conjugacy (d e : Data n) (hd : Good d) (he : Good e) :
    Nonempty (C d ≃+* C e) ↔ Conjugate d e := by
  let vd := AddEquiv.ofBijective (ev d) hd.1
  let ve := AddEquiv.ofBijective (ev e) he.1
  constructor
  · rintro ⟨i⟩
    let u := (vd.symm.trans i.toAddEquiv).trans ve
    have hu (a : C d) : u (ev d a) = ev e (i a) := by
      change ve (i (vd.symm (vd a))) = ve (i a)
      rw [AddEquiv.symm_apply_apply]
    refine ⟨u, ?_, fun f => ⟨i f, ?_⟩⟩
    · have h := hu 1
      have h1 : i (1 : C d) = 1 := map_one i
      rw [h1] at h
      exact h
    · intro x
      obtain ⟨a, rfl⟩ := hd.1.2 x
      rw [← eval_mul, hu, map_mul, eval_mul, hu]
  · rintro ⟨u, hp, hall⟩
    let m := (vd.trans u).trans ve.symm
    have hm (f : C d) : ev e (m f) = u (ev d f) := by
      exact ve.apply_symm_apply _
    have hi (f : C d) (x : d.A) : (m f).val (u x) = u (f.val x) := by
      obtain ⟨g, hg⟩ := hall f
      have hfg : m f = g := he.1.1 (by
        rw [hm]
        change u (f.val d.point) = g.val e.point
        rw [← hp, hg])
      rw [hfg, hg]
    refine ⟨{ toEquiv := m.toEquiv
              map_add' := m.map_add
              map_mul' := fun f g => end_ext fun y => ?_ }⟩
    obtain ⟨x, rfl⟩ := u.surjective y
    change (m (f * g)).val (u x) = (m f).val ((m g).val (u x))
    rw [hi, hi, hi]
    rfl

theorem forward_dir (n : ℕ) (R : Type) [Ring R] (hR : Target n R) :
    ∃ d : Data n, Good d ∧ Nonempty (R ≃+* C d) := by
  obtain ⟨h, hl, hnc⟩ := hR
  let := hl
  have hi : Function.Injective (leftRep R h) := fun a b hab =>
    (left_eval R h a).symm.trans ((congrArg (ev (regular R h)) hab).trans (left_eval R h b))
  exact ⟨regular R h, regular_good R h hnc,
    ⟨RingEquiv.ofBijective (leftRep R h) ⟨hi, left_surj R h⟩⟩⟩

end OMA.Mo141670Proof

theorem OMA.solution : type_of% @OMA.S_mo_141670.main := by
  intro n _
  refine ⟨?_, OMA.Mo141670Proof.conjugacy⟩
  intro R _
  constructor
  · exact OMA.Mo141670Proof.forward_dir n R
  · rintro ⟨d, hd, ⟨i⟩⟩
    exact OMA.Mo141670Proof.target_of_good hd i
