import OMAStatements.S_mo_368909

open OMA.S_mo_368909

namespace VariationProof

variable {G H : Type} (g : AddAbGrp G)

theorem az (a : G) : g.add a g.zero = a := by
  rw [g.add_comm, g.zero_add]

theorem cancel {a b c : G} (h : g.add a b = g.add a c) : b = c := by
  have e := congrArg (g.add (g.neg a)) h
  simpa only [← g.add_assoc, g.neg_add_cancel, g.zero_add] using e

theorem swap (a b c : G) : g.add a (g.add b c) = g.add b (g.add a c) := by
  rw [← g.add_assoc, g.add_comm a b, g.add_assoc]

theorem mix (a b c d : G) :
    g.add (g.add a b) (g.add c d) = g.add (g.add a c) (g.add b d) := by
  rw [g.add_assoc, swap g b c, ← g.add_assoc]

theorem an (a : G) : g.add a (g.neg a) = g.zero := by
  rw [g.add_comm, g.neg_add_cancel]

theorem diff (a b : G) : g.add b (g.add a (g.neg b)) = a := by
  rw [swap, an, az]

theorem eqOfDiff {a b : G} (h : g.add a (g.neg b) = g.zero) : a = b := by
  have e := diff g a b
  rw [h, az] at e
  exact e.symm

theorem nz : g.neg g.zero = g.zero := by
  have h := g.neg_add_cancel g.zero
  rwa [az] at h

theorem negSum (a b : G) : g.neg (g.add a b) = g.add (g.neg a) (g.neg b) := by
  apply cancel g (a := g.add a b)
  rw [an, mix, an, an, g.zero_add]

variable {g} {k : AddAbGrp H} (f : AddHom g k)

theorem mz : f.toFun g.zero = k.zero := by
  apply cancel k (a := f.toFun g.zero)
  rw [← f.map_add, g.zero_add, az]

theorem mn (x : G) : f.toFun (g.neg x) = k.neg (f.toFun x) := by
  apply cancel k (a := f.toFun x)
  rw [← f.map_add, an, mz, an]

theorem ms (n : Nat) (x : G) :
    f.toFun (nsmul g n x) = nsmul k n (f.toFun x) := by
  induction n with
  | zero => exact mz f
  | succ n ih => rw [nsmul, f.map_add, ih, nsmul]

variable {S : RelHomSeq}

theorem inImage {a b : S.Hrel} (h : S.d.toFun a = S.d.toFun b) :
    ∃ x, S.j.toFun x = S.gHrel.add a (S.gHrel.neg b) := by
  apply (S.exact_Hrel _).mp
  rw [S.d.map_add, mn, h, an]

def variation (p : UnipotentMonodromy S) : FactorHom S where
  hom := {
    toFun := fun z => S.gHrel.add (p.aut.toFun z) (S.gHrel.neg z)
    map_add := by
      intro a b
      rw [p.aut.map_add, negSum, mix] }
  vanish_j := by
    intro x
    change S.gHrel.add (p.aut.toFun _) _ = _
    rw [p.fix_j, an]
  land_ker_d := fun z => (S.exact_Hrel _).mpr (inImage (S := S) (p.fix_d z))

theorem kill (u : FactorHom S) {z : S.Hrel} (h : S.d.toFun z = S.gHA1.zero) :
    u.hom.toFun z = S.gHrel.zero := by
  obtain ⟨x, rfl⟩ := (S.exact_Hrel z).mp h
  exact u.vanish_j x

theorem square (u : FactorHom S) (z : S.Hrel) :
    u.hom.toFun (u.hom.toFun z) = S.gHrel.zero :=
  kill u (u.land_ker_d z)

def liftVar (u : FactorHom S) : UnipotentMonodromy S where
  aut := {
    toFun := fun z => S.gHrel.add z (u.hom.toFun z)
    invFun := fun z => S.gHrel.add z (S.gHrel.neg (u.hom.toFun z))
    left_inv := by
      intro z
      rw [u.hom.map_add, square, az, S.gHrel.add_assoc, an, az]
    right_inv := by
      intro z
      rw [u.hom.map_add, mn, square, S.gHrel.add_assoc,
        ← S.gHrel.add_assoc (S.gHrel.neg _), S.gHrel.neg_add_cancel,
        S.gHrel.zero_add, nz, az]
    map_add := by
      intro a b
      rw [u.hom.map_add, mix] }
  fix_j := by
    intro x
    change S.gHrel.add _ (u.hom.toFun _) = _
    rw [u.vanish_j, az]
  fix_d := by
    intro z
    change S.d.toFun (S.gHrel.add z (u.hom.toFun z)) = _
    rw [S.d.map_add, u.land_ker_d, az]

theorem fixed (p : UnipotentMonodromy S) (u : FactorHom S) (z : S.Hrel) :
    p.aut.toFun (u.hom.toFun z) = u.hom.toFun z := by
  obtain ⟨x, hx⟩ := (S.exact_Hrel _).mp (u.land_ker_d z)
  rw [← hx, p.fix_j]

theorem expand (p : UnipotentMonodromy S) (z : S.Hrel) :
    S.gHrel.add z ((variation p).hom.toFun z) = p.aut.toFun z :=
  diff S.gHrel _ _

theorem composition (p q : UnipotentMonodromy S) (z : S.Hrel) :
    S.gHrel.add (p.aut.toFun (q.aut.toFun z)) (S.gHrel.neg z) =
      S.gHrel.add ((variation p).hom.toFun z) ((variation q).hom.toFun z) := by
  rw [← expand q z, p.aut.map_add, fixed, S.gHrel.add_assoc,
      S.gHrel.add_comm ((variation q).hom.toFun z), ← S.gHrel.add_assoc]
  rfl

theorem power (p : UnipotentMonodromy S) (n : Nat) (z : S.Hrel) :
    iter p.aut.toFun n z = S.gHrel.add z (nsmul S.gHrel n ((variation p).hom.toFun z)) := by
  have h := ms (AddHom.mk p.aut.toFun p.aut.map_add : AddHom S.gHrel S.gHrel)
  change ∀ m x, p.aut.toFun (nsmul S.gHrel m x) = nsmul S.gHrel m (p.aut.toFun x) at h
  induction n with
  | zero => rw [iter, nsmul, az]
  | succ n ih =>
    rw [iter, ih, p.aut.map_add, h, fixed, nsmul, ← S.gHrel.add_assoc, expand]

def bitGroup : AddAbGrp Bool where
  add := Bool.xor
  zero := false
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  neg_add_cancel := by decide

private instance pairAll (P : Bool × Bool → Prop) [DecidablePred P] :
    Decidable (∀ z, P z) :=
  decidable_of_iff (∀ a b, P (a, b)) ⟨fun h z => h z.1 z.2, fun h a b => h (a, b)⟩

def pairGroup : AddAbGrp (Bool × Bool) where
  add := fun x y => (x.1 ^^ y.1, x.2 ^^ y.2)
  zero := (false, false)
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  neg_add_cancel := by decide

def exampleSeq : RelHomSeq where
  HA := Bool
  HX := Bool
  Hrel := Bool × Bool
  HA1 := Bool
  HX1 := Bool
  gHA := bitGroup
  gHX := bitGroup
  gHrel := pairGroup
  gHA1 := bitGroup
  gHX1 := bitGroup
  i := ⟨fun _ => false, by decide⟩
  j := ⟨fun x => (x, false), by decide⟩
  d := ⟨Prod.snd, by decide⟩
  i' := ⟨fun _ => false, by decide⟩
  exact_HX := by decide
  exact_Hrel := by decide
  exact_HA1 := by
    intro w
    exact ⟨fun _ => ⟨(false, w), rfl⟩, fun _ => rfl⟩

def shear : FactorHom exampleSeq where
  hom := ⟨fun z => (z.2, false), by intros; rfl⟩
  vanish_j := by intros; rfl
  land_ker_d := by intros; rfl

end VariationProof

open VariationProof

theorem OMA.solution : type_of% @OMA.S_mo_368909.main := by
  constructor
  · intro S
    refine ⟨⟨variation, liftVar, fun _ _ => rfl, fun _ _ => rfl, expand, ?_,
      composition, fun p => square (variation p), power⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro u z
      change S.gHrel.add (S.gHrel.add z (u.hom.toFun z)) (S.gHrel.neg z) = _
      rw [S.gHrel.add_assoc, diff]
    · intro p r compat trivialP w hw
      obtain ⟨z, rfl⟩ := hw
      rw [← compat, trivialP]
    · intro p inj fixJ z
      have h := inj (S.d.toFun z) ((S.exact_HA1 _).mpr ⟨z, rfl⟩)
      obtain ⟨x, rfl⟩ := (S.exact_Hrel z).mp h
      exact fixJ x
    · intro p surj fixD z
      obtain ⟨x, hx⟩ := inImage (S := S) (fixD z)
      apply eqOfDiff S.gHrel
      exact hx.symm.trans ((S.exact_HX x).mpr (surj x))
    · intro p m order free z
      apply eqOfDiff S.gHrel
      apply free _ ((S.exact_Hrel _).mp ((variation p).land_ker_d z))
      apply cancel S.gHrel (a := z)
      rw [az, ← power, order]
    · intro p torsion free z
      obtain ⟨m, hm, hz⟩ := torsion (S.d.toFun z) ⟨z, rfl⟩
      apply eqOfDiff S.gHrel
      apply free ((variation p).hom.toFun z) m hm
        ((S.exact_Hrel _).mp ((variation p).land_ker_d z))
      rw [← ms]
      apply kill
      rw [ms, hz]
  · refine ⟨exampleSeq, liftVar shear, ?_⟩
    intro h
    have e : (true, true) = (false, true) := h (false, true)
    cases e
