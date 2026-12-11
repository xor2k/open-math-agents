import OMAStatements.S_mo_440197

namespace OMA.Mo440197Proof

open OMA.S_mo_440197

private def idHom (A : Grp) : GrpHom A A where
  toFun := id
  map_mul _ _ := rfl
  map_one := rfl

private def compHom {A B C : Grp} (g : GrpHom B C) (f : GrpHom A B) :
    GrpHom A C where
  toFun x := g.toFun (f.toFun x)
  map_mul x y := by rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]

private theorem iso_bijective {A B : Grp} (g : GrpIso A B) :
    Function.Bijective g.toHom.toFun :=
  ⟨fun _ _ h => (g.left_inv _).symm.trans
      ((congrArg g.invHom.toFun h).trans (g.left_inv _)),
    fun y => ⟨g.invHom.toFun y, g.right_inv y⟩⟩

private noncomputable def isoOfBijective {A B : Grp} (f : GrpHom A B)
    (hf : Function.Bijective f.toFun) : GrpIso A B := by
  let invFun : B.G → A.G := fun y => Classical.choose (hf.2 y)
  have hr : ∀ y, f.toFun (invFun y) = y := fun y => Classical.choose_spec (hf.2 y)
  exact {
    toHom := f
    invHom := {
      toFun := invFun
      map_mul := by
        intro x y
        apply hf.1
        simp only [hr, f.map_mul]
      map_one := hf.1 ((hr _).trans f.map_one.symm) }
    left_inv := fun x => hf.1 (hr _)
    right_inv := hr }

private theorem pushout_bijective {K G1 G2 P : Grp}
    (f : GrpHom K G1) (g : GrpIso K G2) (i1 : GrpHom G1 P) (i2 : GrpHom G2 P)
    (h : IsGrpPushout f g.toHom i1 i2) : Function.Bijective i1.toFun := by
  let k := compHom f g.invHom
  have hk : ∀ a, (idHom G1).toFun (f.toFun a) = k.toFun (g.toHom.toFun a) :=
    fun a => (congrArg f.toFun (g.left_inv a)).symm
  obtain ⟨u, hu1, hu2, _⟩ := h.2 G1 (idHom G1) k hk
  have hi2 : ∀ y, i1.toFun (u.toFun (i2.toFun y)) = i2.toFun y := by
    intro y
    rw [hu2]
    change i1.toFun (f.toFun (g.invHom.toFun y)) = i2.toFun y
    rw [h.1, g.right_inv]
  obtain ⟨v, _, _, hv⟩ := h.2 P i1 i2 h.1
  have huv := hv (compHom i1 u) (fun x => congrArg i1.toFun (hu1 x)) hi2
  have hid := hv (idHom P) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro x y hxy
    exact (hu1 x).symm.trans ((congrArg u.toFun hxy).trans (hu1 y))
  · intro p
    exact ⟨u.toFun p, (huv p).trans (hid p).symm⟩

private theorem projection_bijective (L : FiberBundleLES)
    (hincl : ∀ a, L.incl.toFun a = L.pi1E.one) : Function.Bijective L.proj.toFun := by
  refine ⟨?_, fun b => ⟨L.proj_lift b, L.proj_lift_spec b⟩⟩
  intro x y h
  have hd : L.proj.toFun (L.pi1E.mul (L.pi1E.inv x) y) = L.pi1B.one := by
    rw [L.proj.map_mul, ← h, ← L.proj.map_mul, L.pi1E.inv_mul, L.proj.map_one]
  obtain ⟨a, ha⟩ := (L.exact_E _).mp hd
  have he : L.pi1E.mul (L.pi1E.inv x) y = L.pi1E.one := ha.symm.trans (hincl a)
  calc
    x = L.pi1E.mul x L.pi1E.one := (L.pi1E.mul_one _).symm
    _ = L.pi1E.mul x (L.pi1E.mul (L.pi1E.inv x) y) :=
      congrArg (L.pi1E.mul x) he.symm
    _ = y := by rw [← L.pi1E.mul_assoc, L.pi1E.mul_inv, L.pi1E.one_mul]

private theorem projection_of_trivial (L : FiberBundleLES) (h : IsTrivialGrp L.pi1F) :
    Function.Bijective L.proj.toFun :=
  projection_bijective L fun a => (congrArg L.incl.toFun (h a)).trans L.incl.map_one

private theorem projection_of_boundary (L : FiberBundleLES)
    (h : Function.Surjective L.boundary.toFun) : Function.Bijective L.proj.toFun :=
  projection_bijective L fun a => (L.exact_F a).mpr (h a)

private theorem transport_bijective {A B C D : Grp} (f : GrpHom A B) (g : GrpHom C D)
    (hA : A = C) (hB : B = D)
    (h : ∀ c : C.G, g.toFun c = hB ▸ f.toFun (hA.symm ▸ c))
    (hf : Function.Bijective f.toFun) : Function.Bijective g.toFun := by
  cases hA
  cases hB
  rw [show g.toFun = f.toFun from funext h]
  exact hf

private theorem bijective_of_postcomp {A B C : Type} {q : A → B} {p : B → C}
    (hp : Function.Injective p) (h : Function.Bijective (fun x => p (q x))) :
    Function.Bijective q := by
  constructor
  · intro x y hxy
    exact h.1 (congrArg p hxy)
  · intro y
    obtain ⟨x, hx⟩ := h.2 (p y)
    exact ⟨x, hp hx⟩

private theorem blowup (D : BlowUpPi1Data) :
    Function.Bijective D.pS.toFun ∧
    Function.Bijective D.pE.toFun ∧
    Function.Bijective D.qE.toFun ∧
    Function.Bijective D.iU.toFun ∧
    Function.Bijective D.iU'.toFun ∧
    Function.Bijective D.piStar.toFun ∧
    (IsTrivialGrp D.pi1M ↔ IsTrivialGrp D.pi1M') := by
  have hs := transport_bijective D.sphereBundle.proj D.pS D.sphere_E D.sphere_B
    D.pS_eq (projection_of_trivial _ D.sphere_fiber_trivial)
  have he := transport_bijective D.projBundle.proj D.pE D.proj_E D.proj_B
    D.pE_eq (projection_of_trivial _ D.proj_fiber_trivial)
  have hq : Function.Bijective D.qE.toFun := by
    apply bijective_of_postcomp he.1
    rw [show (fun s => D.pE.toFun (D.qE.toFun s)) = D.pS.toFun from
      funext D.bundle_comm]
    exact hs
  have hu := pushout_bijective D.fM (isoOfBijective D.pS hs) D.iU D.iC D.svk_M
  have hu' := pushout_bijective D.fM' (isoOfBijective D.qE hq) D.iU' D.iE D.svk_M'
  have hc : Function.Bijective (fun u => D.piStar.toFun (D.iU'.toFun u)) := by
    rw [show (fun u => D.piStar.toFun (D.iU'.toFun u)) =
      (fun u => D.iU.toFun (D.psi.toHom.toFun u)) from funext D.blowup_comm]
    exact hu.comp (iso_bijective D.psi)
  have hstar : Function.Bijective D.piStar.toFun := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := hu'.2 a
      obtain ⟨y, rfl⟩ := hu'.2 b
      exact congrArg D.iU'.toFun (hc.1 hab)
    · intro b
      obtain ⟨u, hu⟩ := hc.2 b
      exact ⟨D.iU'.toFun u, hu⟩
  refine ⟨hs, he, hq, hu, hu', hstar, ?_⟩
  constructor
  · intro ht a
    exact hstar.1 ((ht (D.piStar.toFun a)).trans D.piStar.map_one.symm)
  · intro ht b
    obtain ⟨a, rfl⟩ := hstar.2 b
    exact (congrArg D.piStar.toFun (ht a)).trans D.piStar.map_one

private def hopf : FiberBundleLES where
  pi2B := intGrp
  pi1F := intGrp
  pi1E := unitGrp
  pi1B := unitGrp
  boundary := idHom intGrp
  incl := ⟨fun _ => (), fun _ _ => rfl, rfl⟩
  proj := idHom unitGrp
  exact_F a := ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  exact_E e := by
    cases e
    exact ⟨fun _ => ⟨(0 : Int), rfl⟩, fun _ => rfl⟩
  proj_lift := id
  proj_lift_spec _ := rfl

end OMA.Mo440197Proof

open OMA.S_mo_440197 OMA.Mo440197Proof

theorem OMA.solution : type_of% @OMA.S_mo_440197.main := by
  refine ⟨pushout_bijective, fun L => ⟨projection_of_trivial L, projection_of_boundary L⟩,
    blowup, ?_, ?_⟩
  · refine ⟨hopf, rfl, rfl, rfl, rfl, ?_, projection_of_boundary hopf (fun a => ⟨a, rfl⟩)⟩
    intro h
    have he : (1 : Int) = 0 := h (1 : Int)
    exact (by decide : (1 : Int) ≠ 0) he
  · constructor
    · intro h
      have he : true = false := h true
      cases he
    · constructor
      intro g
      have he : g.toHom.toFun true = g.toHom.toFun false :=
        @Subsingleton.elim Unit inferInstance _ _
      have hf : true = false := (iso_bijective g).1 he
      cases hf
