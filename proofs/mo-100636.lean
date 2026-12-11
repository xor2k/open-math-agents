import OMAStatements.S_mo_100636
import Mathlib

namespace OMA.Helper
open OMA.S_mo_100636

variable {K : Type} {F : FieldData K}

theorem vs_zero_of_add_self {V : Type} (VV : VSpace F V) (a : V) (h : VV.add a a = a) : a = VV.zero := by
  calc a = VV.add VV.zero a := (VV.zero_add a).symm
    _ = VV.add (VV.add (VV.neg a) a) a := by rw [VV.add_left_neg]
    _ = VV.add (VV.neg a) (VV.add a a) := VV.add_assoc _ _ _
    _ = VV.zero := by rw [h, VV.add_left_neg]

theorem vs_eq_neg {V : Type} (VV : VSpace F V) (x y : V) (h : VV.add y x = VV.zero) : y = VV.neg x := by
  calc y = VV.add y VV.zero := (VV.add_zero y).symm
    _ = VV.add y (VV.add x (VV.neg x)) := by rw [VV.add_comm x, VV.add_left_neg]
    _ = VV.add (VV.add y x) (VV.neg x) := (VV.add_assoc _ _ _).symm
    _ = VV.neg x := by rw [h, VV.zero_add]

theorem vs_eq_of_sub {V : Type} (VV : VSpace F V) (x y : V) (h : VV.add x (VV.neg y) = VV.zero) : x = y := by
  calc x = VV.add x VV.zero := (VV.add_zero x).symm
    _ = VV.add x (VV.add (VV.neg y) y) := by rw [VV.add_left_neg]
    _ = VV.add (VV.add x (VV.neg y)) y := (VV.add_assoc _ _ _).symm
    _ = y := by rw [h, VV.zero_add]

theorem lin_zero {U V : Type} {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) :
    f.toFun VU.zero = VV.zero :=
  vs_zero_of_add_self VV _ (by rw [← f.map_add, VU.add_zero])

theorem lin_neg {U V : Type} {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) (x : U) :
    f.toFun (VU.neg x) = VV.neg (f.toFun x) :=
  vs_eq_neg VV _ _ (by rw [← f.map_add, VU.add_left_neg, lin_zero])

theorem fd_zero_of_add_self (a : K) (h : F.add a a = a) : a = F.zero := by
  calc a = F.add F.zero a := (F.zero_add a).symm
    _ = F.add (F.add (F.neg a) a) a := by rw [F.add_left_neg]
    _ = F.add (F.neg a) (F.add a a) := F.add_assoc _ _ _
    _ = F.zero := by rw [h, F.add_left_neg]

theorem fd_eq_neg (x y : K) (h : F.add y x = F.zero) : y = F.neg x := by
  calc y = F.add y F.zero := (F.add_zero y).symm
    _ = F.add y (F.add x (F.neg x)) := by rw [F.add_comm x, F.add_left_neg]
    _ = F.add (F.add y x) (F.neg x) := (F.add_assoc _ _ _).symm
    _ = F.neg x := by rw [h, F.zero_add]

theorem fd_eq_of_sub (x y : K) (h : F.add x (F.neg y) = F.zero) : x = y := by
  calc x = F.add x F.zero := (F.add_zero x).symm
    _ = F.add x (F.add (F.neg y) y) := by rw [F.add_left_neg]
    _ = F.add (F.add x (F.neg y)) y := (F.add_assoc _ _ _).symm
    _ = y := by rw [h, F.zero_add]

theorem lam_zero {V : Type} {VV : VSpace F V} (lam : LinFunc VV) : lam.toFun VV.zero = F.zero :=
  fd_zero_of_add_self _ (by rw [← lam.map_add, VV.add_zero])

theorem lam_neg {V : Type} {VV : VSpace F V} (lam : LinFunc VV) (x : V) :
    lam.toFun (VV.neg x) = F.neg (lam.toFun x) :=
  fd_eq_neg _ _ (by rw [← lam.map_add, VV.add_left_neg, lam_zero])

def transport {X Y : Type} (e : X ≃ Y) (VY : VSpace F Y) : VSpace F X where
  zero := e.symm VY.zero
  add := fun a b => e.symm (VY.add (e a) (e b))
  neg := fun a => e.symm (VY.neg (e a))
  smul := fun c a => e.symm (VY.smul c (e a))
  add_assoc := by intro x y z; simp [VY.add_assoc]
  zero_add := by intro x; simp [VY.zero_add]
  add_zero := by intro x; simp [VY.add_zero]
  add_left_neg := by intro x; simp [VY.add_left_neg]
  add_comm := by intro x y; simp [VY.add_comm]
  one_smul := by intro x; simp [VY.one_smul]
  mul_smul := by intro a b x; simp [VY.mul_smul]
  smul_add := by intro a x y; simp [VY.smul_add]
  add_smul := by intro a b x; simp [VY.add_smul]

theorem exists_lin_tgt {X Y : Type} (VY : VSpace F Y) (f : X → Y) (hf : Function.Bijective f) :
    ∃ (VX : VSpace F X) (φ : LinMap VX VY), IsLinBij φ ∧ ∀ x, φ.toFun x = f x := by
  let e := Equiv.ofBijective f hf
  refine ⟨transport e VY, ⟨e, ?_, ?_⟩, hf, fun x => rfl⟩
  · intro x y; simp [transport]
  · intro a x; simp [transport]

theorem exists_lin_src {X Y : Type} (VX : VSpace F X) (f : X → Y) (hf : Function.Bijective f) :
    ∃ (VY : VSpace F Y) (φ : LinMap VX VY), IsLinBij φ ∧ ∀ x, φ.toFun x = f x := by
  let e := Equiv.ofBijective f hf
  refine ⟨transport e.symm VX, ⟨e, ?_, ?_⟩, hf, fun x => rfl⟩
  · intro x y; simp [transport]
  · intro a x; simp [transport]

theorem part3 {U V : Type} {VU : VSpace F U} {VV : VSpace F V} (J : LinMap VU VV) (lam : LinFunc VV)
    (hJ : HasCorankOne J lam) (v : V) :
    (InIm J v ↔ lam.toFun v = F.zero) ∧ (InIm J v ↔ ¬ Function.Surjective (augMap J v)) := by
  obtain ⟨⟨v0, hv0⟩, h⟩ := hJ
  refine ⟨h v, ?_⟩
  constructor
  · rintro ⟨u', rfl⟩ hs
    obtain ⟨⟨u, t⟩, hut⟩ := hs v0
    apply hv0
    rw [← h]
    refine ⟨VU.add u (VU.smul t u'), ?_⟩
    rw [J.map_add, J.map_smul]; exact hut
  · intro hns
    by_contra hv
    apply hns
    have hl : lam.toFun v ≠ F.zero := fun h0 => hv ((h v).2 h0)
    intro w
    have hc : F.mul (F.mul (lam.toFun w) (F.inv (lam.toFun v))) (lam.toFun v) = lam.toFun w := by
      rw [F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hl, F.mul_one]
    obtain ⟨u, hu⟩ := (h (VV.add w (VV.neg (VV.smul (F.mul (lam.toFun w) (F.inv (lam.toFun v))) v)))).2 (by
      rw [lam.map_add, lam_neg, lam.map_smul, hc, F.add_comm, F.add_left_neg])
    refine ⟨(u, F.mul (lam.toFun w) (F.inv (lam.toFun v))), ?_⟩
    show VV.add (J.toFun u) (VV.smul _ v) = w
    rw [hu, VV.add_assoc, VV.add_left_neg, VV.add_zero]

end OMA.Helper

open OMA.S_mo_100636 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_100636.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K A B T1 F VA VB VT df delta hs hk
    have hresp : ∀ b1 b2, CokerRel df b1 b2 → delta.toFun b1 = delta.toFun b2 := by
      intro b1 b2 hr
      have h0 := (hk _).2 hr
      unfold InKer at h0
      rw [delta.map_add, lin_neg] at h0
      exact vs_eq_of_sub VT _ _ h0
    let g : Coker df → T1 := Quot.lift delta.toFun hresp
    have hg : Function.Bijective g := by
      constructor
      · intro x y
        induction x using Quot.ind with
        | mk b1 =>
        induction y using Quot.ind with
        | mk b2 =>
        intro hxy
        apply Quot.sound
        apply (hk _).1
        show delta.toFun (VB.add b1 (VB.neg b2)) = VT.zero
        rw [delta.map_add, lin_neg]
        change delta.toFun b1 = delta.toFun b2 at hxy
        rw [hxy, VT.add_comm, VT.add_left_neg]
      · intro t
        obtain ⟨b, hb⟩ := hs t
        exact ⟨Quot.mk _ b, hb⟩
    obtain ⟨VC, φ, h1, h2⟩ := exists_lin_tgt VT g hg
    exact ⟨VC, φ, h1, fun b => h2 _⟩
  · intro K E A B F VE VA VB piE df hs b
    constructor
    · rintro ⟨e, he⟩; exact ⟨_, he⟩
    · rintro ⟨a, ha⟩
      obtain ⟨e, rfl⟩ := hs a
      exact ⟨e, ha⟩
  · intro K H1X H1T T1 Tloc F VHX VHT VT VL lerayInv alpha rho hl ha hk
    let g : H1X → KerSub rho := fun ξ =>
      ⟨alpha.toFun (lerayInv.toFun ξ), (hk _).1 ⟨_, rfl⟩⟩
    have hg : Function.Bijective g := by
      constructor
      · intro x y hxy
        have := congrArg Subtype.val hxy
        exact hl.1 (ha this)
      · rintro ⟨t, ht⟩
        obtain ⟨h, rfl⟩ := (hk t).2 ht
        obtain ⟨ξ, rfl⟩ := hl.2 h
        exact ⟨ξ, rfl⟩
    obtain ⟨VK, ψ, h1, h2⟩ := exists_lin_src VHX g hg
    exact ⟨VK, ψ, h1, fun ξ => by rw [h2]⟩
  · intro K U V F VU VV J lam hJ v
    exact part3 J lam hJ v
  · intro K A B I U V F VA VB VU VV df ev J lam hJ hev
    have hresp : ∀ b1 b2, CokerRel df b1 b2 →
        (fun p => (lam p).toFun ((ev p).toFun b1)) = (fun p => (lam p).toFun ((ev p).toFun b2)) := by
      rintro b1 b2 ⟨a, ha⟩
      funext p
      have h0 := ((hJ p).2 _).1 (hev p a)
      rw [ha, (ev p).map_add, lin_neg, (lam p).map_add, lam_neg] at h0
      exact fd_eq_of_sub _ _ h0
    refine ⟨Quot.lift _ hresp, fun b p => rfl, fun b => forall_congr' fun p => ?_⟩
    exact (part3 (J p) (lam p) (hJ p) _).1.symm.trans (part3 (J p) (lam p) (hJ p) _).2
  · have hc : HasCorankOne J_rank1 lam_proj2 := by
      refine ⟨⟨(0, 1), by decide⟩, fun v => ⟨?_, fun h => ⟨(v.1, 0), Prod.ext rfl h.symm⟩⟩⟩
      rintro ⟨u, rfl⟩; rfl
    have hn : ¬ InIm J_rank1 (0, 1) := fun h => by
      have := (hc.2 _).1 h
      revert this; decide
    refine ⟨hc, ⟨(1, 0), rfl⟩, (part3 _ _ hc _).2.1 ⟨(1, 0), rfl⟩, hn, ?_, ?_, ?_⟩
    · by_contra hs
      exact hn ((part3 _ _ hc _).2.2 hs)
    · rintro ⟨u, hu⟩
      have h1 : (0 : Fin 3) = 1 := congrArg Prod.fst hu
      exact absurd h1 (by decide)
    · intro hs
      obtain ⟨⟨u, t⟩, h⟩ := hs (0, 1)
      have h2 : f3Add 0 (f3Mul t 0) = 1 := congrArg Prod.snd h
      clear h
      revert h2; revert t; decide
