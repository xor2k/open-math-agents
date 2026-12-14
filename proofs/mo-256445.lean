import OMAStatements.S_mo_256445
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic

open OMA.S_mo_256445
namespace Lifting

variable {A B C D E F : Type} {a : A → B} {b : B → C} {u : A → D}
  {v : B → E} {w : C → F} {d : D → E} {e : E → F}

lemma flipSq (h : IsPullbackSquare a u v d) : IsPullbackSquare u a d v := by
  refine ⟨fun x => (h.1 x).symm, fun x y p => ?_⟩
  simpa only [and_comm] using h.2 y x p.symm

lemma paste (h : IsPullbackSquare a u v d) (k : IsPullbackSquare b v w e) :
    IsPullbackSquare (b ∘ a) u w (e ∘ d) := by
  refine ⟨fun x => (k.1 _).trans (congrArg e (h.1 x)), fun z x p => ?_⟩
  obtain ⟨y, ⟨hy, hv⟩, uy⟩ := k.2 z (d x) p
  obtain ⟨r, ⟨hr, hu⟩, ur⟩ := h.2 y x hv
  refine ⟨r, ⟨(congrArg b hr).trans hy, hu⟩, fun s hs => ur s ⟨?_, hs.2⟩⟩
  exact uy _ ⟨hs.1, (h.1 s).trans (congrArg d hs.2)⟩

lemma cancel (p : ∀ x, v (a x) = d (u x)) (k : IsPullbackSquare b v w e)
    (h : IsPullbackSquare (b ∘ a) u w (e ∘ d)) : IsPullbackSquare a u v d := by
  refine ⟨p, fun y x q => ?_⟩
  have t := (k.1 y).trans (congrArg e q)
  obtain ⟨r, ⟨hr, hu⟩, ur⟩ := h.2 (b y) x t
  refine ⟨r, ⟨?_, hu⟩, fun s hs => ur s ⟨congrArg b hs.1, hs.2⟩⟩
  exact (k.2 _ _ t).unique ⟨hr, (p r).trans (congrArg d hu)⟩ ⟨rfl, q⟩

variable {X Y : AlgPresheaf} {R S T : NilCommRing}

def Along (f : AlgNatTrans X Y) (q : R.carrier →+* S.carrier) :=
  IsPullbackSquare (X.map q) (f.app R) (f.app S) (Y.map q)

lemma chain {f : AlgNatTrans X Y} {q : R.carrier →+* S.carrier}
    {r : S.carrier →+* T.carrier} (h : Along f q) (k : Along f r) :
    Along f (r.comp q) := by
  unfold Along
  rw [show X.map (r.comp q) = X.map r ∘ X.map q from funext (X.map_comp r q),
      show Y.map (r.comp q) = Y.map r ∘ Y.map q from funext (Y.map_comp r q)]
  exact paste h k

lemma bijMap (X : AlgPresheaf) {q : R.carrier →+* S.carrier}
    (h : Function.Bijective q) : Function.Bijective (X.map q) := by
  let r : S.carrier →+* R.carrier := (RingEquiv.ofBijective q h).symm.toRingHom
  have l : r.comp q = RingHom.id _ := RingHom.ext fun x =>
    (RingEquiv.ofBijective q h).symm_apply_apply x
  have m : q.comp r = RingHom.id _ := RingHom.ext fun x =>
    (RingEquiv.ofBijective q h).apply_symm_apply x
  exact ⟨Function.LeftInverse.injective (g := X.map r) (fun x => by
    rw [← X.map_comp, l, X.map_id]), fun y => ⟨X.map r y, by
    rw [← X.map_comp, m, X.map_id]⟩⟩

lemma isoAlong (f : AlgNatTrans X Y) {q : R.carrier →+* S.carrier}
    (h : Function.Bijective q) : Along f q := by
  refine ⟨f.naturality q, fun x y p => ?_⟩
  obtain ⟨z, rfl⟩ := (bijMap X h).2 x
  exact ⟨z, ⟨rfl, (bijMap Y h).1 ((f.naturality q z).symm.trans p)⟩,
    fun _ t => (bijMap X h).1 t.1⟩

lemma sqSurj {f : AlgNatTrans X Y} (h : IsSquareZeroFormallyEtale f)
    (q : R.carrier →+* S.carrier) (s : Function.Surjective q)
    (k : RingHom.ker q ^ 2 = ⊥) : Along f q := by
  let U := quotNilCommRing R (RingHom.ker q) ⟨2,k⟩
  let r : U.carrier →+* S.carrier := (q.quotientKerEquivOfSurjective s).toRingHom
  let m : R.carrier →+* U.carrier := Ideal.Quotient.mk _
  have t : r.comp m = q := RingHom.ext fun x =>
    RingHom.quotientKerEquivOfSurjective_apply_mk s x
  rw [← t]
  have hm : Along f m := flipSq (h R _ k)
  exact chain hm (isoAlong f (q.quotientKerEquivOfSurjective s).bijective)

lemma nilSurj {f : AlgNatTrans X Y} (h : IsSquareZeroFormallyEtale f)
    (n : ℕ) (q : R.carrier →+* S.carrier) (s : Function.Surjective q)
    (k : RingHom.ker q ^ (n + 2) = ⊥) : Along f q := by
  induction n generalizing R with
  | zero => exact sqSurj h q s k
  | succ n ih =>
    let J := RingHom.ker q ^ (n + 2)
    have j : J ^ 2 = ⊥ := by
      unfold J
      rw [← pow_mul, eq_bot_iff]
      exact (Ideal.pow_le_pow_right (by omega)).trans k.le
    let U := quotNilCommRing R J ⟨2,j⟩
    let m : R.carrier →+* U.carrier := Ideal.Quotient.mk J
    have le : J ≤ RingHom.ker q := by
      simpa only [pow_one] using
        (Ideal.pow_le_pow_right (I := RingHom.ker q) (show 1 ≤ n + 2 by omega))
    let r : U.carrier →+* S.carrier := Ideal.Quotient.lift J q (fun _ hx => le hx)
    have t : r.comp m = q := rfl
    have sr : Function.Surjective r := fun y => by
      obtain ⟨x, rfl⟩ := s y
      exact ⟨m x, rfl⟩
    have kr : RingHom.ker r ≤ Ideal.map m (RingHom.ker q) := by
      intro y hy
      obtain ⟨x, rfl⟩ := (show Function.Surjective m from Ideal.Quotient.mk_surjective) y
      exact Ideal.mem_map_of_mem m (show x ∈ RingHom.ker q from hy)
    have kp : RingHom.ker r ^ (n + 2) = ⊥ := by
      rw [eq_bot_iff]
      refine (Ideal.pow_right_mono kr _).trans ?_
      rw [← Ideal.map_pow]
      exact ((Ideal.map_eq_bot_iff_le_ker m).2
        (show RingHom.ker m = J from Ideal.mk_ker).symm.le).le
    exact chain (show Along f m from flipSq (h R J j)) (ih r sr kp)

lemma redSurj (R : NilCommRing) : Function.Surjective R.redMap :=
  Ideal.Quotient.mk_surjective

lemma reducedBij (S : RedCommRing) : Function.Bijective S.toNil.redMap := by
  refine ⟨?_, redSurj _⟩
  intro x y h
  exact sub_eq_zero.mp (S.isReduced _ (Ideal.Quotient.eq_zero_iff_mem.mp
    (show S.toNil.redMap (x-y) = 0 by rw [map_sub, h, sub_self])))

lemma redEq (R : NilCommRing) :
    NilCommRing.mapRed R.redMap = R.red.toNil.redMap := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := redSurj R x
  rfl

lemma redIso {q : R.carrier →+* S.carrier} (s : Function.Surjective q)
    (k : ∃ n : ℕ, RingHom.ker q ^ n = ⊥) :
    Function.Bijective (NilCommRing.mapRed q) := by
  constructor
  · intro x y h
    apply sub_eq_zero.mp
    have p : NilCommRing.mapRed q (x-y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨z,hz⟩ := redSurj R (x-y)
    rw [← hz] at p ⊢
    have hz' : IsNilpotent (q z) := Ideal.Quotient.eq_zero_iff_mem.mp
      (show S.redMap (q z) = 0 from p)
    obtain ⟨m,hm⟩ := hz'
    obtain ⟨n,hn⟩ := k
    have hp : z ^ m ∈ RingHom.ker q := by rw [RingHom.mem_ker, map_pow, hm]
    have ht := Ideal.pow_mem_pow hp n
    rw [hn, ← pow_mul] at ht
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨m*n, ht⟩
  · intro y
    obtain ⟨z,rfl⟩ := redSurj S y
    obtain ⟨x,rfl⟩ := s z
    exact ⟨R.redMap x, rfl⟩

lemma dn (f : AlgNatTrans X Y) : IsDeRhamEtale f ↔ IsNilpotentFormallyEtale f := by
  refine ⟨fun h R I hi => ?_, fun h R => h R _ R.nilpotent_nilradicalIdeal⟩
  let U := quotNilCommRing R I hi
  let q : R.carrier →+* U.carrier := Ideal.Quotient.mk I
  have b := redIso (q := q) Ideal.Quotient.mk_surjective (by
    rw [show RingHom.ker q = I from Ideal.mk_ker]
    exact hi)
  have t : Along f R.redMap := flipSq (h R)
  have p := chain t (isoAlong f b)
  have eq : (NilCommRing.mapRed q).comp R.redMap = U.redMap.comp q := rfl
  unfold Along at p
  rw [eq, show X.map (U.redMap.comp q) = X.map U.redMap ∘ X.map q from
    funext (X.map_comp _ _), show Y.map (U.redMap.comp q) = Y.map U.redMap ∘ Y.map q from
    funext (Y.map_comp _ _)] at p
  exact flipSq (cancel (f.naturality q) (flipSq (h U)) p)

lemma ns (f : AlgNatTrans X Y) :
    IsNilpotentFormallyEtale f ↔ IsSquareZeroFormallyEtale f := by
  refine ⟨fun h R I hi => h R I ⟨2,hi⟩, fun h R I hi => ?_⟩
  let q : R.carrier →+* (quotNilCommRing R I hi).carrier := Ideal.Quotient.mk I
  obtain ⟨n,hn⟩ := hi
  apply flipSq (a := X.map q)
  apply nilSurj h n q Ideal.Quotient.mk_surjective
  rw [show RingHom.ker q = I from Ideal.mk_ker, eq_bot_iff]
  exact (Ideal.pow_le_pow_right (by omega)).trans hn.le

lemma localDR (X : AlgPresheaf) : IsDeRhamLocal (deRham X) := by
  intro R
  change Function.Bijective (X.map (NilCommRing.mapRed R.redMap))
  rw [redEq]
  exact bijMap X (reducedBij _)

lemma ntExt {f g : AlgNatTrans X Y} (h : ∀ R x, f.app R x = g.app R x) : f = g := by
  have t : f.app = g.app := funext fun R => funext (h R)
  cases f
  cases g
  congr

lemma adj (hy : IsDeRhamLocal Y) :
    Function.Bijective (fun (g : AlgNatTrans (deRham X) Y) => g.comp (deRhamUnit X)) := by
  have b (R : NilCommRing) : Function.Bijective (Y.map R.redMap) := hy R
  constructor
  · intro f g p
    apply ntExt
    intro R x
    apply (b R).1
    rw [← f.naturality, ← g.naturality]
    change f.app _ (X.map (NilCommRing.mapRed R.redMap) x) =
      g.app _ (X.map (NilCommRing.mapRed R.redMap) x)
    rw [redEq]
    exact congrArg (fun t : AlgNatTrans X Y => t.app R.red.toNil x) p
  · intro f
    let e (R : NilCommRing) := Equiv.ofBijective _ (b R)
    let g (R : NilCommRing) (x : (deRham X).obj R) := (e R).symm (f.app R.red.toNil x)
    have t (R : NilCommRing) (x : (deRham X).obj R) :
        Y.map R.redMap (g R x) = f.app R.red.toNil x := (e R).apply_symm_apply _
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro R S q x
      apply (b S).1
      rw [t, ← Y.map_comp, show S.redMap.comp q = (NilCommRing.mapRed q).comp R.redMap
        from rfl, Y.map_comp, t]
      exact f.naturality _ _
    · apply ntExt
      intro R x
      apply (b R).1
      exact (t R (X.map R.redMap x)).trans (f.naturality _ _)

lemma invUnique {K : Type} [CommRing K] (x y : {u : K // 2 * u = 1}) : x = y := by
  apply Subtype.ext
  calc
    x.val = x.val * (2 * y.val) := by rw [y.property, mul_one]
    _ = y.val := by rw [← mul_assoc, mul_comm x.val, x.property, one_mul]

lemma invEtale : IsDeRhamEtale invertTwoToTerminal := by
  intro R
  refine ⟨fun _ => rfl, fun y x _ => ?_⟩
  have hx : 2 * x.val = (1 : R.red.toNil.carrier) := x.property
  obtain ⟨r, hr⟩ := redSurj R x.val
  have hn : IsNilpotent (2*r - 1) := by
    apply (Ideal.Quotient.eq_zero_iff_mem (I := nilradicalIdeal R.carrier)).mp
    change R.redMap (2*r - 1) = 0
    rw [map_sub, map_mul, map_ofNat, hr, hx, map_one, sub_self]
  have hu := hn.isUnit_one_add
  rw [add_comm, sub_add_cancel] at hu
  obtain ⟨u,hu⟩ := isUnit_of_mul_isUnit_left hu
  let z : invertTwoPresheaf.obj R := ⟨↑u⁻¹, by rw [← hu, Units.mul_inv]⟩
  exact ⟨z, ⟨show PUnit.unit = y from Subsingleton.elim _ _, invUnique _ _⟩,
    fun _ _ => invUnique _ _⟩

lemma line : ¬ IsDeRhamEtale affineLineToTerminal := by
  let U : NilCommRing := ⟨ZMod 4, inferInstance, IsArtinianRing.isNilpotent_nilradical⟩
  intro h
  have t := (h U).2 PUnit.unit (U.redMap 0) rfl
  have he : U.redMap 2 = U.redMap 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨2, by change (2 : ZMod 4)^2 = 0; decide⟩
  have p : (2 : ZMod 4) = 0 := t.unique (y₁ := (2 : U.carrier)) (y₂ := (0 : U.carrier))
    ⟨rfl,he⟩ ⟨rfl,rfl⟩
  exact absurd p (by decide)

end Lifting
open Lifting

theorem OMA.solution : type_of% @OMA.S_mo_256445.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, localDR, fun _ _ h => adj h⟩,
    ⟨fun _ _ f => ⟨dn f, ns f⟩, ?_, ?_⟩, ⟨?_, invEtale, line⟩⟩
  · intro X S
    constructor
    · intro f g h
      funext x
      refine Quotient.inductionOn x (fun y => ?_)
      exact congrArg (fun t : SetoidHom X (discObj S) => t.toFun y) h
    · intro f
      exact ⟨Quotient.lift f.toFun (fun _ _ h => f.map_rel h), rfl⟩
  · intro X Y f
    constructor
    · intro h x y p
      obtain ⟨z, ⟨hz, he⟩, hu⟩ := h.2 y ((pi0Unit X).toFun x) (Quotient.sound p).symm
      exact ⟨z, ⟨Quotient.exact he.symm, hz⟩, fun w hw =>
        hu w ⟨hw.2, (Quotient.sound hw.1).symm⟩⟩
    · intro h
      refine ⟨fun _ => rfl, fun y c => ?_⟩
      refine Quotient.inductionOn c (fun x p => ?_)
      obtain ⟨z, ⟨he,hz⟩,hu⟩ := h x y (Quotient.exact p.symm)
      exact ⟨z, ⟨hz, (Quotient.sound he).symm⟩, fun w hw =>
        hu w ⟨Quotient.exact hw.2.symm, hw.1⟩⟩
  · intro R S
    constructor
    · intro f g p
      apply RingHom.ext
      intro x
      obtain ⟨y,rfl⟩ := redSurj R x
      exact DFunLike.congr_fun p y
    · intro f
      refine ⟨Ideal.Quotient.lift _ f ?_, rfl⟩
      intro x hx
      exact S.isReduced _ (IsNilpotent.map hx f)
  · intro X Y Z f g hf hg R
    have t := paste (hf R) (hg R)
    exact t
  · intro X Y Z f g hg h R
    exact cancel (fun x => (f.naturality R.redMap x).symm) (hg R) (h R)
  · intro A B _ _ φ
    rw [dn, ns]
    constructor
    · intro h R I hi g k p
      exact (h R I hi).2 g k p.symm
    · intro h R I hi
      exact ⟨fun _ => rfl, fun g k p => h R I hi g k p.symm⟩
