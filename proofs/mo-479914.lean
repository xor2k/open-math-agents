import OMAStatements.S_mo_479914
import Mathlib

namespace OMA.WeilProof

open OMA.S_mo_479914

private theorem inv_mul_assoc (G : FinGroup) (g x : G.carrier) :
    G.mul (G.inv g) (G.mul g x) = x := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private theorem mul_inv_assoc (G : FinGroup) (g x : G.carrier) :
    G.mul g (G.mul (G.inv g) x) = x := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private theorem cancelLeft (G : FinGroup) {g x y : G.carrier}
    (h : G.mul g x = G.mul g y) : x = y := by
  simpa only [inv_mul_assoc] using congrArg (G.mul (G.inv g)) h

private theorem invOne (G : FinGroup) : G.inv G.one = G.one := by
  simpa only [G.mul_one] using G.inv_mul G.one

private theorem invInv (G : FinGroup) (g : G.carrier) : G.inv (G.inv g) = g := by
  apply cancelLeft G (g := G.inv g)
  rw [G.mul_inv, G.inv_mul]

private theorem invMul (G : FinGroup) (g h : G.carrier) :
    G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
  apply cancelLeft G (g := G.mul g h)
  rw [G.mul_inv, G.mul_assoc, mul_inv_assoc, G.mul_inv]

private theorem actInv (G : FinGroup) {X : Type} (A : GAction G X)
    (g : G.carrier) (x : X) : A.act (G.inv g) (A.act g x) = x := by
  rw [← A.mul_act, G.inv_mul, A.one_act]

private theorem actInv' (G : FinGroup) {X : Type} (A : GAction G X)
    (g : G.carrier) (x : X) : A.act g (A.act (G.inv g) x) = x := by
  rw [← A.mul_act, G.mul_inv, A.one_act]

private def coind (G : FinGroup) (H : Subgroup G) {T : Type}
    (B : SubgroupAction G H T) : GAction G (CoindH G H B) where
  act g f := ⟨fun x => f.val (G.mul (G.inv g) x), by
    intro x h hh
    exact (congrArg f.val (G.mul_assoc (G.inv g) x h).symm).trans
      (f.property (G.mul (G.inv g) x) h hh)⟩
  one_act f := by
    apply Subtype.ext
    funext x
    change f.val (G.mul (G.inv G.one) x) = f.val x
    rw [invOne, G.one_mul]
  mul_act g h f := by
    apply Subtype.ext
    funext x
    change f.val (G.mul (G.inv (G.mul g h)) x) =
      f.val (G.mul (G.inv h) (G.mul (G.inv g) x))
    rw [invMul, G.mul_assoc]

private def exponential (G : FinGroup) {X : Type} (A : GAction G X) (I : Type) :
    GAction G (X → I) where
  act g f x := f (A.act (G.inv g) x)
  one_act f := by
    funext x
    rw [invOne, A.one_act]
  mul_act g h f := by
    funext x
    change f (A.act (G.inv (G.mul g h)) x) = f (A.act (G.inv h) (A.act (G.inv g) x))
    rw [invMul, A.mul_act]

private def toHMap (G : FinGroup) (H : Subgroup G) {S T : Type}
    (A : GAction G S) (B : SubgroupAction G H T) (φ : GMap A (coind G H B)) :
    HMap (resHAction G H A) B where
  toFun s := (φ.toFun s).val G.one
  map_act := by
    intro h hh s
    change (φ.toFun (A.act h s)).val G.one = B.act h hh ((φ.toFun s).val G.one)
    rw [φ.map_act]
    change (φ.toFun s).val (G.mul (G.inv h) G.one) = _
    rw [G.mul_one]
    have eq := (φ.toFun s).property G.one (G.inv h) (H.inv_mem hh)
    rw [G.one_mul] at eq
    rw [eq]
    exact congrArg (fun u : {g // H.mem g} => B.act u.val u.property ((φ.toFun s).val G.one))
      (Subtype.ext (invInv G h) :
        (⟨G.inv (G.inv h), H.inv_mem (H.inv_mem hh)⟩ : {g // H.mem g}) = ⟨h, hh⟩)

private def ofHMap (G : FinGroup) (H : Subgroup G) {S T : Type}
    (A : GAction G S) (B : SubgroupAction G H T) (ψ : HMap (resHAction G H A) B) :
    GMap A (coind G H B) where
  toFun s := ⟨fun x => ψ.toFun (A.act (G.inv x) s), by
    intro x h hh
    change ψ.toFun (A.act (G.inv (G.mul x h)) s) =
      B.act (G.inv h) (H.inv_mem hh) (ψ.toFun (A.act (G.inv x) s))
    rw [invMul, A.mul_act]
    exact ψ.map_act (H.inv_mem hh) _⟩
  map_act g s := by
    apply Subtype.ext
    funext x
    change ψ.toFun (A.act (G.inv x) (A.act g s)) =
      ψ.toFun (A.act (G.inv (G.mul (G.inv g) x)) s)
    rw [invMul, invInv, A.mul_act]

private theorem gmapExt {G : FinGroup} {X Y : Type}
    {A : GAction G X} {B : GAction G Y} {f g : GMap A B}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem hmapExt {G : FinGroup} {H : Subgroup G} {X Y : Type}
    {A : SubgroupAction G H X} {B : SubgroupAction G H Y} {f g : HMap A B}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem adjunction (G : FinGroup) (H : Subgroup G) (S T : Type)
    (A : GAction G S) (B : SubgroupAction G H T) :
    ∃ (C : GAction G (CoindH G H B))
      (toH : GMap A C → HMap (resHAction G H A) B)
      (ofH : HMap (resHAction G H A) B → GMap A C),
      IsCoindHAction G H B C ∧
      (∀ φ, ofH (toH φ) = φ) ∧ (∀ ψ, toH (ofH ψ) = ψ) := by
  refine ⟨coind G H B, toHMap G H A B, ofHMap G H A B, fun _ _ _ => rfl, ?_, ?_⟩
  · intro φ
    apply gmapExt
    funext s
    apply Subtype.ext
    funext x
    change (φ.toFun (A.act (G.inv x) s)).val G.one = (φ.toFun s).val x
    rw [φ.map_act]
    change (φ.toFun s).val (G.mul (G.inv (G.inv x)) G.one) = (φ.toFun s).val x
    rw [invInv, G.mul_one]
  · intro ψ
    apply hmapExt
    funext s
    change ψ.toFun (A.act (G.inv G.one) s) = ψ.toFun s
    rw [invOne, A.one_act]

private def cosetAct (G : FinGroup) (H : Subgroup G) :
    GAction G (LeftCoset G H) where
  act g := Quot.map (G.mul g) (by
    intro a b hab
    change H.mem (G.mul (G.inv b) a) at hab
    change H.mem (G.mul (G.inv (G.mul g b)) (G.mul g a))
    simpa only [invMul, G.mul_assoc, inv_mul_assoc] using hab)
  one_act q := by
    induction q using Quot.ind with
    | _ a => exact congrArg (mkCoset G H) (G.one_mul a)
  mul_act g h q := by
    induction q using Quot.ind with
    | _ a => exact congrArg (mkCoset G H) (G.mul_assoc g h a)

private theorem canonicalCoset (G : FinGroup) (H : Subgroup G) :
    IsLeftCosetAction G H (cosetAct G H) := fun _ _ => rfl

private def descend (G : FinGroup) (H : Subgroup G) (I : Type)
    (f : CoindH G H (trivHAction G H I)) : LeftCoset G H → I :=
  Quot.lift f.val (by
    intro a b hab
    change H.mem (G.mul (G.inv b) a) at hab
    have eq := f.property b (G.mul (G.inv b) a) hab
    change f.val (G.mul b (G.mul (G.inv b) a)) = f.val b at eq
    rwa [mul_inv_assoc] at eq)

private def ascend (G : FinGroup) (H : Subgroup G) (I : Type)
    (f : LeftCoset G H → I) : CoindH G H (trivHAction G H I) :=
  ⟨fun a => f (mkCoset G H a), by
    intro a h hh
    apply congrArg f
    apply Quot.sound
    change H.mem (G.mul (G.inv a) (G.mul a h))
    rwa [inv_mul_assoc]⟩

private def cosetEquiv (G : FinGroup) (H : Subgroup G) (I : Type) :
    GEquiv (coind G H (trivHAction G H I)) (exponential G (cosetAct G H) I) where
  toMap := ⟨descend G H I, by
    intro g f
    funext q
    induction q using Quot.ind
    rfl⟩
  invMap := ⟨ascend G H I, fun _ _ => rfl⟩
  left_inv f := Subtype.ext rfl
  right_inv f := by
    funext q
    induction q using Quot.ind
    rfl

private def stabilizer (G : FinGroup) (X : Type) (A : GAction G X) (x : X) :
    Subgroup G where
  mem g := A.act g x = x
  one_mem := A.one_act x
  mul_mem := by
    intro a b ha hb
    change A.act a x = x at ha
    change A.act b x = x at hb
    rw [A.mul_act, hb, ha]
  inv_mem := by
    intro a ha
    change A.act a x = x at ha
    rw [← ha, actInv, ha]

private def orbitAct (G : FinGroup) (X : Type) (A : GAction G X) (x : X) :
    GAction G (OrbitSub A x) where
  act g y := ⟨A.act g y.val, by
    obtain ⟨h, hh⟩ := y.property
    exact ⟨G.mul g h, by rw [A.mul_act, hh]⟩⟩
  one_act y := Subtype.ext (A.one_act y.val)
  mul_act g h y := Subtype.ext (A.mul_act g h y.val)

private def fromCoset (G : FinGroup) (X : Type) (A : GAction G X) (x : X) :
    GMap (cosetAct G (stabilizer G X A x)) (orbitAct G X A x) where
  toFun := Quot.lift (fun g => ⟨A.act g x, ⟨g, rfl⟩⟩) (by
    intro a b hab
    apply Subtype.ext
    change A.act (G.mul (G.inv b) a) x = x at hab
    rw [A.mul_act] at hab
    simpa only [actInv'] using congrArg (A.act b) hab)
  map_act := by
    intro g q
    induction q using Quot.ind with
    | _ a => exact Subtype.ext (A.mul_act g a x)

private theorem orbitInjective (G : FinGroup) (X : Type) (A : GAction G X) (x : X) :
    Function.Injective (fromCoset G X A x).toFun := by
  intro u v huv
  induction u using Quot.ind with
  | _ a =>
    induction v using Quot.ind with
    | _ b =>
      apply Quot.sound
      change A.act (G.mul (G.inv b) a) x = x
      have h : A.act a x = A.act b x := congrArg Subtype.val huv
      rw [A.mul_act, h, actInv]

private theorem orbitSurjective (G : FinGroup) (X : Type) (A : GAction G X) (x : X) :
    Function.Surjective (fromCoset G X A x).toFun := by
  intro y
  obtain ⟨g, hg⟩ := y.property
  exact ⟨mkCoset G (stabilizer G X A x) g, Subtype.ext hg⟩

private theorem c2Decomp :
    ∃ E : GAction c2Group (Bool → Fin 2),
      IsExpAction c2Group c2RegAction (Fin 2) E ∧
      (∀ f, ∃ k, InSameOrbit E (c2OrbitRep k) f) ∧
      (∀ k l, InSameOrbit E (c2OrbitRep k) (c2OrbitRep l) → k = l) ∧
      (∀ g : Bool, E.act g (c2OrbitRep 0) = c2OrbitRep 0) ∧
      (∀ g : Bool, E.act g (c2OrbitRep 1) = c2OrbitRep 1) ∧
      (∀ g : Bool, E.act g (c2OrbitRep 2) = c2OrbitRep 2 ↔ g = false) := by
  let E := exponential c2Group c2RegAction (Fin 2)
  refine ⟨E, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    have h : ∀ a b : Fin 2, ∃ k : Fin 3, ∃ g : Bool,
        c2OrbitRep k (xor g false) = a ∧ c2OrbitRep k (xor g true) = b := by decide
    obtain ⟨k, g, h₀, h₁⟩ := h (f false) (f true)
    refine ⟨k, g, funext fun i => ?_⟩
    cases i
    · exact h₀
    · exact h₁
  · intro k l ⟨g, hg⟩
    have h : ∀ (k l : Fin 3) (g : Bool),
        (∀ i : Bool, c2OrbitRep k (xor g i) = c2OrbitRep l i) → k = l := by decide
    exact h k l g (congrFun hg)
  · intro g
    funext i
    cases g <;> cases i <;> rfl
  · intro g
    funext i
    cases g <;> cases i <;> rfl
  · intro g
    cases g
    · exact ⟨fun _ => rfl, fun _ => E.one_act _⟩
    · constructor
      · intro h
        have hn : (1 : Fin 2) = 0 := congrFun h false
        exact (by decide : (1 : Fin 2) ≠ 0) hn |>.elim
      · intro h
        cases h

private def symmetricGroup : FinGroup where
  carrier := Fin 6
  one := 0
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

private def symmetricAction : GAction symmetricGroup (Fin 3) where
  act := s3Apply
  one_act := by decide
  mul_act := by
    change ∀ (g h : Fin 6) (i : Fin 3), s3Apply (s3Mul g h) i = s3Apply g (s3Apply h i)
    decide

private theorem s3Decomp :
    ∃ (G : FinGroup) (act3 : GAction G (Fin 3)) (E : GAction G (Fin 3 → Fin 3))
      (eG : G.carrier = Fin 6),
      IsS3Group G ∧
      (∀ g i, act3.act (eG.symm ▸ g) i = s3Apply g i) ∧
      IsExpAction G act3 (Fin 3) E ∧
      (∀ f, ∃ k, InSameOrbit E (s3OrbitRep k) f) ∧
      (∀ k l, InSameOrbit E (s3OrbitRep k) (s3OrbitRep l) → k = l) ∧
      (∀ k : Fin 10,
        countFin 6 (fun g =>
          decide (∀ i : Fin 3, E.act (eG.symm ▸ g) (s3OrbitRep k) i = s3OrbitRep k i)) =
          s3ExpectedStabOrder k ∧
        s3ExpectedStabOrder k * s3ExpectedOrbitSize k = 6) ∧
      sumFin 10 s3ExpectedOrbitSize = 27 := by
  let E := exponential symmetricGroup symmetricAction (Fin 3)
  refine ⟨symmetricGroup, symmetricAction, E, rfl, ⟨rfl, rfl, ?_, ?_⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, by decide⟩
  · intros
    rfl
  · intros
    rfl
  · intro f
    have h : ∀ a b c : Fin 3, ∃ k : Fin 10, ∃ g : Fin 6,
        s3OrbitRep k (s3Apply (s3Inv g) 0) = a ∧
        s3OrbitRep k (s3Apply (s3Inv g) 1) = b ∧
        s3OrbitRep k (s3Apply (s3Inv g) 2) = c := by decide
    obtain ⟨k, g, h₀, h₁, h₂⟩ := h (f 0) (f 1) (f 2)
    refine ⟨k, g, funext fun i => ?_⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · intro k l ⟨g, hg⟩
    have h : ∀ (k l : Fin 10) (g : Fin 6),
        (∀ i : Fin 3, s3OrbitRep k (s3Apply (s3Inv g) i) = s3OrbitRep l i) → k = l := by
      decide
    exact h k l g (congrFun hg)
  · change ∀ k : Fin 10,
      countFin 6 (fun g =>
        decide (∀ i : Fin 3, s3OrbitRep k (s3Apply (s3Inv g) i) = s3OrbitRep k i)) =
        s3ExpectedStabOrder k ∧
      s3ExpectedStabOrder k * s3ExpectedOrbitSize k = 6
    decide

private theorem flatten (n d : Nat) :
    ∃ (toFlat : ∀ B : Type, (Fin d → Fin n → B) → (Fin (n * d) → B))
      (ofFlat : ∀ B : Type, (Fin (n * d) → B) → (Fin d → Fin n → B)),
      (∀ B v, ofFlat B (toFlat B v) = v) ∧
      (∀ B w, toFlat B (ofFlat B w) = w) ∧
      (∀ (B B' : Type) (φ : B → B') (v : Fin d → Fin n → B),
        toFlat B' (fun j i => φ (v j i)) = fun idx => φ (toFlat B v idx)) := by
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  refine ⟨fun _ v k => v (e.symm k).2 (e.symm k).1,
    fun _ w j i => w (e (i, j)), ?_, ?_, fun _ _ _ _ => rfl⟩
  · intro B v
    funext j i
    simp
  · intro B w
    funext k
    simp

private theorem sumFin_eq (n : Nat) (f : Fin n → Nat) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, Fin.sum_univ_castSucc, ih]
    rfl

private theorem dimInvariant (G : FinGroup) (n r : Nat) (A : GAction G (Fin n))
    (d : Fin r → Nat) (f : Fin n → Fin r) (g : G.carrier) :
    fiberDim n r d (fun i => f (A.act (G.inv g) i)) = fiberDim n r d f := by
  let e : Fin n ≃ Fin n := ⟨A.act (G.inv g), A.act g, actInv' G A g, actInv G A g⟩
  rw [fiberDim, sumFin_eq, fiberDim, sumFin_eq]
  exact Equiv.sum_comp e (fun i => d (f i))

end OMA.WeilProof

open OMA.S_mo_479914 OMA.WeilProof in
theorem OMA.solution : type_of% @OMA.S_mo_479914.main := by
  refine ⟨adjunction, ?_, ?_, c2Decomp, s3Decomp, flatten, dimInvariant, ?_⟩
  · intro G H I
    exact ⟨coind G H (trivHAction G H I), cosetAct G H, exponential G (cosetAct G H) I,
      cosetEquiv G H I, fun _ _ _ => rfl, canonicalCoset G H, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · intro G X A x
    exact ⟨stabilizer G X A x, cosetAct G (stabilizer G X A x), orbitAct G X A x,
      fromCoset G X A x, fun _ => Iff.rfl, canonicalCoset G _, fun _ _ => rfl,
      fun _ _ h => orbitInjective G X A x h, orbitSurjective G X A x, fun _ => rfl⟩
  · intro d
    constructor
    · change 0 + d 0 + d 0 + d 0 = 3 * d 0
      omega
    · constructor
      · change 0 + d 0 + d 0 + d 1 = 2 * d 0 + d 1
        omega
      · change 0 + d 0 + d 1 + d 2 = d 0 + d 1 + d 2
        omega
