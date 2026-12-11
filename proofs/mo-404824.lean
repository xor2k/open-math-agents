import OMAStatements.S_mo_404824
import Mathlib

open OMA.S_mo_404824
open scoped BigOperators

namespace GerbeProof

private local instance moduleAdd {R : CRing} (M : RMod R) : AddCommGroup M.carrier :=
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  letI : Zero M.carrier := ⟨M.zero⟩
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with
    add_comm := M.add_comm }

private def additive {R : CRing} {M N : RMod R}
    (f : M.carrier → N.carrier) (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    M.carrier →+ N.carrier :=
  AddMonoidHom.mk' f hf

private theorem cast_smul {R : CRing} (M : RMod R) (n : ℕ) (x : M.carrier) :
    M.smul (natCast R n) x = n • x := by
  induction n with
  | zero =>
    have h : M.smul R.zero x + M.smul R.zero x = M.smul R.zero x + 0 := by
      change M.add (M.smul R.zero x) (M.smul R.zero x) =
        M.add (M.smul R.zero x) M.zero
      rw [← M.add_smul, R.zero_add, M.add_comm _ M.zero, M.zero_add]
    exact add_left_cancel h
  | succ n ih =>
    rw [natCast, M.add_smul, M.one_smul, succ_nsmul]
    exact congrArg (fun y => M.add y x) ih

private theorem fixedExact {R : CRing} {r : ℕ} {hr : 0 < r} {u : R.carrier}
    (hu : R.mul u (natCast R r) = R.one)
    {A B C : CyclicGMod R r hr} (f : GModHom A B) (g : GModHom B C)
    (h : IsGShortExact f g) : IsShortExact (invMap f) (invMap g) := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  rcases h with ⟨hi, hs, he⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y e
    exact Subtype.ext (hi _ _ (congrArg Subtype.val e))
  · intro z
    obtain ⟨y, hy⟩ := hs z.val
    let s : B.mod.carrier := ∑ b : Fin r, B.act b y
    have hfix (a : Fin r) : B.act a s = s := by
      change (additive (B.act a) (B.act_add a)) s = s
      rw [show (additive (B.act a) (B.act_add a)) s =
          ∑ b : Fin r, B.act a (B.act b y) from map_sum _ _ _]
      exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun b => (B.add_act a b y).symm)
    refine ⟨⟨B.mod.smul u s, fun a => by rw [B.act_smul, hfix]⟩, Subtype.ext ?_⟩
    change g.toHom.fn (B.mod.smul u s) = z.val
    rw [g.toHom.map_smul]
    have hm : g.toHom.fn s = ∑ b : Fin r, C.act b z.val := by
      change (additive g.toHom.fn g.toHom.map_add) s = _
      rw [show (additive g.toHom.fn g.toHom.map_add) s =
          ∑ b : Fin r, g.toHom.fn (B.act b y) from map_sum _ _ _]
      exact Finset.sum_congr rfl fun b _ => by rw [g.equiv, hy]
    rw [hm, show (∑ b : Fin r, C.act b z.val) = ∑ _b : Fin r, z.val from
      Finset.sum_congr rfl (fun b _ => z.property b)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← cast_smul,
      ← C.mod.mul_smul, hu, C.mod.one_smul]
  · intro y
    constructor
    · intro e
      obtain ⟨x, hx⟩ := (he y.val).mp (congrArg Subtype.val e)
      refine ⟨⟨x, fun a => hi _ _ ?_⟩, Subtype.ext hx⟩
      rw [f.equiv, hx, y.property a]
    · rintro ⟨x, hx⟩
      exact Subtype.ext ((he y.val).mpr ⟨x.val, congrArg Subtype.val hx⟩)

private def mapPair {R : CRing} {r : ℕ} {hr : 0 < r}
    (p : List (CyclicGMod R r hr) × List (CyclicGMod R r hr)) :
    List (RMod R) × List (RMod R) :=
  (p.1.map invSubmod, p.2.map invSubmod)

private theorem mapRel {R : CRing} {r : ℕ} {hr : 0 < r} {u : R.carrier}
    (hu : R.mul u (natCast R r) = R.one) {p q}
    (h : K0GModRel R r hr p q) : K0ModRel R (mapPair p) (mapPair q) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | add_congr _ _ ih₁ ih₂ =>
    simpa [mapPair, List.map_append] using K0ModRel.add_congr ih₁ ih₂
  | swap_pos A B => exact .swap_pos (invSubmod A) (invSubmod B)
  | cancel A => exact .cancel (invSubmod A)
  | iso e =>
    exact .iso ⟨invMap e.toHom, invMap e.invHom,
      fun x => Subtype.ext (e.left_inv x.val), fun y => Subtype.ext (e.right_inv y.val)⟩
  | exact f g h => exact .exact (invMap f) (invMap g) (fixedExact hu f g h)

private def push {R : CRing} {r : ℕ} {hr : 0 < r} {u : R.carrier}
    (hu : R.mul u (natCast R r) = R.one) : K0GMod R r hr → K0Mod R :=
  Quot.lift (fun p => Quot.mk (K0ModRel R) (mapPair p)) fun _ _ h =>
    Quot.sound (mapRel hu h)

private theorem pushAdd {R : CRing} {r : ℕ} {hr : 0 < r} {u : R.carrier}
    (hu : R.mul u (natCast R r) = R.one) (x y : K0GMod R r hr) :
    push hu (k0GAdd x y) = k0ModAdd (push hu x) (push hu y) := by
  induction x using Quot.ind with
  | mk x =>
    induction y using Quot.ind with
    | mk y =>
      rcases x with ⟨p, n⟩
      rcases y with ⟨q, m⟩
      change Quot.mk (K0ModRel R) ((p ++ q).map invSubmod, (n ++ m).map invSubmod) =
        Quot.mk (K0ModRel R) (p.map invSubmod ++ q.map invSubmod,
          n.map invSubmod ++ m.map invSubmod)
      rw [List.map_append, List.map_append]

private theorem trivialClass {R : CRing} {r : ℕ} {hr : 0 < r} (M : RMod R) :
    k0ModClass (invSubmod (trivGMod r hr M)) = k0ModClass M :=
  Quot.sound (K0ModRel.iso
    ⟨⟨Subtype.val, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨fun x => ⟨x, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun _ => rfl, fun _ => rfl⟩)

private theorem regularClass (R : CRing) {r : ℕ} (hr : 0 < r) :
    k0ModClass (invSubmod (regGMod R r hr)) = k0ModClass (baseRMod R) := by
  let i₀ : Fin r := ⟨0, hr⟩
  apply Quot.sound
  apply K0ModRel.iso
  refine ⟨⟨fun x => x.val i₀, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun z => ⟨fun _ => z, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩,
    ?_, fun _ => rfl⟩
  intro x
  apply Subtype.ext
  funext i
  have h := congrFun (x.property i) i₀
  change x.val ⟨(0 + i.val) % r, _⟩ = x.val i₀ at h
  have hi : (⟨(0 + i.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = i :=
    Fin.ext (by
      change (0 + i.val) % r = i.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt])
  rw [hi] at h
  exact h.symm

private theorem zeroClass {R : CRing} (M : RMod R)
    (hz : ∀ x : M.carrier, x = M.zero) : k0ModClass M = k0ModZero R := by
  let f : RModHom M M := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
  have h : IsShortExact f f :=
    ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => hz x⟩⟩
  have h₁ : K0ModRel R ([M], [M]) ([M, M], [M]) :=
    .add_congr (K0ModRel.exact f f h) (K0ModRel.refl ([], [M]))
  have h₂ : K0ModRel R ([M, M], [M]) ([M], []) :=
    .add_congr (K0ModRel.refl ([M], [])) (K0ModRel.cancel M)
  exact Quot.sound (.trans (.symm (.trans h₁ h₂)) (.cancel M))

private theorem twistedClass {R : CRing} {r : ℕ} {hr : 0 < r}
    (ζ u : R.carrier) (hζ : powR R ζ r = R.one)
    (hu : R.mul u (R.add R.one (R.neg ζ)) = R.one) :
    k0ModClass (invSubmod (twistedLine R r hr ζ hζ)) = k0ModZero R := by
  apply zeroClass
  intro x
  have hx : R.mul ζ x.val = x.val := by
    have hp : powR R ζ 1 = ζ := R.one_mul ζ
    by_cases h : 1 < r
    · have h' := x.property ⟨1, h⟩
      change R.mul (powR R ζ 1) x.val = x.val at h'
      rwa [hp] at h'
    · have h' : r = 1 := by omega
      have hz : ζ = R.one := by simpa only [h', hp] using hζ
      exact (congrArg (fun c => R.mul c x.val) hz).trans (R.one_mul _)
  let M := baseRMod R
  let y : M.carrier := x.val
  change M.smul ζ y = y at hx
  have hz : M.smul R.zero y = M.zero := cast_smul M 0 y
  have hn : M.add (M.smul (R.neg ζ) y) y = M.zero := by
    calc
      _ = M.add (M.smul (R.neg ζ) y) (M.smul ζ y) :=
        congrArg (M.add (M.smul (R.neg ζ) y)) hx.symm
      _ = M.zero := by rw [← M.add_smul, R.add_left_neg, hz]
  have hvan : M.smul (R.add R.one (R.neg ζ)) y = M.zero := by
    rw [M.add_smul, M.one_smul, M.add_comm, hn]
  have hu0 : M.smul u M.zero = M.zero :=
    (additive (M.smul u) (M.smul_add u)).map_zero
  apply Subtype.ext
  change y = M.zero
  calc
    y = M.smul R.one y := (M.one_smul y).symm
    _ = M.smul u (M.smul (R.add R.one (R.neg ζ)) y) := by rw [← M.mul_smul, hu]
    _ = M.zero := by rw [hvan, hu0]

private local instance : DecidableEq f3Ring.carrier :=
  inferInstanceAs (DecidableEq (Fin 3))

private theorem signPower : powR f3Ring ⟨2, by decide⟩ 2 = f3Ring.one := by decide

private def f3Diff (a b : Fin 3) : Fin 3 := f3Ring.add a (f3Ring.neg b)

private def diagonal :
    GModHom (trivGMod 2 (by decide) (baseRMod f3Ring)) (regGMod f3Ring 2 (by decide)) :=
  ⟨⟨fun x _ => x, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def difference :
    GModHom (regGMod f3Ring 2 (by decide))
      (twistedLine f3Ring 2 (by decide) ⟨2, by decide⟩ signPower) where
  toHom :=
    { fn := fun v => f3Diff (v 0) (v 1)
      map_add := by
        have h : ∀ a b c d : Fin 3,
            (f3Diff (f3Ring.add a c) (f3Ring.add b d)).val =
              (f3Ring.add (f3Diff a b) (f3Diff c d) : Fin 3).val := by decide
        intro v w
        exact Fin.ext (h (v 0) (v 1) (w 0) (w 1))
      map_smul := by
        have h : ∀ c a b : Fin 3,
            (f3Diff (f3Ring.mul c a) (f3Ring.mul c b)).val =
              (f3Ring.mul c (f3Diff a b) : Fin 3).val := by decide
        intro c v
        exact Fin.ext (h c (v 0) (v 1)) }
  equiv := by
    intro a v
    fin_cases a
    · change f3Diff (v 0) (v 1) = f3Ring.mul f3Ring.one (f3Diff (v 0) (v 1))
      exact (f3Ring.one_mul _).symm
    · have h : ∀ x y : Fin 3,
          (f3Diff y x).val =
            (f3Ring.mul (powR f3Ring ⟨2, by decide⟩ 1) (f3Diff x y) : Fin 3).val :=
        by decide
      exact Fin.ext (h (v 0) (v 1))

private theorem f3Exact : IsGShortExact diagonal difference := by
  refine ⟨fun x y h => congrFun h (0 : Fin 2), ?_, ?_⟩
  · intro z
    have hz : ∀ x : Fin 3, f3Diff x f3Ring.zero = x := by decide
    exact ⟨fun i => if i = 0 then z else f3Ring.zero, hz z⟩
  · intro v
    have h : ∀ x y : Fin 3, (f3Diff x y).val = 0 ↔ x.val = y.val := by decide
    change Fin 2 → Fin 3 at v
    change f3Diff (v 0) (v 1) = (f3Ring.zero : Fin 3) ↔
      ∃ x : Fin 3, (fun _ : Fin 2 => x) = v
    constructor
    · intro e
      have hv : v 0 = v 1 := Fin.ext ((h _ _).mp (congrArg Fin.val e))
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i
      · rfl
      · exact hv
    · rintro ⟨x, hx⟩
      apply Fin.ext
      exact (h _ _).mpr (by rw [← hx])

end GerbeProof

open GerbeProof

theorem OMA.solution : type_of% @OMA.S_mo_404824.main := by
  constructor
  · intro R r hr u hu
    refine ⟨fun f g h => fixedExact hu f g h, push hu, pushAdd hu, fun _ => rfl,
      trivialClass, trivialClass _, regularClass R hr, trivialClass _, ?_⟩
    exact twistedClass
  · exact ⟨by decide, signPower, Quot.sound (K0GModRel.exact diagonal difference f3Exact)⟩
