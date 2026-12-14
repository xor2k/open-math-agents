import OMAStatements.S_mo_142126

open OMA.S_mo_142126
namespace RealizationProof

variable {Y : CosimplicialTop} {X : SSet} {L M : Frame} {A Z : TopSpace}

lemma fe {f g : FrameHom L M} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

lemma ce {f g : ContMap A Z} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

def inc (Y : CosimplicialTop) {X : SSet} {n : Nat} (x : X.obj n) :
    ContMap (Y.obj n) (geomReal Y X) where
  toFun y := Quot.mk _ ⟨n, x, y⟩
  isOpen_preimage h := h n x

lemma oe {U V : (openFrame (geomReal Y X)).Carrier}
    (h : ∀ n (x : X.obj n), (openFrameMap (inc Y x)).toFun U =
      (openFrameMap (inc Y x)).toFun V) : U = V := by
  apply Subtype.ext
  funext q
  exact Quot.inductionOn q fun p => congrArg (fun W => W.1 p.pt) (h p.deg p.simplex)

def glue (U : CompatOpen Y X) : (openFrame (geomReal Y X)).Carrier :=
  ⟨Quot.lift (fun p : RealPt Y X => (U.openAt p.deg p.simplex).1 p.pt) (by
    intro a b h
    cases h with
    | step α x y => exact propext (U.compat α x y).symm),
   fun n x => (U.openAt n x).2⟩

def restrictOp (Y : CosimplicialTop) (X : SSet) :
    FrameHom (openFrame (geomReal Y X)) (realFrame Y X) where
  toFun U := {
    openAt := fun _ x => (openFrameMap (inc Y x)).toFun U
    compat := fun α x y => Iff.of_eq (congrArg U.1 (Quot.sound (RealRel.step α x y))).symm
  }
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := by
    apply (realFrame Y X).le_antisymm
    · rintro n x y ⟨U, h, hy⟩
      exact ⟨_, ⟨_, ⟨U, h, rfl⟩, rfl⟩, hy⟩
    · rintro n x y ⟨W, ⟨V, ⟨U, h, rfl⟩, rfl⟩, hy⟩
      exact ⟨U, h, hy⟩

def assemble (F : L.Carrier → CompatOpen Y X)
    (g : ∀ n, X.obj n → FrameHom L (openFrame (Y.obj n)))
    (e : ∀ n x a, (F a).openAt n x = (g n x).toFun a) :
    FrameHom L (openFrame (geomReal Y X)) where
  toFun a := glue (F a)
  map_top := oe fun n x => (e n x _).trans (g n x).map_top
  map_inf a b := oe fun n x => by
    change (F _).openAt n x = (openFrame (Y.obj n)).inf ((F a).openAt n x) ((F b).openAt n x)
    rw [e, e, e, (g n x).map_inf]
  map_sSup S := oe fun n x => by
    refine (e n x _).trans (((g n x).map_sSup S).trans ?_)
    rw [(openFrameMap (inc Y x)).map_sSup]
    apply congrArg (openFrame (Y.obj n)).sSup
    funext W
    apply propext
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, (e n x a).symm⟩
    · rintro ⟨U, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, e n x a⟩

def projection (Y : CosimplicialTop) (X : SSet) (n : Nat) (x : X.obj n) :
    FrameHom (realFrame Y X) (openFrame (Y.obj n)) where
  toFun U := U.openAt n x
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := by
    apply congrArg (openFrame (Y.obj n)).sSup
    funext W
    exact propext ⟨fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩, fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩⟩

def iso (Y : CosimplicialTop) (X : SSet) :
    FrameIso (openFrame (geomReal Y X)) (realFrame Y X) where
  toHom := restrictOp Y X
  invHom := assemble (fun a => a) (projection Y X) (fun _ _ _ => rfl)
  left_inv _ := oe fun _ _ => rfl
  right_inv _ := rfl

def forward (Y : CosimplicialTop) (X : SSet) (L : Frame)
    (f : FrameHom L (openFrame (geomReal Y X))) : SSetHom X (locNerve Y L) where
  app x := FrameHom.comp (openFrameMap (inc Y x)) f
  natural α x := fe fun a => Subtype.ext (funext fun y =>
    congrArg (f.toFun a).1 (Quot.sound (RealRel.step α x y)))

def backward (Y : CosimplicialTop) (X : SSet) (L : Frame)
    (g : SSetHom X (locNerve Y L)) : FrameHom L (openFrame (geomReal Y X)) :=
  assemble (fun a => {
    openAt := fun _ x => (g.app x).toFun a
    compat := fun α x y => Iff.of_eq (congrArg
      (fun f : FrameHom L (openFrame (Y.obj _)) => (f.toFun a).1 y) (g.natural α x)).symm
  }) (fun _ x => g.app x) (fun _ _ _ => rfl)

def toSing (f : ContMap (geomReal Y X) Z) : SSetHom X (singSSet Y Z) where
  app x := ContMap.comp f (inc Y x)
  natural α x := ce fun y => congrArg f.toFun (Quot.sound (RealRel.step α x y))

def fromSing (g : SSetHom X (singSSet Y Z)) : ContMap (geomReal Y X) Z where
  toFun := Quot.lift (fun p => (g.app p.simplex).toFun p.pt) (by
    intro a b h
    cases h with
    | step α x y =>
      exact congrArg (fun f : ContMap (Y.obj _) Z => f.toFun y) (g.natural α x))
  isOpen_preimage h _ x := (g.app x).isOpen_preimage h

def yon (Y : CosimplicialTop) (k : Nat) :
    Homeo (geomReal Y (representableSSet k)) (Y.obj k) where
  toMap := fromSing {
    app := fun α => Y.map α
    natural := fun β α => ce (Y.map_comp α β)
  }
  invMap := inc Y (X := representableSSet k) (simplexId k)
  left_inv q := Quot.inductionOn q fun p =>
    (Quot.sound (RealRel.step (X := representableSSet k) p.simplex (simplexId k) p.pt)).symm
  right_inv := Y.map_id k

def opensIso (h : Homeo A Z) : FrameIso (openFrame A) (openFrame Z) where
  toHom := openFrameMap h.invMap
  invHom := openFrameMap h.toMap
  left_inv U := Subtype.ext (funext fun x => congrArg U.1 (h.left_inv x))
  right_inv U := Subtype.ext (funext fun x => congrArg U.1 (h.right_inv x))

def ev (A : TopSpace) (x : A.Carrier) : FrameHom (openFrame A) propFrame where
  toFun U := U.1 x
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := propext
    ⟨fun ⟨U, h, hx⟩ => ⟨_, ⟨U, h, rfl⟩, hx⟩,
     by rintro ⟨p, ⟨U, h, rfl⟩, hx⟩; exact ⟨U, h, hx⟩⟩

lemma inj (h : IsSober Z) (f g : ContMap A Z) (e : openFrameMap f = openFrameMap g) :
    f = g := by
  apply ce
  intro x
  obtain ⟨z, _, hu⟩ := h (ev Z (f.toFun x))
  exact (hu _ (fun _ => Iff.rfl)).trans (hu (g.toFun x) fun U =>
    Iff.of_eq (congrArg (fun F : FrameHom (openFrame Z) (openFrame A) =>
      (F.toFun U).1 x) e)).symm

lemma surj (h : IsSober Z) (F : FrameHom (openFrame Z) (openFrame A)) :
    ∃ f : ContMap A Z, openFrameMap f = F := by
  let P := fun x => h (FrameHom.comp (ev A x) F)
  let f := fun x => Classical.choose (P x)
  have e (U : (openFrame Z).Carrier) : (fun x => U.1 (f x)) = (F.toFun U).1 :=
    funext fun x => propext ((Classical.choose_spec (P x)).1 U).symm
  refine ⟨⟨f, ?_⟩, fe fun U => Subtype.ext (e U)⟩
  intro U hU
  exact (e ⟨U, hU⟩).symm ▸ (F.toFun ⟨U, hU⟩).2

lemma indiscrete : ¬ IsSober indiscreteBool := by
  intro h
  obtain ⟨z, _, hu⟩ := h (ev indiscreteBool false)
  have e : false = true := (hu false (fun _ => Iff.rfl)).trans (hu true (fun U => U.2)).symm
  cases e

def constant (b : Bool) : ContMap (stdOrderCosimp.obj 0) indiscreteBool where
  toFun _ := b
  isOpen_preimage _ _ _ _ h := h

lemma witness : constant false ≠ constant true ∧
    openFrameMap (constant false) = openFrameMap (constant true) := by
  constructor
  · intro h
    have e : false = true := congrArg
      (fun f : ContMap (stdOrderCosimp.obj 0) indiscreteBool => f.toFun (0 : Fin 1)) h
    cases e
  · exact fe fun U => Subtype.ext (funext fun _ => propext U.2)

abbrev D := alexandrovSimplex 1
abbrev O := openFrame D

def upper : O.Carrier :=
  ⟨fun i : Fin 2 => i = 1, by
    change ∀ i j : Fin 2, i ≤ j → i = 1 → j = 1
    intro i j h hi
    omega⟩

lemma two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

lemma distinguishes (x y : Fin 2) (h : upper.1 x ↔ upper.1 y) : x = y := by
  change x = 1 ↔ y = 1 at h
  omega

lemma sober : IsSober D := by
  intro F
  classical
  let p : Prop := F.toFun upper
  let z : Fin 2 := if p then 1 else 0
  have hz : F.toFun upper ↔ upper.1 z := by
    change p ↔ z = 1
    unfold z
    split
    · exact iff_of_true ‹_› rfl
    · exact iff_of_false ‹_› (by decide)
  refine ⟨z, ?_, fun y hy => distinguishes y z ((hy upper).symm.trans hz)⟩
  intro U
  by_cases h : U.1 (0 : Fin 2)
  · have e : U = O.top := by
      apply Subtype.ext
      funext i
      exact propext ⟨fun _ => trivial, fun _ => U.2 (0 : Fin 2) i (Nat.zero_le _) h⟩
    rw [e, F.map_top]
    exact Iff.rfl
  by_cases k : U.1 (1 : Fin 2)
  · have e : U = upper := by
      apply Subtype.ext
      apply funext
      intro i
      apply propext
      change U.1 i ↔ i = (1 : Fin 2)
      rcases two i with rfl | rfl
      · exact iff_of_false h (show (0 : Fin 2) ≠ 1 by decide)
      · exact iff_of_true k rfl
    rw [e]
    exact hz
  have empty (i : Fin 2) : ¬ U.1 i := by
    rcases two i with rfl | rfl
    · exact h
    · exact k
  have e : U = O.sSup (fun _ => False) := by
    apply Subtype.ext
    funext i
    exact propext ⟨fun hi => (empty i hi).elim, fun ⟨_, hf, _⟩ => hf.elim⟩
  apply iff_of_false _ (empty z)
  rw [e, F.map_sSup]
  rintro ⟨_, ⟨_, hf, _⟩, _⟩
  exact hf

end RealizationProof

open RealizationProof

theorem OMA.solution : type_of% @OMA.S_mo_142126.main := by
  refine ⟨fun Y X => ⟨iso Y X⟩, ?_, ?_, ?_, ?_, sober, indiscrete,
    constant false, constant true, witness⟩
  · intro Y
    exact ⟨forward Y, backward Y, fun _ _ _ => fe fun _ => oe fun _ _ => rfl,
      fun _ _ _ => rfl, fun {_ _} _ _ _ => rfl, fun _ {_ _} _ _ => rfl⟩
  · intro Y X Z
    exact ⟨toSing, fromSing, fun f => ce fun q => Quot.inductionOn q fun _ => rfl,
      fun _ => rfl⟩
  · intro Y k
    exact ⟨⟨yon Y k⟩, ⟨opensIso (yon Y k)⟩⟩
  · intro Y Z h n
    exact ⟨inj h, surj h⟩
