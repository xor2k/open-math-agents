import OMAStatements.S_mo_404337

open OMA.S_mo_404337

namespace FrameProof

universe u v

variable {A : KripkeFrame.{u}} {B : KripkeFrame.{v}}

lemma pull (f : BoundedMorphism A B) (V : Nat → B.World → Prop)
    (φ : ModalFormula) (x : A.World) :
    satisfies A (fun n y => V n (f.toFun y)) x φ ↔ satisfies B V (f.toFun x) φ := by
  induction φ generalizing x with
  | var n => rfl
  | bot => rfl
  | imp p q hp hq =>
    simp only [satisfies, hp, hq]
  | box p hp =>
    simp only [satisfies]
    constructor
    · intro h z hz
      obtain ⟨y, hy, rfl⟩ := f.back x z hz
      exact (hp y).mp (h y hy)
    · intro h y hy
      exact (hp y).mpr (h _ (f.forth x y hy))

lemma restrictValid (f : BoundedMorphism A B) (hi : Function.Injective f.toFun)
    {φ : ModalFormula} (h : frameValid B φ) : frameValid A φ := by
  intro V x
  let W : Nat → B.World → Prop := fun n z => ∃ y, f.toFun y = z ∧ V n y
  have he : (fun n y => W n (f.toFun y)) = V := by
    funext n y
    apply propext
    constructor
    · rintro ⟨z, hz, hv⟩
      exact hi hz ▸ hv
    · exact fun hv => ⟨y, rfl, hv⟩
  have t := (pull f W φ x).mpr (h W _)
  rw [he] at t
  exact t

lemma preserve (f : BoundedMorphism A B) (hs : Function.Surjective f.toFun)
    (φ : ModalFormula) (h : frameValid A φ) : frameValid B φ := by
  intro V z
  obtain ⟨x, rfl⟩ := hs z
  exact (pull f V φ x).mp (h _ x)

def inclusion (F : KripkeFrame.{1}) (w : F.World) :
    BoundedMorphism (genSubframe F w) F where
  toFun x := x.1
  forth _ _ h := h
  back x y h := ⟨⟨y, x.2.tail h⟩, h, rfl⟩

lemma generated (F : KripkeFrame.{1}) (φ : ModalFormula) :
    frameValid F φ ↔ ∀ w, frameValid (genSubframe F w) φ := by
  constructor
  · exact fun h w => restrictValid (inclusion F w) Subtype.val_injective h
  · intro h V w
    exact (pull (inclusion F w) V φ ⟨w, .refl⟩).mp (h w _ _)

def component {I : Type} (F : I → KripkeFrame.{0}) (i : I) :
    BoundedMorphism (F i) (disjointUnion F) where
  toFun x := ⟨i, x⟩
  forth _ _ h := ⟨rfl, h⟩
  back := by
    rintro x ⟨j, y⟩ ⟨e, h⟩
    change i = j at e
    subst j
    exact ⟨y, h, rfl⟩

lemma unionValid (I : Type) (F : I → KripkeFrame.{0}) (φ : ModalFormula) :
    frameValid (disjointUnion F) φ ↔ ∀ i, frameValid (F i) φ := by
  constructor
  · intro h i
    apply restrictValid (component F i) _ h
    intro x y e
    change (⟨i, x⟩ : (disjointUnion F).World) = ⟨i, y⟩ at e
    cases e
    rfl
  · rintro h V ⟨i, x⟩
    exact (pull (component F i) V φ x).mp (h i _ _)

variable (F : KripkeFrame.{1})
  (h : ∀ w, Small.{0} {x : F.World // F.rel w x}) (w : F.World)

include h in
lemma smallGenerated : Small.{0} (genSubframe F w).World := by
  let R := Relation.ReflTransGen F.rel w
  let E (x : F.World) : {y // F.rel x y} ≃ Shrink.{0} {y // F.rel x y} :=
    equivShrink _
  let step (s : Σ T : Type, T → {x // R x}) : Σ T : Type, T → {x // R x} :=
    ⟨Σ a : s.1, Shrink.{0} {y // F.rel (s.2 a).1 y}, fun p =>
      let y := (E (s.2 p.1).1).symm p.2
      ⟨y.1, (s.2 p.1).2.tail y.2⟩⟩
  let layer : Nat → Σ T : Type, T → {x // R x} :=
    Nat.rec ⟨Unit, fun _ => ⟨w, .refl⟩⟩ (fun _ s => step s)
  let f : (Σ n, (layer n).1) → {x // R x} := fun p => (layer p.1).2 p.2
  apply small_of_surjective (f := f)
  rintro ⟨x, hx⟩
  change Relation.ReflTransGen F.rel w x at hx
  induction hx with
  | refl => exact ⟨⟨0, ()⟩, rfl⟩
  | @tail x y hx hxy ih =>
    obtain ⟨⟨n, a⟩, ha⟩ := ih
    have e : (layer n).2 a = ⟨x, hx⟩ := ha
    let b : {z // F.rel ((layer n).2 a).1 z} := ⟨y, by rw [e]; exact hxy⟩
    refine ⟨⟨n + 1, ⟨a, E _ b⟩⟩, Subtype.ext ?_⟩
    change ((E _).symm (E _ b)).1 = y
    rw [Equiv.symm_apply_apply]

lemma reduceFrame (A : KripkeFrame.{1}) [Small.{0} A.World] :
    ∃ B : KripkeFrame.{0}, ∀ φ, frameValid B φ ↔ frameValid A φ := by
  let e : A.World ≃ Shrink.{0} A.World := equivShrink _
  let B : KripkeFrame.{0} := ⟨Shrink.{0} A.World, fun x y => A.rel (e.symm x) (e.symm y)⟩
  let f : BoundedMorphism B A :=
    { toFun := e.symm
      forth := fun _ _ hxy => hxy
      back := by
        intro x y hxy
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        change A.rel (e.symm x) (e.symm (e y))
        rwa [Equiv.symm_apply_apply] }
  exact ⟨B, fun φ => ⟨preserve f e.symm.surjective φ, restrictValid f e.symm.injective⟩⟩

include h in
lemma reduction : ∃ G : KripkeFrame.{0}, ∀ φ, frameValid G φ ↔ frameValid F φ := by
  classical
  let I := {φ // ¬ frameValid F φ}
  have bad (i : I) : ∃ x, ¬ frameValid (genSubframe F x) i.1 := by
    by_contra hn
    exact i.2 ((generated F i.1).mpr fun x => by
      by_contra hx
      exact hn ⟨x, hx⟩)
  let root (i : I) := Classical.choose (bad i)
  have red (i : I) : ∃ B : KripkeFrame.{0}, ∀ φ,
      frameValid B φ ↔ frameValid (genSubframe F (root i)) φ := by
    letI := smallGenerated F h (root i)
    exact reduceFrame _
  let G (i : I) := Classical.choose (red i)
  refine ⟨disjointUnion G, fun φ => ?_⟩
  rw [unionValid]
  constructor
  · intro hv
    by_contra hn
    let i : I := ⟨φ, hn⟩
    exact Classical.choose_spec (bad i) ((Classical.choose_spec (red i) φ).mp (hv i))
  · intro hv i
    exact (Classical.choose_spec (red i) φ).mpr ((generated F φ).mp hv (root i))

end FrameProof

theorem OMA.solution : type_of% @OMA.S_mo_404337.main :=
  ⟨FrameProof.generated, FrameProof.unionValid, fun _ _ => FrameProof.preserve,
    FrameProof.reduction⟩
