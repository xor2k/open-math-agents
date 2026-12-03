import OMAStatements.S_mo_203703
open OMA.S_mo_203703
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory

namespace OMA.Counterexample203703

abbrev L := LaxArrow Cat.{0, 0}
abbrev Z : Cat.{0, 0} := Cat.of (Discrete PEmpty)
abbrev U : Cat.{0, 0} := Cat.of (Discrete PUnit)
def emptyMap (B : Cat.{0, 0}) : Z ⟶ B := Cat.Hom.ofFunctor (Functor.empty B)
abbrev D (B : Cat.{0, 0}) : L := ⟨Z, B, emptyMap B⟩
abbrev X : L := D U
abbrev T : L := ⟨U, U, 𝟙 U⟩

def blank {A B : L} (e : A.dom → False) (f : A.cod ⟶ B.cod) : A ⟶ B where
  f₀ := Cat.Hom.ofFunctor
    { obj := fun a => (e a).elim
      map := fun {a} {_} _ => (e a).elim
      map_id := fun a => (e a).elim
      map_comp := fun {a} {_ _} _ _ => (e a).elim }
  f₁ := f
  nat := Cat.Hom₂.ofNatTrans
    { app := fun a => (e a).elim
      naturality := fun {a} {_} _ => (e a).elim }

lemma noObj (B : Cat.{0, 0}) : (D B).dom → False := fun a => a.as.elim

lemma empty_ext {A B : L} (e : A.dom → False) {f g : A ⟶ B}
    (h : f.f₁ = g.f₁) : f = g := by
  have h₀ : f.f₀ = g.f₀ := by
    apply Cat.Hom.ext
    apply CategoryTheory.Functor.ext
    · intro a
      exact (e a).elim
    · intro a
      exact (e a).elim
  change LaxArrowHom A B at f g
  cases f
  cases g
  dsimp at h h₀
  subst_vars
  congr 1
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext a
  exact (e a).elim

lemma unit_ext {B : Cat.{0, 0}} (f g : B ⟶ U) : f = g := by
  apply Cat.Hom.ext
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro a
    exact Subsingleton.elim (α := Discrete PUnit) _ _
  case h_map =>
    intro a b m
    let a' : Discrete PUnit := f.toFunctor.obj a
    let b' : Discrete PUnit := f.toFunctor.obj b
    exact Subsingleton.elim (α := a' ⟶ b') _ _

def inc (A : L) : D A.cod ⟶ A := blank (noObj _) (𝟙 _)
def onCod {B C : Cat.{0, 0}} (f : B ⟶ C) : D B ⟶ D C :=
  blank (noObj _) f

section
variable [CartesianMonoidalCategory L]
open CartesianMonoidalCategory SemiCartesianMonoidalCategory

lemma tensorEmpty (A : L) : (X ⊗ A).dom → False :=
  fun a => noObj U ((fst X A).f₀.toFunctor.obj a)

def intoTensor (A : L) : D A.cod ⟶ X ⊗ A :=
  lift (blank (noObj _) (Cat.Hom.ofFunctor ((Functor.const _).obj (Discrete.mk PUnit.unit))))
    (inc A)

def outTensor (A : L) : X ⊗ A ⟶ D A.cod :=
  blank (tensorEmpty A) (snd X A).f₁

lemma into_out (A : L) : intoTensor A ≫ outTensor A = 𝟙 _ := by
  apply empty_ext (noObj _)
  change (intoTensor A).f₁ ≫ (snd X A).f₁ = 𝟙 _
  exact congrArg LaxArrowHom.f₁ (lift_snd _ (inc A))

lemma out_into (A : L) : outTensor A ≫ intoTensor A = 𝟙 _ := by
  apply hom_ext
  · apply empty_ext (tensorEmpty A)
    apply unit_ext
  · rw [Category.assoc, Category.id_comp]
    unfold intoTensor
    rw [lift_snd]
    apply empty_ext (tensorEmpty A)
    change (snd X A).f₁ ≫ 𝟙 _ = _
    simp

lemma into_natural {A B : L} (f : A ⟶ B) :
    intoTensor A ≫ (tensorLeft X).map f = onCod f.f₁ ≫ intoTensor B := by
  apply hom_ext
  · apply empty_ext (noObj _)
    apply unit_ext
  · simp only [Category.assoc]
    change intoTensor A ≫ (X ◁ f) ≫ snd X B = _
    rw [whiskerLeft_snd]
    unfold intoTensor
    rw [← Category.assoc, lift_snd, lift_snd]
    apply empty_ext (noObj _)
    change 𝟙 _ ≫ f.f₁ = f.f₁ ≫ 𝟙 _
    simp

end
section
variable [CartesianMonoidalCategory L] [MonoidalClosed L]

abbrev exp (Y : L) : L := (Closed.rightAdj (X := X)).obj Y

def readEquiv (Y A : L) : (A ⟶ exp Y) ≃ (D A.cod ⟶ Y) where
  toFun f := intoTensor A ≫ ((Closed.adj (X := X)).homEquiv A Y).symm f
  invFun g := ((Closed.adj (X := X)).homEquiv A Y) (outTensor A ≫ g)
  left_inv f := by
    dsimp only
    rw [← Category.assoc, out_into]
    exact (congrArg ((Closed.adj (X := X)).homEquiv A Y)
      (Category.id_comp (((Closed.adj (X := X)).homEquiv A Y).symm f))).trans
      (((Closed.adj (X := X)).homEquiv A Y).apply_symm_apply f)
  right_inv g := by
    dsimp only
    rw [Equiv.symm_apply_apply, ← Category.assoc, into_out, Category.id_comp]

lemma read_natural (Y : L) {A B : L} (f : A ⟶ B) (g : B ⟶ exp Y) :
    readEquiv Y A (f ≫ g) = onCod f.f₁ ≫ readEquiv Y B g := by
  change intoTensor A ≫ ((Closed.adj (X := X)).homEquiv A Y).symm (f ≫ g) = _
  rw [Adjunction.homEquiv_naturality_left_symm, ← Category.assoc, into_natural]
  exact Category.assoc _ _ _

lemma restrict_bijective (Y : L) :
    Function.Bijective (fun f : T ⟶ exp Y => inc T ≫ f) := by
  have hn (f : T ⟶ exp Y) : readEquiv Y X (inc T ≫ f) = readEquiv Y T f := by
    rw [read_natural]
    have hi : onCod (inc T).f₁ = 𝟙 X := empty_ext (noObj U) rfl
    rw [hi, Category.id_comp]
  constructor
  · intro f g h
    apply (readEquiv Y T).injective
    exact (hn f).symm.trans ((congrArg (readEquiv Y X) h).trans (hn g))
  · intro g
    obtain ⟨f, hf⟩ := (readEquiv Y T).surjective (readEquiv Y X g)
    exact ⟨f, (readEquiv Y X).injective ((hn f).trans hf)⟩

end

inductive V
  | left
  | right
  | top

instance : PartialOrder V where
  le a b := a = b ∨ b = V.top
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hbc with rfl | hc
    · exact hab
    · exact Or.inr hc
  le_antisymm a b hab hba := by
    rcases hab with h | rfl
    · exact h
    · rcases hba with h | rfl
      · exact h.symm
      · rfl

abbrev Y₀ : L := D (Cat.of V)
abbrev star : U := Discrete.mk PUnit.unit

def point {B : Cat.{0, 0}} (v : B) : U ⟶ B :=
  Cat.Hom.ofFunctor ((Functor.const U).obj v)

def square {E : L} (p : E.dom) (v : E.cod)
    (h : E.arrow.toFunctor.obj p ⟶ v) : T ⟶ E where
  f₀ := point p
  f₁ := point v
  nat := Cat.Hom₂.ofNatTrans
    { app := fun _ => h
      naturality := by
        intro a b f
        change E.arrow.toFunctor.map (𝟙 p) ≫ h = h ≫ 𝟙 v
        simp }

lemma impossible [CartesianMonoidalCategory L] [MonoidalClosed L] : False := by
  let E := exp Y₀
  let r : D E.cod ⟶ Y₀ := readEquiv Y₀ E (𝟙 E)
  let k : Y₀ ⟶ E := (readEquiv Y₀ Y₀).symm (𝟙 Y₀)
  have hk : onCod k.f₁ ≫ r = 𝟙 Y₀ := by
    change onCod k.f₁ ≫ readEquiv Y₀ E (𝟙 E) = _
    rw [← read_natural, Category.comp_id]
    exact (readEquiv Y₀ Y₀).apply_symm_apply _
  have hkobj (v : V) : r.f₁.toFunctor.obj (k.f₁.toFunctor.obj v) = v :=
    congrArg (fun f : Y₀ ⟶ Y₀ => f.f₁.toFunctor.obj v) hk
  have hex (v : E.cod) : ∃ p : E.dom, Nonempty (E.arrow.toFunctor.obj p ⟶ v) := by
    let g : X ⟶ E := blank (noObj U) (point v)
    obtain ⟨f, hf⟩ := (restrict_bijective Y₀).surjective g
    have hv : f.f₁.toFunctor.obj star = v :=
      congrArg (fun q : X ⟶ E => q.f₁.toFunctor.obj star) hf
    refine ⟨f.f₀.toFunctor.obj star, ⟨?_⟩⟩
    rw [← hv]
    exact f.nat.toNatTrans.app star
  have huniq (p q : E.dom) (v : E.cod)
      (hp : E.arrow.toFunctor.obj p ⟶ v) (hq : E.arrow.toFunctor.obj q ⟶ v) :
      p = q := by
    have he : square p v hp = square q v hq := by
      apply (restrict_bijective Y₀).injective
      apply empty_ext (noObj U)
      rfl
    exact congrArg (fun f : T ⟶ E => f.f₀.toFunctor.obj star) he
  let F := k.f₁.toFunctor
  obtain ⟨p, ⟨hp⟩⟩ := hex (F.obj V.left)
  obtain ⟨q, ⟨hq⟩⟩ := hex (F.obj V.right)
  have hpt : E.arrow.toFunctor.obj p ⟶ F.obj V.top :=
    hp ≫ F.map (homOfLE (X := V) (Or.inr rfl))
  have hqt : E.arrow.toFunctor.obj q ⟶ F.obj V.top :=
    hq ≫ F.map (homOfLE (X := V) (Or.inr rfl))
  have hpq := huniq p q _ hpt hqt
  subst q
  have hl := leOfHom (X := V) (r.f₁.toFunctor.map hp)
  have hr := leOfHom (X := V) (r.f₁.toFunctor.map hq)
  rw [hkobj] at hl hr
  change (_ : V) = V.left ∨ V.left = V.top at hl
  change (_ : V) = V.right ∨ V.right = V.top at hr
  rcases hl with h | h <;> rcases hr with j | j
  · exact V.noConfusion (h.symm.trans j)
  · exact V.noConfusion j
  · exact V.noConfusion h
  · exact V.noConfusion h

end OMA.Counterexample203703

theorem OMA.solution : type_of% @OMA.S_mo_203703.main := by
  intro h
  obtain ⟨cm, ⟨mc⟩⟩ := h Cat.{0, 0}
  let _ : CartesianMonoidalCategory OMA.Counterexample203703.L := cm
  let _ : MonoidalClosed OMA.Counterexample203703.L := mc
  exact OMA.Counterexample203703.impossible
