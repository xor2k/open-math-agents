import Mathlib

namespace OMA.S_mo_356893

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet
universe u
noncomputable section

-- A skeleton of finite pointed sets, with none as basepoint.
abbrev Γ := InducedCategory _ (fun n : ULift.{u} ℕ ↦ Pointed.of (none : Option (Fin n.down)))
def ar (n : ℕ) : Γ.{u} := ULift.up n
def proj (n : ℕ) (i : Fin n) : ar.{u} n ⟶ ar 1 :=
  InducedCategory.homMk ⟨fun x : Option (Fin n) ↦ if x = some i then some (0 : Fin 1) else none,
    if_neg (show (none : Option (Fin n)) ≠ some i by simp)⟩

def same {K X : SSet.{u}} (f g : K ⟶ X) : Prop :=
  ∃ h : K ⊗ coherentIso ⟶ X,
    lift (𝟙 K) (SSet.const coherentIso.x₀) ≫ h = f ∧
    lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ h = g

-- Strict diagrams presenting functors from finite pointed sets to Cat∞.
def symmetricMonoidal (V : Γ.{u} ⥤ SSet.{u}) : Prop :=
  (∀ n, Quasicategory (V.obj n)) ∧ ∀ n : ℕ,
    let s := Pi.lift (fun i : Fin n ↦ V.map (proj n i))
    ∃ r : (∏ᶜ fun _ : Fin n ↦ V.obj (ar 1)) ⟶ V.obj (ar n),
      same (s ≫ r) (𝟙 _) ∧ same (r ≫ s) (𝟙 _)

variable (V : Γ.{u} ⥤ SSet.{u})
abbrev Family (K : SSet.{u}) := ∀ n : Γ.{u}, K ⊗ nerve (Over n) ⟶ V.obj n

def inert {m n : Γ.{u}} (f : m ⟶ n) : Prop :=
  ∀ j : Fin n.down, ∃! i : Fin m.down, f.hom.toFun (some i) = some j

-- Lax limit via the overcategory weights, carrying inert arrows to equivalences.
def algebras {K : SSet.{u}} (A : Family V K) : Prop :=
  (∀ (m n : Γ.{u}) (f : m ⟶ n),
    A m ≫ V.map f = (𝟙 K ⊗ₘ nerveMap (Over.map f)) ≫ A n) ∧
  ∀ (m n : Γ.{u}) (f : m ⟶ n), inert f → ∀ k : K _⦋0⦌,
    let e : Over.mk f ⟶ Over.mk (𝟙 n) := Over.homMk f
    ∃ h : coherentIso ⟶ V.obj n, h.app _ coherentIso.hom.edge =
      (A n).app _ (K.σ 0 k, (nerve.edgeMk e).edge)

def underlying {K : SSet.{u}} (A : Family V K) : K ⟶ V.obj (ar 1) :=
  lift (𝟙 K) (SSet.const (nerveEquiv.symm (Over.mk (𝟙 (ar 1))))) ≫ A (ar 1)

-- The boundary specifies both diagrams and the chosen algebra maps at every vertex.
theorem main : ¬ ∀ (W : Γ.{u} ⥤ SSet.{u}), symmetricMonoidal W → ∀ I : SSet.{u},
    let K := I ⊗ Δ[1]
    let J := (I.skeleton 0).unionProd (∂Δ[1])
    ∀ A : Family W J, algebras W A → ∀ f : K ⟶ W.obj (ar 1), J.ι ≫ f = underlying W A →
    ∃ B : Family W K, algebras W B ∧ (∀ n, (J.ι ⊗ₘ 𝟙 _) ≫ B n = A n) ∧
      ∃ H : K ⊗ Δ[1] ⟶ W.obj (ar 1), ι₀ ≫ H = f ∧ ι₁ ≫ H = underlying W B ∧
        (J.ι ⊗ₘ 𝟙 _) ≫ H = fst _ _ ≫ underlying W A := by sorry

end
end OMA.S_mo_356893
