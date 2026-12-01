import OMAStatements.S_mo_511095
import Mathlib

namespace OMA.P_mo_511095

open FirstOrder FirstOrder.Language OMA.S_mo_511095

private inductive EdgeSymbol : ℕ → Type
  | edge : EdgeSymbol 2

private abbrev edgeLanguage : Language where
  Functions _ := Empty
  Relations := EdgeSymbol

private abbrev Vertex := Bool × Bool

private instance vertexStructure : edgeLanguage.Structure Vertex where
  funMap f _ := Empty.elim f
  RelMap r v := by
    change EdgeSymbol _ at r
    cases r
    exact (v 0).2 = false ∧ (v 0).1 = (v 1).1 ∧ (v 1).2 = true

/-- Removing the constant sequence at one target leaves all finite projections surjective. -/
private def puncturedPower : edgeLanguage.Substructure (ℕ → Vertex) where
  carrier := {y | ∃ i, y i ≠ (true, true)}
  fun_mem f := Empty.elim f

private theorem projects (F : Finset ℕ) (g : ℕ → Vertex) :
    ∃ y ∈ puncturedPower, ∀ i ∈ F, y i = g i := by
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset F
  refine ⟨fun i => if i ∈ F then g i else (false, false), ⟨k, ?_⟩, ?_⟩
  · simp [hk]
  · intro i hi
    simp [hi]

private def source (b : Bool) : puncturedPower :=
  ⟨fun _ => (b, false), ⟨0, by simp⟩⟩

private def hasSuccessor : edgeLanguage.Formula Unit :=
  (Relations.boundedFormula₂ (L := edgeLanguage) EdgeSymbol.edge
    (.var (.inl ())) (.var (.inr (0 : Fin 1)))).ex

private theorem realize_hasSuccessor (y : puncturedPower) :
    hasSuccessor.Realize (fun _ => y) ↔
      ∃ z : puncturedPower, ∀ i,
        (y.val i).2 = false ∧ (y.val i).1 = (z.val i).1 ∧ (z.val i).2 = true := by
  unfold hasSuccessor Formula.Realize
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro z
  exact BoundedFormula.realize_rel₂ (L := edgeLanguage)

private theorem firstSource_hasSuccessor :
    hasSuccessor.Realize (fun _ => source false) := by
  apply (realize_hasSuccessor _).mpr
  refine ⟨⟨fun _ => (false, true), ⟨0, by simp⟩⟩, ?_⟩
  intro i
  exact ⟨rfl, rfl, rfl⟩

private theorem secondSource_hasNoSuccessor :
    ¬ hasSuccessor.Realize (fun _ => source true) := by
  intro h
  obtain ⟨z, hz⟩ := (realize_hasSuccessor _).mp h
  obtain ⟨i, hi⟩ := z.property
  exact hi (Prod.ext (hz i).2.1.symm (hz i).2.2)

private def swapEdges : Vertex ≃ Vertex :=
  Equiv.prodCongr (Equiv.swap false true) (Equiv.refl Bool)

private def swapPower (n : ℕ) : (Fin n → Vertex) ≃[edgeLanguage] (Fin n → Vertex) where
  toEquiv := Equiv.piCongrRight (fun _ => swapEdges)
  map_fun' f _ := Empty.elim f
  map_rel' := by
    intro k r v
    change EdgeSymbol k at r
    cases r
    change (∀ i : Fin n, (v 0 i).2 = false ∧
        Equiv.swap false true (v 0 i).1 = Equiv.swap false true (v 1 i).1 ∧
        (v 1 i).2 = true) ↔ _
    exact forall_congr' fun _ => by
      rw [(Equiv.swap false true).injective.eq_iff]
      rfl

/-- Formula invariance under isomorphism, as in mo-211562.lean by AkiRA-COM-FP. -/
private theorem sameFormulas (n : ℕ) (φ : edgeLanguage.Formula Unit) :
    φ.Realize (M := Fin n → Vertex) (fun _ _ => (true, false)) ↔
      φ.Realize (M := Fin n → Vertex) (fun _ _ => (false, false)) := by
  have h := StrongHomClass.realize_formula (swapPower n) φ
    (v := fun _ _ => (false, false))
  change φ.Realize (fun _ _ => (Equiv.swap false true false, false)) ↔ _ at h
  simpa only [Equiv.swap_apply_left] using h

end OMA.P_mo_511095

open OMA.P_mo_511095 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511095.main) := by
  intro h
  obtain ⟨φ, n, hn⟩ := h edgeLanguage Vertex ℕ puncturedPower projects hasSuccessor
  obtain ⟨_, hfirst⟩ := hn (source false)
  obtain ⟨_, hsecond⟩ := hn (source true)
  exact secondSource_hasNoSuccessor
    (hsecond.mpr ((sameFormulas n φ).mpr (hfirst.mp firstSource_hasSuccessor)))
