import OMAStatements.S_mo_462309
import Mathlib

namespace OMA.P_mo_462309

open CategoryTheory Opposite TopologicalSpace
open OMA.S_mo_462309

noncomputable section

/-- A point records the faces containing an edge (two faces) or a vertex (three faces).
The order is reverse inclusion, so a vertex lies below each of its incident edges. -/
private abbrev Point :=
  {s : Finset (Fin 4) // 2 ≤ s.card ∧ s.card ≤ 3}ᵒᵈ

local instance : TopologicalSpace Point := Topology.lowerSet Point

private abbrev space : TopCat := TopCat.of Point

private def face (i : Fin 4) : Opens space :=
  ⟨{x | i ∈ x.val}, fun _ _ hxy hx => hxy hx⟩

private def inclusion (i : Fin 3) : Fin 4 := i.castSucc

private def subcover (i : Fin 3) : Opens space := face (inclusion i)

private lemma subcover_covers : Cover subcover := by
  have h : ∀ s : Finset (Fin 4), 2 ≤ s.card → ∃ j : Fin 3, inclusion j ∈ s := by
    decide
  intro x
  exact h x.val x.property.1

private lemma face_covers : Cover face := by
  intro x
  obtain ⟨i, hi⟩ := subcover_covers x
  exact ⟨inclusion i, hi⟩

private abbrev Coeff := ZMod 2

/-- A section takes equal values at comparable points. This is a local predicate
because an open containing the greater point also contains the lesser one. -/
private def sectionPredicate : TopCat.LocalPredicate (fun _ : space => Coeff) where
  pred f := ∀ x y, x.val ≤ y.val → f x = f y
  res _ _ hf _ _ hxy := hf _ _ hxy
  locality f h x y hxy := by
    obtain ⟨W, hy, i, hW⟩ := h y
    have hx : x.val ∈ W := W.isOpen hxy hy
    exact hW ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy

private def sectionGroup (U : Opens space) : AddSubgroup (U → Coeff) where
  carrier := {f | sectionPredicate.pred f}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hf hg := fun _ _ hxy => congrArg₂ (· + ·) (hf _ _ hxy) (hg _ _ hxy)
  neg_mem' hf := fun _ _ hxy => congrArg Neg.neg (hf _ _ hxy)

private def presheaf : space.Presheaf AddCommGrpCat where
  obj U := AddCommGrpCat.of (sectionGroup U.unop)
  map {U _} i := AddCommGrpCat.ofHom
    { toFun := fun (f : sectionGroup U.unop) =>
        ⟨fun x => f.val ⟨x.val, i.unop.le x.property⟩, sectionPredicate.res i.unop f.val f.property⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def sheaf : space.Sheaf AddCommGrpCat :=
  ⟨presheaf, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) presheaf).2
    (TopCat.subpresheafToTypes.isSheaf sectionPredicate)⟩

private def evaluate {W : Opens space} (f : Sections sheaf.presheaf W) (x : W) : Coeff :=
  (show sectionGroup W from f).val x

private lemma section_ext {W : Opens space} {a b : Sections sheaf.presheaf W}
    (h : ∀ x : W, evaluate a x = evaluate b x) : a = b :=
  Subtype.ext (funext h)

private def weight (i j k : Fin 4) : Coeff :=
  if ({i, j, k} : Finset (Fin 4)) = {1, 2, 3} then 1 else 0

private def cocycle : C2 sheaf.presheaf face :=
  fun i j k => ⟨fun _ => weight i j k, fun _ _ _ => rfl⟩

/-- In characteristic two the indicator of the unordered triple is alternating.
Its coboundary vanishes on the tuples having at most three distinct indices. -/
private lemma weight_cocycle :
    ∀ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)).card ≤ 3 →
      weight j k l - weight i k l + weight i j l - weight i j k = 0 := by
  decide

private lemma isCocycle : Cocycle sheaf.presheaf face cocycle := by
  intro i j k l
  apply section_ext
  intro x
  change weight j k l - weight i k l + weight i j l - weight i j k = 0
  apply weight_cocycle
  refine (Finset.card_le_card ?_).trans x.val.property.2
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    (show i ∈ x.val.val ∧ j ∈ x.val.val ∧ k ∈ x.val.val ∧ l ∈ x.val.val from
      ⟨x.property.1.1.1, x.property.1.1.2, x.property.1.2, x.property.2⟩)

private lemma refines (j : Fin 3) : subcover j ≤ face (inclusion j) := le_rfl

private lemma refined_is_boundary :
    ∃ b, coboundary sheaf.presheaf subcover b =
      refineCocycle sheaf.presheaf inclusion refines cocycle := by
  have h : ∀ i j k : Fin 3, weight (inclusion i) (inclusion j) (inclusion k) = 0 := by
    decide
  refine ⟨fun _ _ => 0, ?_⟩
  funext i j k
  apply section_ext
  intro x
  change (0 : Coeff) - 0 + 0 = weight (inclusion i) (inclusion j) (inclusion k)
  rw [h, sub_zero, add_zero]

/-- The edge indexed by two distinct faces is the greatest point of their intersection. -/
private def edge (i j : Fin 4) (hij : i ≠ j) : Pair face i j := by
  have hcard : ({i, j} : Finset (Fin 4)).card = 2 := Finset.card_pair hij
  refine ⟨⟨{i, j}, by rw [hcard]; decide⟩, ?_⟩
  change i ∈ ({i, j} : Finset (Fin 4)) ∧ j ∈ ({i, j} : Finset (Fin 4))
  simp

private lemma evaluate_at_edge {i j : Fin 4} (hij : i ≠ j)
    (f : Sections sheaf.presheaf (Pair face i j)) (x : Pair face i j) :
    evaluate f x = evaluate f (edge i j hij) := by
  have hf := (show sectionGroup (Pair face i j) from f).property
  apply hf
  change ({i, j} : Finset (Fin 4)) ⊆ x.val.val
  exact Finset.insert_subset x.property.1 (Finset.singleton_subset_iff.mpr x.property.2)

private lemma coboundary_weight (b : C1 sheaf.presheaf face)
    (hb : coboundary sheaf.presheaf face b = cocycle)
    {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    evaluate (b j k) (edge j k hjk.ne) -
      evaluate (b i k) (edge i k (hij.trans hjk).ne) +
      evaluate (b i j) (edge i j hij.ne) = weight i j k := by
  have hcard : ({i, j, k} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hjk.ne]
    simp [hij.ne, (hij.trans hjk).ne]
  let x : Triple face i j k := by
    refine ⟨⟨{i, j, k}, by rw [hcard]; decide⟩, ?_⟩
    change (i ∈ ({i, j, k} : Finset (Fin 4)) ∧ j ∈ ({i, j, k} : Finset (Fin 4))) ∧
      k ∈ ({i, j, k} : Finset (Fin 4))
    simp
  have hx := congrArg (fun (d : C2 sheaf.presheaf face) => evaluate (d i j k) x) hb
  change evaluate (b j k) ⟨x.val, ⟨x.property.1.2, x.property.2⟩⟩ -
    evaluate (b i k) ⟨x.val, ⟨x.property.1.1, x.property.2⟩⟩ +
    evaluate (b i j) ⟨x.val, x.property.1⟩ = weight i j k at hx
  rwa [evaluate_at_edge hjk.ne, evaluate_at_edge (hij.trans hjk).ne,
    evaluate_at_edge hij.ne] at hx

/-- Evaluating a coboundary on the oriented boundary of the tetrahedron cancels every
pair term, whereas the cocycle contributes one. -/
private lemma not_boundary : ¬ ∃ b, coboundary sheaf.presheaf face b = cocycle := by
  rintro ⟨b, hb⟩
  have h012 := coboundary_weight b hb (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have h013 := coboundary_weight b hb (i := 0) (j := 1) (k := 3) (by decide) (by decide)
  have h023 := coboundary_weight b hb (i := 0) (j := 2) (k := 3) (by decide) (by decide)
  have h123 := coboundary_weight b hb (i := 1) (j := 2) (k := 3) (by decide) (by decide)
  change _ = (0 : Coeff) at h012 h013 h023
  change _ = (1 : Coeff) at h123
  have h : (0 : Coeff) = 1 := by
    linear_combination h123 - h023 + h013 - h012
  exact zero_ne_one h

end

end OMA.P_mo_462309

open OMA.P_mo_462309 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462309.main) := by
  intro h
  exact not_boundary (h space sheaf (Fin 4) (Fin 3) face subcover
    face_covers subcover_covers inclusion refines cocycle isCocycle refined_is_boundary)
