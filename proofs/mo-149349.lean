import OMAStatements.S_mo_149349

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen

namespace OMA.S_mo_149349.Proof

private def vertex {n : ℕ} (j : Fin (n + 1)) : Δ[n] _⦋0⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ j)

private def coordinate {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (p : Δ[n].obj d) (k : Fin (d.unop.len + 1)) : Fin (n + 1) :=
  (stdSimplex.objEquiv (n := ⦋n⦌) (m := d) p).toOrderHom k

private lemma simplex_map_vertex {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (p : Δ[n].obj d) (k : Fin (d.unop.len + 1)) :
    Δ[n].map (SimplexCategory.const ⦋0⦌ d.unop k).op p = vertex (coordinate p k) := by
  apply stdSimplex.objEquiv.injective
  simp only [stdSimplex.map_apply, vertex, Equiv.apply_symm_apply, unop_op]
  apply SimplexCategory.Hom.ext
  rfl

private lemma tuple_naturality {A : SSet} {L V : Type} (u : A ⟶ tuples L V)
    {d e : SimplexCategoryᵒᵖ} (q : d ⟶ e) (x : A.obj d) :
    u.app e (A.map q x) = ((u.app d x).1, (u.app d x).2 ∘ q.unop.toOrderHom) := by
  exact ConcreteCategory.congr_hom (u.naturality q) x

private lemma horn_vertex_mem {n : ℕ} (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ}
    (x : (Λ[n + 1, i] : SSet.{0}).obj d) (k : Fin (d.unop.len + 1)) :
    vertex.{0} (coordinate x.1 k) ∈ (horn.{0} (n + 1) i).obj (op ⦋0⦌) := by
  let q := (SimplexCategory.const ⦋0⦌ d.unop k).op
  let p : Δ[n + 1] _⦋0⦌ := Δ[n + 1].map q x.1
  have hp : p ∈ (horn.{0} (n + 1) i).obj (op ⦋0⦌) :=
    (horn.{0} (n + 1) i).map q x.2
  have he : p = vertex.{0} (coordinate x.1 k) := simplex_map_vertex x.1 k
  exact he ▸ hp

private lemma horn_center_mem {n : ℕ} (i : Fin (n + 2)) :
    vertex i ∈ Λ[n + 1, i].obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  refine ⟨i.succAbove 0, Fin.succAbove_ne i 0, ?_⟩
  rintro ⟨k, hk⟩
  exact Fin.succAbove_ne i 0 hk.symm

private lemma horn_vertex_label {n : ℕ} {i : Fin (n + 2)} {L V : Type}
    (u : (Λ[n + 1, i] : SSet) ⟶ tuples L V) {j : Fin (n + 2)}
    (hj : vertex j ∈ Λ[n + 1, i].obj (op ⦋0⦌)) :
    (u.app (op ⦋0⦌) ⟨vertex j, hj⟩).1 =
      (u.app (op ⦋0⦌) ⟨vertex i, horn_center_mem i⟩).1 := by
  obtain ⟨r, hri, hr⟩ := (mem_horn_iff_notMem_range _ i).mp hj
  have hrj : r ≠ j := fun h => hr ⟨0, h.symm⟩
  let p : Δ[n + 1] _⦋1⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe _ _ (min_le_max (a := i) (b := j)))
  have h₀ : p 0 = min i j := rfl
  have h₁ : p 1 = max i j := rfl
  have hp (k : Fin 2) : p k = min i j ∨ p k = max i j := by
    fin_cases k
    · exact Or.inl h₀
    · exact Or.inr h₁
  have hp' : p ∈ Λ[n + 1, i].obj (op ⦋1⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨r, hri, ?_⟩
    rintro ⟨k, hk⟩
    rcases hp k with h | h <;> rw [h] at hk
    · exact (min_rec' (fun s => s ≠ r) (Ne.symm hri) (Ne.symm hrj)) hk
    · exact (max_rec' (fun s => s ≠ r) (Ne.symm hri) (Ne.symm hrj)) hk
  let x : (Λ[n + 1, i] : SSet) _⦋1⦌ := ⟨p, hp'⟩
  have hlabel (k : Fin 2) (l : Fin (n + 2)) (h : p k = l)
      (hl : vertex l ∈ Λ[n + 1, i].obj (op ⦋0⦌)) :
      (u.app (op ⦋0⦌) ⟨vertex l, hl⟩).1 = (u.app (op ⦋1⦌) x).1 := by
    let q := (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
    have he : (Λ[n + 1, i] : SSet).map q x = ⟨vertex l, hl⟩ := by
      apply Subtype.ext
      change Δ[n + 1].map q p = _
      rw [simplex_map_vertex]
      exact congrArg vertex h
    rw [← he]
    exact congrArg Prod.fst (tuple_naturality u q x)
  rcases le_total i j with hij | hji
  · exact (hlabel 1 j (h₁.trans (max_eq_right hij)) hj).trans
      (hlabel 0 i (h₀.trans (min_eq_left hij))
        (horn_center_mem i)).symm
  · exact (hlabel 0 j (h₀.trans (min_eq_right hji)) hj).trans
      (hlabel 1 i (h₁.trans (max_eq_left hji))
        (horn_center_mem i)).symm

private lemma extend_horn {n : ℕ} (i : Fin (n + 2)) {L V : Type} [Inhabited V]
    (u : (Λ[n + 1, i] : SSet) ⟶ tuples L V) :
    ∃ a : Δ[n + 1] ⟶ tuples L V, Λ[n + 1, i].ι ≫ a = u := by
  classical
  let label := (u.app (op ⦋0⦌) ⟨vertex i, horn_center_mem i⟩).1
  let values (j : Fin (n + 2)) : V :=
    if h : vertex j ∈ Λ[n + 1, i].obj (op ⦋0⦌) then
      (u.app (op ⦋0⦌) ⟨vertex j, h⟩).2 0
    else default
  let a : Δ[n + 1] ⟶ tuples L V :=
    { app d := ↾fun p => (label, fun k => values (coordinate p k))
      naturality d e q := by
        apply TypeCat.homEquiv.injective
        funext p
        rfl }
  refine ⟨a, ?_⟩
  apply NatTrans.ext
  funext d
  apply TypeCat.homEquiv.injective
  funext x
  change (label, fun k => values (coordinate x.1 k)) = u.app d x
  have he (k : Fin (d.unop.len + 1)) :
      u.app (op ⦋0⦌) ⟨vertex (coordinate x.1 k), horn_vertex_mem i x k⟩ =
        ((u.app d x).1, fun _ => (u.app d x).2 k) := by
    let q := (SimplexCategory.const ⦋0⦌ d.unop k).op
    have hq : (Λ[n + 1, i] : SSet).map q x =
        ⟨vertex (coordinate x.1 k), horn_vertex_mem i x k⟩ := Subtype.ext (simplex_map_vertex x.1 k)
    rw [← hq]
    exact tuple_naturality u q x
  apply Prod.ext
  · exact (horn_vertex_label u (horn_vertex_mem i x 0)).symm.trans (congrArg Prod.fst (he 0))
  · funext k
    change values (coordinate x.1 k) = _
    dsimp only [values]
    rw [dif_pos (horn_vertex_mem i x k)]
    exact congrArg (fun z : (tuples L V) _⦋0⦌ => z.2 0) (he k)

private lemma tuples_kan {L V : Type} [Inhabited V] : KanComplex (tuples L V) := by
  rw [KanComplex.iff]
  intro n i faces hf
  obtain ⟨a, ha⟩ := extend_horn i hf.desc
  refine ⟨a, fun j hj => ?_⟩
  calc
    stdSimplex.δ j ≫ a = horn.ι i j hj ≫ (Λ[n + 1, i].ι ≫ a) := by simp
    _ = faces j hj := by rw [ha, hf.ι_desc]

private lemma projection_fibration : Fibration project := by
  rw [modelCategoryQuillen.fibration_iff]
  intro A B g hg
  rw [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, hn⟩ := hg
  cases hn with
  | mk i =>
    constructor
    intro u b sq
    obtain ⟨a, ha⟩ := extend_horn i (u ≫ retract)
    refine ⟨⟨⟨lift a b, ?_, ?_⟩⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simpa only [Category.assoc, lift_fst, retract] using ha
      · simpa only [Category.assoc, lift_snd, project] using sq.w.symm
    · exact lift_snd _ _

private noncomputable def interpolate {A : SSet} (l r : A ⟶ Y) : A ⊗ Δ[1] ⟶ Y where
  app d := ↾fun p => ((), fun k =>
    if coordinate p.2 k = 0 then (l.app d p.1).2 k else (r.app d p.1).2 k)
  naturality d e q := by
    apply TypeCat.homEquiv.injective
    funext p
    have hl := tuple_naturality l q p.1
    have hr := tuple_naturality r q p.1
    change ((), fun k => if coordinate (Δ[1].map q p.2) k = 0 then
        (l.app e (A.map q p.1)).2 k else (r.app e (A.map q p.1)).2 k) =
      ((), fun k => if coordinate p.2 (q.unop.toOrderHom k) = 0 then
        (l.app d p.1).2 (q.unop.toOrderHom k) else (r.app d p.1).2 (q.unop.toOrderHom k))
    rw [hl, hr]
    rfl

private lemma interpolate_zero {A : SSet} (l r : A ⟶ Y) :
    ι₀ ≫ interpolate l r = l := by
  apply NatTrans.ext
  funext d
  obtain ⟨⟨m⟩⟩ := d
  apply TypeCat.homEquiv.injective
  funext x
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · funext k
    change (if coordinate (ι₀.app _ x).2 k = 0 then
      (l.app _ x).2 k else (r.app _ x).2 k) = (l.app _ x).2 k
    have h : coordinate (ι₀.app _ x).2 k = 0 := ι₀_app_snd_apply x k
    exact if_pos h

private lemma interpolate_one {A : SSet} (l r : A ⟶ Y) :
    ι₁ ≫ interpolate l r = r := by
  apply NatTrans.ext
  funext d
  obtain ⟨⟨m⟩⟩ := d
  apply TypeCat.homEquiv.injective
  funext x
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · funext k
    change (if coordinate (ι₁.app _ x).2 k = 0 then
      (l.app _ x).2 k else (r.app _ x).2 k) = (r.app _ x).2 k
    have h : coordinate (ι₁.app _ x).2 k = 1 := ι₁_app_snd_apply x k
    rw [if_neg (h.trans_ne (by decide))]

private lemma interpolate_relative {A B : SSet} (v : B ⟶ A) (l r : A ⟶ Y)
    (h : v ≫ l = v ≫ r) :
    (v ▷ Δ[1]) ≫ interpolate l r = fst B Δ[1] ≫ v ≫ l := by
  apply NatTrans.ext
  funext d
  apply TypeCat.homEquiv.injective
  funext p
  have he : l.app d (v.app d p.1) = r.app d (v.app d p.1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h d) p.1
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · funext k
    change (if coordinate p.2 k = 0 then
      (l.app d (v.app d p.1)).2 k else (r.app d (v.app d p.1)).2 k) =
        (l.app d (v.app d p.1)).2 k
    rw [← he, ite_self]

private lemma weak_filling : WeakFilling := by
  intro n i u b hu
  obtain ⟨a, ha⟩ := extend_horn i u
  have hl : Λ[n + 1, i].ι ≫ (a ≫ f) = u ≫ f := by rw [← Category.assoc, ha]
  refine ⟨a, interpolate (a ≫ f) b, ha, interpolate_zero _ _, interpolate_one _ _, ?_⟩
  rw [interpolate_relative _ _ _ (hl.trans hu), hl]

private lemma graph_project : graph ≫ project = f := by simp [graph, project]

private lemma graph_retract : graph ≫ retract = 𝟙 X := by simp [graph, retract]

private lemma graph_homotopy : Nonempty (Homotopy (retract ≫ graph) (𝟙 E)) := by
  let h := lift (fst E Δ[1] ≫ retract) (interpolate (retract ≫ f) project)
  refine ⟨{ h := h, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · change ι₀ ≫ h = retract ≫ graph
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [h, retract, project, graph, interpolate_zero]
  · change ι₁ ≫ h = 𝟙 E
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [h, retract, project, interpolate_one]
  · apply NatTrans.ext
    funext d
    apply TypeCat.homEquiv.injective
    funext p
    have hp : p.1.1 ∈ (⊥ : E.Subcomplex).obj d := p.1.2
    exact hp.elim

private lemma strict_label (w : (strictFiber : SSet) _⦋0⦌) : w.1.1 = false := by
  have hw : f.app (op ⦋0⦌) w.1 ∈ (Subcomplex.ofSimplex base).obj (op ⦋0⦌) := w.2
  obtain ⟨q, hq⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hw
  exact (congrArg (fun z : Y _⦋0⦌ => z.2 0) hq).symm

private lemma comparison_not_surjective : ¬ Function.Surjective (mapπ₀ comparison) := by
  let label (w : (homotopyFiber : SSet) _⦋0⦌) : Bool := w.1.1.1
  have hlabel ⦃x y : (homotopyFiber : SSet) _⦋0⦌⦄ (e : Edge x y) : label x = label y := by
    have hx : e.edge.1.1.1 = label x := congrArg label e.src_eq
    have hy : e.edge.1.1.1 = label y := congrArg label e.tgt_eq
    exact hx.symm.trans hy
  let inv := π₀.lift label hlabel
  let point : (homotopyFiber : SSet) _⦋0⦌ :=
    ⟨((true, fun _ => false), base), Subcomplex.mem_ofSimplex_obj base⟩
  intro hs
  obtain ⟨z, hz⟩ := hs (π₀.mk point)
  obtain ⟨w, rfl⟩ := π₀.mk_surjective z
  rw [mapπ₀_mk] at hz
  have he : label (comparison.app _ w) = label point := congrArg inv hz
  have hw : retract.app (op ⦋0⦌) (graph.app (op ⦋0⦌) w.1) = w.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app graph_retract (op ⦋0⦌)) w.1
  have hcomp : label (comparison.app _ w) = w.1.1 := congrArg Prod.fst hw
  change label (comparison.app _ w) = true at he
  rw [hcomp, strict_label w] at he
  contradiction

end OMA.S_mo_149349.Proof

open OMA.S_mo_149349.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_149349.main := by
  exact ⟨tuples_kan, tuples_kan, projection_fibration, graph_project, graph_retract,
    graph_homotopy, weak_filling, comparison_not_surjective⟩
