import OMAStatements.S_mo_290942

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet.stdSimplex (asOrderHom objMk)

universe u

private lemma lowerFace_le {m : ℕ} {i j : Fin (m + 2)} (hij : i < j)
    (x : Fin (m + 1)) : j.succAbove x ≤ i.succAbove x := by
  by_cases hx : x.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hx, Fin.succAbove_of_castSucc_lt _ _ (hx.trans hij)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hx)]
    by_cases hj : x.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
      exact x.castSucc_le_succ
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj)]

private def prismOrderMap {m : ℕ} (i j : Fin (m + 2)) (hij : i < j) :
    Fin (m + 1) × Fin 2 →o Fin (m + 2) where
  toFun p := if p.2 = 0 then j.succAbove p.1 else i.succAbove p.1
  monotone' := by
    intro p q hpq
    have hx : p.1 ≤ q.1 := hpq.1
    have ht : p.2 ≤ q.2 := hpq.2
    dsimp
    split_ifs with hp hq hq
    · exact j.succAboveOrderEmb.monotone hx
    · exact (j.succAboveOrderEmb.monotone hx).trans (lowerFace_le hij q.1)
    · exact (hp (le_antisymm (hq ▸ ht) (Fin.zero_le _))).elim
    · exact i.succAboveOrderEmb.monotone hx

private def prismMap {m n : ℕ} (f : Fin (m + 1) × Fin 2 →o Fin (n + 1)) :
    (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app d := ↾fun s => objMk (f.comp ((asOrderHom s.1).prod (asOrderHom s.2)))
  naturality d e a := by
    apply ConcreteCategory.ext_apply
    intro s
    apply SSet.stdSimplex.objEquiv.injective
    ext x
    rfl

private lemma prismMap_ends {m : ℕ} (i j : Fin (m + 2)) (hij : i < j) :
    let h := prismMap.{u} (prismOrderMap i j hij)
    SSet.ι₀ ≫ h = SSet.stdSimplex.δ j ∧ SSet.ι₁ ≫ h = SSet.stdSimplex.δ i := by
  dsimp only
  constructor
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.ext_apply
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    ext r
    rfl
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.ext_apply
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    ext r
    rfl

private def prismVertex {m : ℕ} (x : Fin (m + 1)) (t : Fin 2) :
    (Δ[m] ⊗ Δ[1] : SSet.{u}).obj (op ⦋0⦌) :=
  ⟨objMk (OrderHom.const _ x), objMk (OrderHom.const _ t)⟩

-- Restriction along a vertex of the indexing simplex computes the corresponding output vertex.
private lemma prismApp_vertex {m n : ℕ} (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n])
    {d : SimplexCategoryᵒᵖ} (s : (Δ[m] ⊗ Δ[1] : SSet.{u}).obj d)
    (r : Fin (d.unop.len + 1)) :
    asOrderHom (h.app d s) r =
      asOrderHom (h.app _ (prismVertex (asOrderHom s.1 r) (asOrderHom s.2 r))) 0 := by
  have eq := NatTrans.naturality_apply h (SimplexCategory.const ⦋0⦌ d.unop r).op s
  exact (congrArg (fun z => asOrderHom z 0) eq).symm

private lemma prismVertex_zero {m : ℕ} {a : Fin (m + 2)}
    {h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1]} (h₀ : SSet.ι₀ ≫ h = SSet.stdSimplex.δ a)
    (x : Fin (m + 1)) :
    asOrderHom (h.app _ (prismVertex x 0)) 0 = a.succAbove x := by
  exact congrArg (fun f : (Δ[m] : SSet.{u}) ⟶ Δ[m + 1] =>
    asOrderHom (f.app (op ⦋0⦌) (objMk (OrderHom.const _ x))) 0) h₀

private lemma prismVertex_one {m : ℕ} {a : Fin (m + 2)}
    {h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1]} (h₁ : SSet.ι₁ ≫ h = SSet.stdSimplex.δ a)
    (x : Fin (m + 1)) :
    asOrderHom (h.app _ (prismVertex x 1)) 0 = a.succAbove x := by
  exact congrArg (fun f : (Δ[m] : SSet.{u}) ⟶ Δ[m + 1] =>
    asOrderHom (f.app (op ⦋0⦌) (objMk (OrderHom.const _ x))) 0) h₁

private lemma prism_ext {m : ℕ} {h g : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1]}
    {i j : Fin (m + 2)} (h₀ : SSet.ι₀ ≫ h = SSet.stdSimplex.δ j)
    (h₁ : SSet.ι₁ ≫ h = SSet.stdSimplex.δ i)
    (g₀ : SSet.ι₀ ≫ g = SSet.stdSimplex.δ j)
    (g₁ : SSet.ι₁ ≫ g = SSet.stdSimplex.δ i) : h = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.ext_apply
  intro s
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext r
  change asOrderHom (h.app d s) r = asOrderHom (g.app d s) r
  rw [prismApp_vertex h, prismApp_vertex g]
  have ht : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases ht (asOrderHom s.2 r) with ht | ht
  · rw [ht, prismVertex_zero h₀, prismVertex_zero g₀]
  · rw [ht, prismVertex_one h₁, prismVertex_one g₁]

-- The vertical edge over the vertex i would have decreasing endpoints.
private lemma no_forward_prism {m : ℕ} {i j : Fin (m + 2)} (hij : i < j)
    (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1])
    (h₀ : SSet.ι₀ ≫ h = SSet.stdSimplex.δ i)
    (h₁ : SSet.ι₁ ≫ h = SSet.stdSimplex.δ j) : False := by
  let a := i.castPred (Fin.ne_last_of_lt hij)
  have ha : a.castSucc = i := Fin.castSucc_castPred _ _
  let s : (Δ[m] ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌) :=
    ⟨objMk (OrderHom.const _ a), objMk OrderHom.id⟩
  have hle := (asOrderHom (h.app (op ⦋1⦌) s)).monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [prismApp_vertex h s 0, prismApp_vertex h s 1] at hle
  change asOrderHom (h.app _ (prismVertex a 0)) 0 ≤
    asOrderHom (h.app _ (prismVertex a 1)) 0 at hle
  rw [prismVertex_zero h₀, prismVertex_one h₁,
    Fin.succAbove_of_le_castSucc _ _ ha.ge,
    Fin.succAbove_of_castSucc_lt _ _ (ha ▸ hij)] at hle
  exact (Fin.castSucc_lt_succ (i := a)).not_ge hle

-- The section follows the lower level up to the cut and then follows the upper level.
private def prismSection {m : ℕ} (a : Fin (m + 1)) :
    Fin (m + 2) →o Fin (m + 1) × Fin 2 :=
  (Fin.predAboveOrderHom a).prod
    { toFun := fun y => if y ≤ a.castSucc then 0 else 1
      monotone' := by
        intro x y hxy
        dsimp
        split_ifs with hx hy hy
        · exact le_rfl
        · decide
        · exact (hx (hxy.trans hy)).elim
        · exact le_rfl }

private lemma prismOrderMap_section {m : ℕ} (a : Fin (m + 1)) {i j : Fin (m + 2)}
    (hi : a.castSucc = i) (hij : i < j) (y : Fin (m + 2)) :
    prismOrderMap i j hij (prismSection a y) = y := by
  change (if (if y ≤ a.castSucc then (0 : Fin 2) else 1) = 0
    then j.succAbove (a.predAbove y) else i.succAbove (a.predAbove y)) = y
  by_cases hy : y ≤ a.castSucc
  · have hyj : y < j := hy.trans_lt (hi ▸ hij)
    rw [if_pos hy, if_pos rfl, Fin.predAbove_of_le_castSucc _ _ hy]
    exact Fin.succAbove_castPred_of_lt j y hyj
  · have hyi : i < y := hi ▸ lt_of_not_ge hy
    rw [if_neg hy, if_neg (by decide : (1 : Fin 2) ≠ 0),
      Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hy)]
    exact Fin.succAbove_pred_of_lt i y hyi

private lemma prismMap_surjective {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) (k : ℕ) :
    Function.Surjective ((prismMap.{u} (prismOrderMap i j hij)).app (op ⦋k⦌)) := by
  intro s
  let a := i.castPred (Fin.ne_last_of_lt hij)
  let lift := (prismSection a).comp (asOrderHom s)
  refine ⟨⟨objMk (OrderHom.fst.comp lift), objMk (OrderHom.snd.comp lift)⟩, ?_⟩
  apply SSet.stdSimplex.ext
  intro r
  exact prismOrderMap_section a (Fin.castSucc_castPred _ _) hij (s r)

theorem OMA.solution : type_of% @OMA.S_mo_290942.main := by
  intro m i j hij
  let g := prismMap (prismOrderMap i j hij)
  have hg := prismMap_ends i j hij
  refine ⟨?_, ⟨g, hg, ?_⟩, ?_⟩
  · rintro ⟨h, h₀, h₁⟩
    exact no_forward_prism hij h h₀ h₁
  · intro h hh
    exact prism_ext hh.1 hh.2 hg.1 hg.2
  · intro h h₀ h₁ k
    have eq : h = g := prism_ext h₀ h₁ hg.1 hg.2
    rw [eq]
    exact prismMap_surjective hij k
