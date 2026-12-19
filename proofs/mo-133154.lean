import OMAStatements.S_mo_133154

namespace OMA.S_mo_133154.Proof

open OMA.S_mo_133154

noncomputable def p0 : Simplex 0 := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩

def constChain {I : Type} [Preorder I] (i : I) : Chain i 0 :=
  ⟨OrderHom.const _ i, fun _ => le_rfl⟩

def edgeChain {I : Type} [Preorder I] {i j : I} (h : j ≤ i) : Chain i 1 :=
  ⟨⟨fun v => if v = 0 then j else i, by
    intro a b hab
    show (if a = 0 then j else i) ≤ (if b = 0 then j else i)
    split_ifs with ha hb hb
    · exact le_rfl
    · exact h
    · subst hb; exact absurd (le_antisymm hab (Fin.zero_le _)) ha
    · exact le_rfl⟩, fun v => by
      show (if v = 0 then j else i) ≤ i
      split_ifs
      · exact h
      · exact le_rfl⟩

theorem preconn (n : ℕ) : PreconnectedSpace (Simplex n) :=
  isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ _).isPreconnected

def LC {I : Type} [Preorder I] (D : Diagram I) : Prop :=
  ∀ (i : I) (n : ℕ) (g : C(Simplex n, D.obj i)) (t t' : Simplex n), g t = g t'

theorem A1 {I : Type} [Preorder I] {D : Diagram I} (hC : LC D) (f : Holim D) (i : I)
    (d : Chain i 0) : f.1 i 0 d p0 = f.1 i 0 (constChain i) p0 := by
  let e := edgeChain (d.2 0)
  have h1 : e.pull (OrderHom.const (Fin 1) (0 : Fin 2)) = d := by
    apply Subtype.ext; apply OrderHom.ext; funext v
    fin_cases v; simp [e, Chain.pull, edgeChain]
  have h2 : e.pull (OrderHom.const (Fin 1) (1 : Fin 2)) = constChain i := by
    apply Subtype.ext; apply OrderHom.ext; funext v
    fin_cases v; simp [e, Chain.pull, edgeChain, constChain]
  calc f.1 i 0 d p0 = f.1 i 0 (e.pull (OrderHom.const (Fin 1) (0 : Fin 2))) p0 := by rw [h1]
    _ = f.1 i 1 e (stdSimplex.map (OrderHom.const (Fin 1) (0 : Fin 2)) p0) := f.2.1 i 0 1 e _ p0
    _ = f.1 i 1 e (stdSimplex.map (OrderHom.const (Fin 1) (1 : Fin 2)) p0) := hC _ _ _ _ _
    _ = f.1 i 0 (e.pull (OrderHom.const (Fin 1) (1 : Fin 2))) p0 := (f.2.1 i 0 1 e _ p0).symm
    _ = f.1 i 0 (constChain i) p0 := by rw [h2]

theorem A2 {I : Type} [Preorder I] {D : Diagram I} (hC : LC D) (f : Holim D) (i : I)
    (n : ℕ) (c : Chain i n) (t : Simplex n) : f.1 i n c t = f.1 i 0 (constChain i) p0 := by
  calc f.1 i n c t = f.1 i n c (stdSimplex.map (OrderHom.const (Fin 1) (0 : Fin (n+1))) p0) :=
        hC _ _ _ _ _
    _ = f.1 i 0 (c.pull (OrderHom.const (Fin 1) (0 : Fin (n+1)))) p0 := (f.2.1 i 0 n c _ p0).symm
    _ = _ := A1 hC f i _

theorem A3 {I : Type} [Preorder I] {D : Diagram I} (hC : LC D) (f : Holim D) {i j : I}
    (h : i ≤ j) : D.map h (f.1 i 0 (constChain i) p0) = f.1 j 0 (constChain j) p0 := by
  rw [f.2.2 i j h 0 (constChain i) p0]; exact A1 hC f j _

theorem lcOpen (m n k : ℕ) : LC (openDiagram m n k) := by
  intro i d g t t'
  exact (preconn d).constant g.continuous

theorem lcTower (m n : ℕ) : LC (tower m n) := by
  intro k d g t t'
  apply Subtype.ext; funext s d' c; ext u
  rw [A2 (lcOpen m n k) (g t), A2 (lcOpen m n k) (g t')]
  have hc : Continuous (fun x : Simplex d => (g x).1 s 0 (constChain s) p0) :=
    (continuous_eval_const p0).comp ((continuous_apply _).comp
      ((continuous_apply _).comp ((continuous_apply s).comp
        (continuous_subtype_val.comp g.continuous))))
  have := (preconn d).constant hc (x := t) (y := t')
  rw [this]

theorem R {k l : ℕ} (h : k ≤ l) (X : Stage 2 2 l) (s : Opens 2 k) (x : Fin 2)
    (hx : x ∈ openSubset s) :
    ((stageRestrict h X).1 s 0 (constChain s) p0).1 ⟨x, hx⟩ =
      (X.1 (includeOpens h s) 0 (constChain _) p0).1 ⟨x, hx⟩ := by
  have := A1 (lcOpen 2 2 l) X (includeOpens h s) (includeChain h (constChain s))
  exact congrArg (fun E => E.1 ⟨x, hx⟩) this

theorem W {l : ℕ} (X : Stage 2 2 l) {s t : Opens 2 l} (h : s ≤ t) (x : Fin 2)
    (hx : x ∈ openSubset t) :
    (X.1 t 0 (constChain t) p0).1 ⟨x, hx⟩ = (X.1 s 0 (constChain s) p0).1 ⟨x, h hx⟩ := by
  have := A3 (lcOpen 2 2 l) X h
  exact (congrArg (fun E => E.1 ⟨x, hx⟩) this).symm

def full : Opens 2 2 := OrderDual.toDual ⟨Finset.univ, by simp⟩

theorem memFull (x : Fin 2) : x ∈ openSubset full := Finset.mem_univ x

noncomputable def invMap (F : TaylorLimit 2 2) : Emb (Fin 2) 2 :=
  ⟨fun x => ((F.1 (OrderDual.toDual 2) 0 (constChain _) p0).1 full 0 (constChain full) p0).1
      ⟨x, memFull x⟩, fun a b hab => by
        have := ((F.1 (OrderDual.toDual 2) 0 (constChain _) p0).1 full 0 (constChain full) p0).2 hab
        exact congrArg Subtype.val this⟩

theorem key (F : TaylorLimit 2 2) (k : ℕᵒᵈ) (s : Opens 2 (OrderDual.ofDual k)) (x : Fin 2)
    (hx : x ∈ openSubset s) :
    ((F.1 k 0 (constChain k) p0).1 s 0 (constChain s) p0).1 ⟨x, hx⟩ = (invMap F).1 x := by
  let L : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual k + 2)
  have hkL : L ≤ k := (show OrderDual.ofDual k ≤ OrderDual.ofDual k + 2 by omega)
  have h2L : L ≤ OrderDual.toDual 2 := (show 2 ≤ OrderDual.ofDual k + 2 by omega)
  have hs : includeOpens h2L full ≤ includeOpens hkL s :=
    show (s.1 : Finset (Fin 2)) ⊆ (Finset.univ : Finset (Fin 2)) from Finset.subset_univ _
  show _ = ((F.1 (OrderDual.toDual 2) 0 (constChain _) p0).1 full 0 (constChain full) p0).1
      ⟨x, memFull x⟩
  rw [← A3 (lcTower 2 2) F hkL, ← A3 (lcTower 2 2) F h2L]
  exact (R hkL _ s x hx).trans ((W _ hs x _).trans (R h2L _ full x (memFull x)).symm)

theorem contInv : Continuous invMap := by
  have h1 : Continuous (fun F : TaylorLimit 2 2 =>
      (F.1 (OrderDual.toDual 2) 0 (constChain _) p0 : Stage 2 2 2)) :=
    (continuous_eval_const p0).comp ((continuous_apply _).comp
      ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)))
  have h2 : Continuous (fun S : Stage 2 2 2 =>
      (S.1 full 0 (constChain full) p0 : Emb (OpenPoints full) 2)) :=
    (continuous_eval_const p0).comp ((continuous_apply _).comp
      ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)))
  apply Continuous.subtype_mk
  exact continuous_pi fun x => (continuous_apply _).comp (continuous_subtype_val.comp (h2.comp h1))

noncomputable def e : Emb (Fin 2) 2 ≃ₜ TaylorLimit 2 2 where
  toFun := comparison
  invFun := invMap
  left_inv f := rfl
  right_inv F := by
    apply Subtype.ext; funext k n c; apply ContinuousMap.ext; intro t
    rw [A2 (lcTower 2 2) F k n c t]
    show comparisonStage k (invMap F) = F.1 k 0 (constChain k) p0
    apply Subtype.ext; funext s d c'; apply ContinuousMap.ext; intro u
    rw [A2 (lcOpen 2 2 _) (F.1 k 0 (constChain k) p0) s d c' u]
    apply Subtype.ext; funext y
    exact (key F k s y.1 y.2).symm
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := contInv

end OMA.S_mo_133154.Proof

theorem OMA.solution : type_of% @OMA.S_mo_133154.main :=
  ⟨by norm_num, OMA.S_mo_133154.Proof.e, fun _ => rfl⟩
