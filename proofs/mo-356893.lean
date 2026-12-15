import OMAStatements.S_mo_356893
import Mathlib

open OMA.S_mo_356893
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
universe u

noncomputable section

namespace OMA_Helpers

abbrev R := ULift.{u} ℤ

abbrev pts (d : SimplexCategoryᵒᵖ) := Fin (d.unop.len + 1)

-- A simplex records additive increments between every pair of vertices.
def cycles (d : SimplexCategoryᵒᵖ) : AddSubgroup (pts d → pts d → R.{u}) where
  carrier := {x | ∀ a b c, x a b + x b c = x a c}
  zero_mem' := by intro a b c; exact zero_add _
  add_mem' := by
    intro x y hx hy a b c
    change x a b + y a b + (x b c + y b c) = x a c + y a c
    rw [add_add_add_comm, hx a b c, hy a b c]
  neg_mem' := by
    intro x hx a b c
    change -x a b + -x b c = -x a c
    rw [← neg_add, hx a b c]

def pull {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) : cycles.{u} d →+ cycles.{u} e where
  toFun x := ⟨fun a b => x.val (f.unop.toOrderHom a) (f.unop.toOrderHom b),
    fun _ _ _ => x.property _ _ _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev Vec (n : ℕ) (d : SimplexCategoryᵒᵖ) := Fin n → cycles.{u} d

def X (n : ℕ) : SSet.{u} where
  obj d := Vec n d
  map f := ↾fun x i => pull f (x i)
  map_id _ := rfl
  map_comp _ _ := rfl

def v {n : ℕ} {d} (x : (X.{u} n).obj d) : Vec n d := x

-- Move the closest selected vertex one step toward i, outside the selected set.
lemma collapse {m : ℕ} (i : Fin (m + 1)) (s : Finset (Fin (m + 1)))
    (hi : i ∉ s) (hs : s.Nonempty) :
    ∃ j ∈ s, ∃ p : Fin (m + 1) →o Fin (m + 1),
      (∀ a, p a ≠ j) ∧ (∀ a, a ≠ j → p a = a) ∧
      ∀ k ∈ s, ∀ a, p a = k → a = k := by
  let dist := fun a : Fin (m + 1) => (a.val - i.val) + (i.val - a.val)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s dist hs
  have hji : j ≠ i := by rintro rfl; contradiction
  obtain ⟨b,hb,hb'⟩ : ∃ b : Fin (m + 1), dist b < dist j ∧
      (b.val + 1 = j.val ∨ j.val + 1 = b.val) := by
    by_cases h : j < i
    · exact ⟨⟨j.val + 1, by omega⟩, by dsimp [dist]; omega, Or.inr rfl⟩
    · exact ⟨⟨j.val - 1, by omega⟩, by dsimp [dist]; omega, Or.inl (by simp; omega)⟩
  have hbs : b ∉ s := fun h => (not_le_of_gt hb) (hmin b h)
  let p : Fin (m + 1) →o Fin (m + 1) :=
    ⟨fun a => if a = j then b else a, by
      intro a c h
      dsimp
      split_ifs <;> omega⟩
  refine ⟨j,hj,p,?_,?_,?_⟩
  · intro a
    change (if a = j then b else a) ≠ j
    split <;> omega
  · intro a ha
    exact if_neg ha
  · intro k hk a ha
    change (if a = j then b else a) = k at ha
    split at ha
    · subst k
      contradiction
    · exact ha

def retractFace {m : ℕ} {i j : Fin (m + 1)} (hji : j ≠ i)
    (p : Fin (m + 1) →o Fin (m + 1)) (hp : ∀ a, p a ≠ j) :
    Δ[m] ⟶ (Λ[m,i] : SSet.{u}) where
  app d := ↾fun x => ⟨(SSet.stdSimplex.map (SimplexCategory.mkHom p)).app d x, by
    apply (mem_horn_iff_notMem_range _ i).mpr
    refine ⟨j,hji,?_⟩
    rintro ⟨a,ha⟩
    exact hp (stdSimplex.asOrderHom x a) ha⟩
  naturality := by intros; rfl

def adjust {Y : SSet.{u}} {n : ℕ} (a b c : Y ⟶ X n) : Y ⟶ X n where
  app d := ↾fun x => v (a.app d x) + (v (b.app d x) - v (c.app d x))
  naturality := by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro x
    change v (a.app e (Y.map f x)) + (v (b.app e (Y.map f x)) - v (c.app e (Y.map f x))) = _
    rw [a.naturality_apply, b.naturality_apply, c.naturality_apply]
    rfl

-- Extend one face at a time by adding the discrepancy pulled back along its retraction.
lemma fill {n m : ℕ} (i : Fin (m + 1)) (h : (Λ[m,i] : SSet.{u}) ⟶ X n)
    (s : Finset (Fin (m + 1))) (hi : i ∉ s) :
    ∃ g : Δ[m] ⟶ X.{u} n, ∀ d (x : (Λ[m,i] : SSet.{u}).obj d),
      ∀ j ∈ s, j ∉ Set.range (stdSimplex.asOrderHom x.val) →
        g.app d x.val = h.app d x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j,hj,p,hp,hfix,hkeep⟩ := collapse i s hi hs
      let r := retractFace (show j ≠ i by rintro rfl; contradiction) p hp
      let l := (horn.{u} m i).ι
      obtain ⟨g,hg⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
        (fun hx => hi (Finset.mem_of_mem_erase hx))
      refine ⟨adjust g (r ≫ h) (r ≫ l ≫ g), ?_⟩
      intro d x k hk hx
      let y := r.app d x.val
      change v (g.app d x.val) + (v (h.app d y) - v (g.app d y.val)) = v (h.app d x)
      by_cases hkj : k = j
      · subst k
        have hy : y = x := by
          apply Subtype.ext
          apply stdSimplex.objEquiv.injective
          ext a : 3
          exact hfix (stdSimplex.asOrderHom x.val a) (fun ha => hx ⟨a,ha⟩)
        rw [hy]
        abel
      · have hk' := Finset.mem_erase.mpr ⟨hkj,hk⟩
        have hy : k ∉ Set.range (stdSimplex.asOrderHom y.val) := by
          rintro ⟨a,ha⟩
          exact hx ⟨a,hkeep k hk _ ha⟩
        rw [hg d x k hk' hx, hg d y k hk' hy, sub_self, add_zero]
    · refine ⟨{ app := fun d => ↾fun _ => (0 : Vec n d)
                naturality := by intros; rfl }, ?_⟩
      intro d x j hj
      exact (hs ⟨j,hj⟩).elim

lemma qc (n : ℕ) : Quasicategory (X.{u} n) where
  hornFilling' {m i} h _ _ := by
    obtain ⟨g,hg⟩ := fill i h (Finset.univ.erase i) (by simp)
    refine ⟨g, ?_⟩
    ext d x
    obtain ⟨j,hj,hx⟩ := (mem_horn_iff_notMem_range _ i).mp x.property
    exact (hg d x j (by simp [hj]) hx).symm

-- Pointed maps sum the coordinates over each nonbasepoint fiber.
open Classical in
def push {m n : Γ.{u}} (f : m ⟶ n) {d} (x : Vec.{u} m.down d) : Vec n.down d :=
  fun j => ∑ i, if f.hom.toFun (some i) = some j then x i else 0

def W : Γ.{u} ⥤ SSet.{u} where
  obj n := X n.down
  map f := { app := fun _ => ↾fun x => push f (v x)
             naturality := by
               intro d e g
               apply ConcreteCategory.hom_ext
               intro x
               funext j
               change push f (fun i => pull g (v x i)) j = pull g (push f (v x) j)
               simp [push, map_sum, apply_ite (pull g)] }
  map_id m := by
    ext d x
    funext j
    change (∑ i, if some i = some j then v x i else 0) = v x j
    simp
  map_comp {m n l} f g := by
    ext d x
    funext j
    change (∑ i, if g.hom.toFun (f.hom.toFun (some i)) = some j then v x i else 0) =
      push g (push f (v x)) j
    unfold push
    have hh (P : Prop) [Decidable P] (z : Fin m.down → cycles.{u} d) :
        (if P then ∑ i, z i else 0) = ∑ i, if P then z i else 0 := by split <;> simp_all
    simp only [hh]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    cases h : f.hom.toFun (some i) with
    | none =>
      have hg : g.hom.toFun none = none := g.hom.map_point
      simp [hg]
    | some k =>
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

def back (n : ℕ) : (∏ᶜ fun _ : Fin n => X.{u} 1) ⟶ X.{u} n where
  app d := ↾fun x i => v ((Pi.π (fun _ : Fin n => X.{u} 1) i).app d x) 0
  naturality := by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro x
    funext j
    exact congrArg (fun y => v y 0) ((Pi.π (fun _ : Fin n => X.{u} 1) j).naturality_apply f x)

lemma projection (n : ℕ) (i : Fin n) (d) (x : (X.{u} n).obj d) (k : Fin 1) :
    v ((W.map (proj n i)).app d x) k = v x i := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  change push (proj n i) (v x) (0 : Fin 1) = _
  change (∑ j : Fin n, if (if some j = some i then some (0 : Fin 1) else none) = some 0 then v x j else 0) = _
  erw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma reflSame {Y : SSet.{u}} : same (𝟙 Y) (𝟙 Y) := ⟨fst _ _, rfl, rfl⟩

lemma symmW : symmetricMonoidal W.{u} := by
  refine ⟨fun n => qc n.down, fun n => ?_⟩
  let s := Pi.lift (fun i : Fin n => W.{u}.map (proj n i))
  have hs (i : Fin n) : s ≫ Pi.π (fun _ : Fin n => X.{u} 1) i = W.map (proj n i) :=
    Pi.lift_π (fun i : Fin n => W.{u}.map (proj n i)) i
  refine ⟨back n, ?_, ?_⟩
  · have eq : s ≫ back n = 𝟙 _ := by
      ext d x
      funext i
      change v ((s ≫ Pi.π (fun _ : Fin n => X.{u} 1) i).app d x) 0 = v x i
      erw [hs]
      exact projection _ _ _ _ _
    erw [eq]
    exact reflSame
  · have eq : back n ≫ s = 𝟙 _ := by
      apply Pi.hom_ext
      intro i
      erw [Category.assoc, hs, Category.id_comp]
      ext d x
      funext k
      change Fin 1 at k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      exact projection n i d ((back n).app d x) 0
    erw [eq]
    exact reflSame

def z {Y : SSet.{u}} (n : ℕ) : Y ⟶ X.{u} n where
  app d := ↾fun _ => (0 : Vec n d)
  naturality := by intros; rfl

def A (Y : SSet.{u}) : Family W Y := fun n => z n.down

lemma alg (Y : SSet.{u}) : algebras W (A Y) := by
  constructor
  · intro m n f
    ext d x
    funext j
    change push f (0 : Vec m.down d) j = 0
    simp [push]
  · intro m n f _ _
    exact ⟨z n.down, rfl⟩

abbrev K : SSet.{u} := Δ[1] ⊗ Δ[1]
abbrev J : K.{u}.Subcomplex := (Δ[1].skeleton 0).unionProd (∂Δ[1])

def path : K.{u} ⟶ X.{u} 1 where
  app d := ↾fun x _ => ⟨fun a b =>
    (↑(stdSimplex.asOrderHom x.2 b).val : R) - ↑(stdSimplex.asOrderHom x.2 a).val,
    by intro a b c; dsimp; abel⟩
  naturality := by intros; rfl

-- Mathlib indexes the skeleton strictly, so skeleton 0 is empty.
lemma bd : J.{u}.ι ≫ path = underlying W (A J) := by
  ext d x
  funext i
  apply Subtype.ext
  funext a b
  have hx := (Subcomplex.mem_unionProd_iff _ _ _).mp x.property
  rw [SSet.skeleton_zero] at hx
  rcases hx with hx | hx
  swap
  · exact False.elim hx
  obtain ⟨j,hj⟩ := (mem_boundary_iff_notMem_range _).mp hx
  let t := stdSimplex.asOrderHom x.val.2
  have ha : t a ≠ j := fun e => hj ⟨a,e⟩
  have hb : t b ≠ j := fun e => hj ⟨b,e⟩
  have he : t a = t b := by omega
  change (↑(t b).val : R) - ↑(t a).val = 0
  rw [he, sub_self]

def val (x : X.{u} 1 _⦋1⦌) : R.{u} := (v x 0).val 0 1

lemma triangle {Y : SSet.{u}} (g : Y ⟶ X 1) (x : Y _⦋2⦌) :
    val (g.app _ (Y.δ 2 x)) + val (g.app _ (Y.δ 0 x)) = val (g.app _ (Y.δ 1 x)) := by
  unfold SimplicialObject.δ
  rw [g.naturality_apply, g.naturality_apply, g.naturality_apply]
  exact (v (g.app _ x) 0).property 0 1 2

-- The two triangles in a square give the same increment along the diagonal.
lemma square {Y Z : SSet.{u}} (g : Y ⊗ Z ⟶ X 1) (x : Y _⦋1⦌) (y : Z _⦋1⦌)
    (h₀ : val (g.app _ (Y.σ 0 (Y.δ 1 x), y)) = 0)
    (h₁ : val (g.app _ (Y.σ 0 (Y.δ 0 x), y)) = 0) :
    val (g.app _ (x, Z.σ 0 (Z.δ 1 y))) = val (g.app _ (x, Z.σ 0 (Z.δ 0 y))) := by
  have a := triangle g (Y.σ 1 x, Z.σ 0 y)
  have b := triangle g (Y.σ 0 x, Z.σ 1 y)
  have pair (i : Fin 3) (p : Y _⦋2⦌) (q : Z _⦋2⦌) :
      (Y ⊗ Z).δ i (p,q) = (Y.δ i p,Z.δ i q) := rfl
  have eq0 (T : SSet.{u}) (t : T _⦋1⦌) : T.δ 0 (T.σ 0 t) = t :=
    ConcreteCategory.congr_hom (T.δ_comp_σ_self (i := (0 : Fin 2))) t
  have eq1 (T : SSet.{u}) (t : T _⦋1⦌) : T.δ 1 (T.σ 0 t) = t :=
    ConcreteCategory.congr_hom (T.δ_comp_σ_succ (i := (0 : Fin 2))) t
  have eq2 (T : SSet.{u}) (t : T _⦋1⦌) : T.δ 2 (T.σ 0 t) = T.σ 0 (T.δ 1 t) :=
    ConcreteCategory.congr_hom (T.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide)) t
  have eq3 (T : SSet.{u}) (t : T _⦋1⦌) : T.δ 0 (T.σ 1 t) = T.σ 0 (T.δ 0 t) :=
    ConcreteCategory.congr_hom (T.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := 0) (by decide)) t
  have eq4 (T : SSet.{u}) (t : T _⦋1⦌) : T.δ 1 (T.σ 1 t) = t :=
    ConcreteCategory.congr_hom (T.δ_comp_σ_self (i := (1 : Fin 2))) t
  have eq5 (T : SSet.{u}) (t : T _⦋1⦌) : T.δ 2 (T.σ 1 t) = t :=
    ConcreteCategory.congr_hom (T.δ_comp_σ_succ (i := (1 : Fin 2))) t
  simp only [pair, eq0, eq1, eq2, eq3, eq4, eq5, h₀, h₁, add_zero, zero_add] at a b
  exact a.trans b.symm

lemma atEdge {Y : SSet.{u}} {f g : Y ⟶ X 1} (h : f = g) (x : Y _⦋1⦌) :
    val (f.app _ x) = val (g.app _ x) := by rw [h]

def t : Δ[1] _⦋1⦌ := stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)
def diag : K.{u} _⦋1⦌ := (t,t)

lemma side (i : Fin 2) : K.{u}.σ 0 (K.δ i diag) ∈ J.obj (op ⦋1⦌) := by
  apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
  left
  apply (mem_boundary_iff_notMem_range _).mpr
  refine ⟨i, ?_⟩
  rintro ⟨a,ha⟩
  fin_cases i <;> fin_cases a <;> exact absurd ha (by decide)

lemma invariant {Y : SSet.{u}} (g : K ⊗ Y ⟶ X 1)
    (hg : (J.ι ⊗ₘ 𝟙 Y) ≫ g = z 1) (y : Y _⦋1⦌) :
    val (g.app _ (diag, Y.σ 0 (Y.δ 1 y))) = val (g.app _ (diag, Y.σ 0 (Y.δ 0 y))) := by
  have h (i : Fin 2) : val (g.app _ (K.σ 0 (K.δ i diag), y)) = 0 := by
    let x : J.toSSet _⦋1⦌ := ⟨_, side i⟩
    exact atEdge hg (x,y)
  exact square g diag y (h 1) (h 0)

def unitMap : ar.{u} 0 ⟶ ar 1 := InducedCategory.homMk ⟨fun _ => none, rfl⟩

-- The arrow out of ar 0 identifies the diagonal increment with an empty sum.
lemma alg_zero (B : Family W.{u} K) (h : algebras W B)
    (hb : ∀ n, (J.ι ⊗ₘ 𝟙 _) ≫ B n = A J n) :
    val ((underlying W B).app _ diag) = 0 := by
  let e : Over.mk unitMap.{u} ⟶ Over.mk (𝟙 (ar 1)) := Over.homMk unitMap
  have q := invariant (B (ar 1)) (hb (ar 1)) (nerve.edgeMk e).edge
  let x : nerve (Over (ar.{u} 0)) _⦋1⦌ := (nerve (Over (ar 0))).σ 0 (nerveEquiv.symm (Over.mk (𝟙 (ar 0))))
  have r := atEdge (h.1 _ _ unitMap) (diag,x)
  rw [(nerve.edgeMk e).src_eq, (nerve.edgeMk e).tgt_eq] at q
  have hc : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ (0 : Fin 1) := by
    ext a : 3
    exact @Subsingleton.elim (Fin 1) _ _ _
  unfold underlying SSet.const
  change val ((B (ar 1)).app _ (diag, (nerve (Over (ar 1))).map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveEquiv.symm (Over.mk (𝟙 (ar 1)))))) = 0
  rw [hc]
  refine Eq.trans q.symm ?_
  have hn : (nerveMap (Over.map unitMap.{u})).app _ x =
      (nerve (Over (ar 1))).σ 0 (nerveEquiv.symm (Over.mk unitMap)) := by
    unfold x SimplicialObject.σ
    erw [NatTrans.naturality_apply]
  change _ = val ((B (ar 1)).app _ (diag, (nerveMap (Over.map unitMap)).app _ x)) at r
  rw [hn] at r
  refine Eq.trans r.symm ?_
  change (push unitMap (v ((B (ar 0)).app _ (diag,x))) (0 : Fin 1)).val 0 1 = 0
  unfold push
  have : IsEmpty (Fin (ar.{u} 0).down) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Finset.sum_of_isEmpty]
  rfl

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_356893.main := by
  intro h
  obtain ⟨B,hB,hb,H,h₀,h₁,hj⟩ :=
    h W symmW Δ[1] (A J) (alg J) path bd
  have inv := invariant H hj t
  have e₀ := atEdge h₀ diag
  have e₁ := atEdge h₁ diag
  have ha : Δ[1].σ 0 (Δ[1].δ 1 t) = (ι₀.app _ diag).2 := by
    apply stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  have hb' : Δ[1].σ 0 (Δ[1].δ 0 t) = (ι₁.app _ diag).2 := by
    apply stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  erw [ha, hb'] at inv
  have eq : val (path.app _ diag) = 0 :=
    e₀.symm.trans (inv.trans (e₁.trans (alg_zero B hB hb)))
  change (↑(1 : ℕ) : R) - ↑(0 : ℕ) = 0 at eq
  simp at eq
