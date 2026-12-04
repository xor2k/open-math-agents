import OMAStatements.S_mo_181188

open OMA.S_mo_181188
open CategoryTheory

def ray181188 : SSet.{0} where
  obj k := { a : Fin (k.unop.len + 1) → ℕ // ∀ i j, a i ≤ a j + 1 }
  map f := TypeCat.ofHom (fun a =>
    ⟨fun i => a.val (f.unop.toOrderHom i), fun i j => a.property _ _⟩)
  map_id k := by ext a i; rfl
  map_comp f g := by ext a i; rfl

def vertex181188 (n : ℕ) : ray181188.obj (Opposite.op (SimplexCategory.mk 0)) :=
  ⟨fun _ => n, fun _ _ => Nat.le_succ n⟩

def value181188 (v : ray181188.obj (Opposite.op (SimplexCategory.mk 0))) : ℕ :=
  v.val 0

lemma step181188 (n : ℕ) : Edge ray181188 (vertex181188 n) (vertex181188 (n+1)) := by
  let e : ray181188.obj (Opposite.op (SimplexCategory.mk 1)) :=
    ⟨fun i => n + i.val, by
      intro i j
      have hi := i.isLt
      change i.val < 2 at hi
      change n + i.val ≤ n + j.val + 1
      omega⟩
  refine ⟨e, ?_, ?_⟩ <;>
    apply Subtype.ext <;> funext i <;>
    have hi : i = 0 := @Subsingleton.elim (Fin 1) inferInstance i 0 <;>
    subst i <;> rfl

lemma bound181188 {a b : ray181188.obj (Opposite.op (SimplexCategory.mk 0))}
    (h : Edge ray181188 a b) :
    value181188 a ≤ value181188 b + 1 ∧ value181188 b ≤ value181188 a + 1 := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨e.property 0 1, e.property 1 0⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := by
  intro h
  let X : ℕ → SSet.{0} := fun _ => ray181188
  let a : (degreewiseProduct X).obj (Opposite.op (SimplexCategory.mk 0)) :=
    fun _ => vertex181188 0
  let b : (degreewiseProduct X).obj (Opposite.op (SimplexCategory.mk 0)) :=
    fun n => vertex181188 n
  have hc : ∀ n, ConnectedByEdges (X n) (a n) (b n) := by
    intro n
    change Relation.EqvGen (Edge ray181188) (vertex181188 0) (vertex181188 n)
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (step181188 n))
  have hb : ∀ {p q : (degreewiseProduct X).obj (Opposite.op (SimplexCategory.mk 0))},
      ConnectedByEdges (degreewiseProduct X) p q →
      ∃ k : ℕ, ∀ n, value181188 (p n) ≤ value181188 (q n) + k ∧
        value181188 (q n) ≤ value181188 (p n) + k := by
    intro p q hpq
    induction hpq with
    | rel p q hpq =>
      refine ⟨1, fun n => bound181188 ?_⟩
      obtain ⟨e, he₁, he₂⟩ := hpq
      exact ⟨e n, congrFun he₁ n, congrFun he₂ n⟩
    | refl p =>
      exact ⟨0, by simp⟩
    | symm p q hpq ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k, fun n => (hk n).symm⟩
    | trans p q r hpq hqr ih₁ ih₂ =>
      obtain ⟨k, hk⟩ := ih₁
      obtain ⟨l, hl⟩ := ih₂
      refine ⟨k+l, fun n => ?_⟩
      obtain ⟨h₁, h₂⟩ := hk n
      obtain ⟨h₃, h₄⟩ := hl n
      exact ⟨by omega, by omega⟩
  obtain ⟨k, hk⟩ := hb (h X a b hc)
  have hk' := (hk (k+1)).2
  change k+1 ≤ 0+k at hk'
  omega
