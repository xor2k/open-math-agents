import OMAStatements.S_mo_185143

namespace OMA.P_mo_185143

open OMA.S_mo_185143

/-!
Countably branching trees present an extensional universe in which each atom has itself as
its sole member. Bisimulation preserves the atom labels. The model consists of objects with
a finite support such that each descendant is supported by adding one atom to that support.
-/

private inductive Tree where
  | atom (i : ℕ)
  | node (indices : Set ℕ) (children : indices → Tree)

namespace Tree

private def Mem (x : Tree) : Tree → Prop
  | .atom i => x = .atom i
  | .node _ f => ∃ j, f j = x

private def labels : Tree → Set ℕ
  | .atom i => {i}
  | .node _ f => ⋃ j, labels (f j)

private theorem label_iff {a : Tree} {i : ℕ} :
    i ∈ labels a ↔ ∃ x, Mem x a ∧ i ∈ labels x := by
  cases a with
  | atom j => simp [Mem]
  | node s f =>
    simp only [labels, Set.mem_iUnion, Mem]
    exact ⟨fun ⟨j, hj⟩ => ⟨f j, ⟨j, rfl⟩, hj⟩,
      fun ⟨_, ⟨j, rfl⟩, hj⟩ => ⟨j, hj⟩⟩

private def Bisim (R : Tree → Tree → Prop) : Prop :=
  ∀ ⦃a b⦄, R a b → labels a = labels b ∧
    (∀ x, Mem x a → ∃ y, Mem y b ∧ R x y) ∧
    (∀ y, Mem y b → ∃ x, Mem x a ∧ R x y)

private def Similar (a b : Tree) : Prop := ∃ R, Bisim R ∧ R a b

private theorem similar_refl (a : Tree) : Similar a a := by
  refine ⟨Eq, ?_, rfl⟩
  rintro a b rfl
  exact ⟨rfl, fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩⟩

private theorem similar_symm {a b : Tree} (h : Similar a b) : Similar b a := by
  obtain ⟨R, hR, hab⟩ := h
  refine ⟨fun x y => R y x, ?_, hab⟩
  intro x y hxy
  obtain ⟨hl, h₁, h₂⟩ := hR hxy
  exact ⟨hl.symm, h₂, h₁⟩

private theorem similar_trans {a b c : Tree} (hab : Similar a b) (hbc : Similar b c) :
    Similar a c := by
  obtain ⟨R, hR, hab⟩ := hab
  obtain ⟨S, hS, hbc⟩ := hbc
  refine ⟨fun x z => ∃ y, R x y ∧ S y z, ?_, ⟨b, hab, hbc⟩⟩
  rintro x z ⟨y, hxy, hyz⟩
  obtain ⟨h₁, hxy₁, hxy₂⟩ := hR hxy
  obtain ⟨h₂, hyz₁, hyz₂⟩ := hS hyz
  refine ⟨h₁.trans h₂, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, huv⟩ := hxy₁ u hu
    obtain ⟨w, hw, hvw⟩ := hyz₁ v hv
    exact ⟨w, hw, v, huv, hvw⟩
  · intro w hw
    obtain ⟨v, hv, hvw⟩ := hyz₂ w hw
    obtain ⟨u, hu, huv⟩ := hxy₂ v hv
    exact ⟨u, hu, v, huv, hvw⟩

private theorem similar_step : Bisim Similar := by
  intro a b h
  obtain ⟨R, hR, hab⟩ := h
  obtain ⟨hl, h₁, h₂⟩ := hR hab
  refine ⟨hl, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h₁ x hx
    exact ⟨y, hy, R, hR, hxy⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := h₂ y hy
    exact ⟨x, hx, R, hR, hxy⟩

private theorem similar_of_children {a b : Tree}
    (h₁ : ∀ x, Mem x a → ∃ y, Mem y b ∧ Similar x y)
    (h₂ : ∀ y, Mem y b → ∃ x, Mem x a ∧ Similar x y) : Similar a b := by
  refine ⟨fun x y => Similar x y ∨ (x = a ∧ y = b), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (h | ⟨rfl, rfl⟩)
  · obtain ⟨hl, h₁', h₂'⟩ := similar_step h
    refine ⟨hl, ?_, ?_⟩
    · intro u hu
      obtain ⟨v, hv, huv⟩ := h₁' u hu
      exact ⟨v, hv, Or.inl huv⟩
    · intro v hv
      obtain ⟨u, hu, huv⟩ := h₂' v hv
      exact ⟨u, hu, Or.inl huv⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext i
      rw [label_iff (a := x), label_iff (a := y)]
      constructor
      · rintro ⟨u, hu, hi⟩
        obtain ⟨v, hv, huv⟩ := h₁ u hu
        exact ⟨v, hv, (similar_step huv).1 ▸ hi⟩
      · rintro ⟨v, hv, hi⟩
        obtain ⟨u, hu, huv⟩ := h₂ v hv
        exact ⟨u, hu, (similar_step huv).1.symm ▸ hi⟩
    · intro u hu
      obtain ⟨v, hv, huv⟩ := h₁ u hu
      exact ⟨v, hv, Or.inl huv⟩
    · intro v hv
      obtain ⟨u, hu, huv⟩ := h₂ v hv
      exact ⟨u, hu, Or.inl huv⟩

private def setoid : Setoid Tree where
  r := Similar
  iseqv := ⟨similar_refl, similar_symm, similar_trans⟩

private def permute (p : Equiv.Perm ℕ) : Tree → Tree
  | .atom i => .atom (p i)
  | .node s f => .node s (fun j => permute p (f j))

private theorem permute_inv (p : Equiv.Perm ℕ) (a : Tree) :
    permute p.symm (permute p a) = a := by
  induction a with
  | atom i => simp [permute]
  | node s f ih => simp only [permute, ih]

private theorem permute_comp (p q : Equiv.Perm ℕ) (a : Tree) :
    permute q (permute p a) = permute (p.trans q) a := by
  induction a with
  | atom i => rfl
  | node s f ih => simp only [permute, ih]

private theorem mem_permute_iff (p : Equiv.Perm ℕ) (x a : Tree) :
    Mem x (permute p a) ↔ ∃ y, Mem y a ∧ permute p y = x := by
  cases a with
  | atom i =>
    simp only [permute, Mem]
    exact ⟨fun h => ⟨.atom i, rfl, h.symm⟩, fun ⟨_, rfl, h⟩ => h.symm⟩
  | node s f =>
    simp only [permute, Mem]
    exact ⟨fun ⟨j, hj⟩ => ⟨f j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ => ⟨j, hj⟩⟩

private theorem mem_permute (p : Equiv.Perm ℕ) (x a : Tree) :
    Mem (permute p x) (permute p a) ↔ Mem x a := by
  rw [mem_permute_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    have he := congrArg (permute p.symm) h
    rw [permute_inv, permute_inv] at he
    exact he ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

private theorem label_permute (p : Equiv.Perm ℕ) (i : ℕ) (a : Tree) :
    p i ∈ labels (permute p a) ↔ i ∈ labels a := by
  induction a with
  | atom j => simp [permute, labels]
  | node s f ih => simp only [permute, labels, Set.mem_iUnion, ih]

private theorem similar_permute (p : Equiv.Perm ℕ) {a b : Tree} (h : Similar a b) :
    Similar (permute p a) (permute p b) := by
  refine ⟨fun x y => ∃ u v, Similar u v ∧ permute p u = x ∧ permute p v = y,
    ?_, a, b, h, rfl, rfl⟩
  rintro x y ⟨u, v, huv, rfl, rfl⟩
  obtain ⟨hl, h₁, h₂⟩ := similar_step huv
  refine ⟨?_, ?_, ?_⟩
  · ext i
    obtain ⟨j, rfl⟩ := p.surjective i
    rw [label_permute, label_permute, hl]
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := (mem_permute_iff p x u).1 hx
    obtain ⟨z, hz, hwz⟩ := h₁ w hw
    exact ⟨permute p z, (mem_permute p z v).2 hz, w, z, hwz, rfl, rfl⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (mem_permute_iff p y v).1 hy
    obtain ⟨w, hw, hwz⟩ := h₂ z hz
    exact ⟨permute p w, (mem_permute p w u).2 hw, w, z, hwz, rfl, rfl⟩

end Tree

private abbrev World := Quotient Tree.setoid

namespace World

private def mk (a : Tree) : World := Quotient.mk _ a

private theorem mk_eq {a b : Tree} : mk a = mk b ↔ Tree.Similar a b :=
  Quotient.eq

private def Mem : World → World → Prop :=
  Quotient.lift₂ (fun x a => ∃ y, Tree.Mem y a ∧ Tree.Similar x y) (by
    intro x x' a a' hxx' haa'
    apply propext
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨y', hy', hyy'⟩ := (Tree.similar_step haa').2.1 y hy
      exact ⟨y', hy', Tree.similar_trans (Tree.similar_symm hxx') (Tree.similar_trans hxy hyy')⟩
    · rintro ⟨y', hy', hx'y'⟩
      obtain ⟨y, hy, hyy'⟩ := (Tree.similar_step haa').2.2 y' hy'
      exact ⟨y, hy, Tree.similar_trans hxx' (Tree.similar_trans hx'y' (Tree.similar_symm hyy'))⟩)

private theorem mem_mk (x : World) (a : Tree) :
    Mem x (mk a) ↔ ∃ y, Tree.Mem y a ∧ mk y = x := by
  refine Quotient.inductionOn x fun t => ?_
  change (∃ y, Tree.Mem y a ∧ Tree.Similar t y) ↔
    ∃ y, Tree.Mem y a ∧ mk y = mk t
  exact ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, (mk_eq.2 he).symm⟩,
    fun ⟨y, hy, he⟩ => ⟨y, hy, mk_eq.1 he.symm⟩⟩

private theorem ext {a b : World} (h : ∀ x, Mem x a ↔ Mem x b) : a = b := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      apply mk_eq.2
      apply Tree.similar_of_children
      · intro x hx
        obtain ⟨y, hy, he⟩ := (mem_mk (mk x) b).1
          ((h (mk x)).1 ((mem_mk (mk x) a).2 ⟨x, hx, rfl⟩))
        exact ⟨y, hy, mk_eq.1 he.symm⟩
      · intro y hy
        obtain ⟨x, hx, he⟩ := (mem_mk (mk y) a).1
          ((h (mk y)).2 ((mem_mk (mk y) b).2 ⟨y, hy, rfl⟩))
        exact ⟨x, hx, mk_eq.1 he⟩

private def permute (p : Equiv.Perm ℕ) : World ≃ World where
  toFun := Quotient.map (Tree.permute p) (fun _ _ h => Tree.similar_permute p h)
  invFun := Quotient.map (Tree.permute p.symm) (fun _ _ h => Tree.similar_permute p.symm h)
  left_inv := fun a => Quotient.inductionOn a fun t => congrArg mk (Tree.permute_inv p t)
  right_inv := fun a => Quotient.inductionOn a fun t => congrArg mk (Tree.permute_inv p.symm t)

private theorem permute_mk (p : Equiv.Perm ℕ) (a : Tree) :
    permute p (mk a) = mk (Tree.permute p a) := rfl

private theorem mem_permute (p : Equiv.Perm ℕ) (x a : World) :
    Mem (permute p x) (permute p a) ↔ Mem x a := by
  refine Quotient.inductionOn a fun t => ?_
  change Mem (permute p x) (permute p (mk t)) ↔ Mem x (mk t)
  rw [permute_mk, mem_mk, mem_mk]
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨v, hv, rfl⟩ := (Tree.mem_permute_iff p u t).1 hu
    exact ⟨v, hv, (permute p).injective ((permute_mk p v).trans he)⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Tree.permute p v, (Tree.mem_permute p v t).2 hv, (permute_mk p v).symm⟩

private theorem permute_inv (p : Equiv.Perm ℕ) (a : World) :
    permute p.symm (permute p a) = a := (permute p).left_inv a

private theorem permute_comp (p q : Equiv.Perm ℕ) (a : World) :
    permute q (permute p a) = permute (p.trans q) a :=
  Quotient.inductionOn a fun t => congrArg mk (Tree.permute_comp p q t)

private def atom (i : ℕ) : World := mk (.atom i)

private theorem atom_injective : Function.Injective atom := by
  intro i j h
  have he := (Tree.similar_step (mk_eq.1 h)).1
  change ({i} : Set ℕ) = {j} at he
  exact Set.singleton_injective he

private theorem permute_atom (p : Equiv.Perm ℕ) (i : ℕ) :
    permute p (atom i) = atom (p i) := rfl

private theorem mem_atom (x : World) (i : ℕ) : Mem x (atom i) ↔ x = atom i := by
  rw [atom, mem_mk]
  change (∃ y, y = Tree.atom i ∧ mk y = x) ↔ _
  simp [eq_comm]

private theorem members_countable (a : World) : {x | Mem x a}.Countable := by
  refine Quotient.inductionOn a fun t => ?_
  change {x | Mem x (mk t)}.Countable
  cases t with
  | atom i =>
    have he : {x | Mem x (atom i)} = {atom i} := Set.ext fun x => mem_atom x i
    change {x | Mem x (atom i)}.Countable
    rw [he]
    exact Set.countable_singleton _
  | node s f =>
    have he : {x | Mem x (mk (.node s f))} = Set.range (fun j => mk (f j)) := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_mk, Tree.Mem, Set.mem_range]
      exact ⟨fun ⟨_, ⟨j, rfl⟩, hx⟩ => ⟨j, hx⟩, fun ⟨j, hj⟩ => ⟨f j, ⟨j, rfl⟩, hj⟩⟩
    rw [he]
    exact Set.countable_range _

private theorem realize {s : Set World} (hs : s.Countable) :
    ∃ a : World, ∀ x, Mem x a ↔ x ∈ s := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.mp hs
  let e := Equiv.ofInjective f hf
  let g : Set.range f → Tree := fun i => Quotient.out ((e.symm i).val)
  have hg (i : Set.range f) : mk (g i) = (e.symm i).val := Quotient.out_eq _
  refine ⟨mk (.node (Set.range f) g), fun x => ?_⟩
  rw [mem_mk]
  simp only [Tree.Mem]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [hg]
    exact (e.symm j).property
  · intro hx
    refine ⟨g (e ⟨x, hx⟩), ⟨_, rfl⟩, ?_⟩
    rw [hg, Equiv.symm_apply_apply]

end World

private abbrev Descendant := Relation.TransGen (fun a b => World.Mem b a)

private theorem desc_head {a b c : World} (hab : World.Mem b a) (hbc : Descendant b c) :
    Descendant a c :=
  Relation.TransGen.head (r := fun a b => World.Mem b a) hab hbc

private theorem desc_permute (p : Equiv.Perm ℕ) {a b : World} (h : Descendant a b) :
    Descendant (World.permute p a) (World.permute p b) := by
  induction h with
  | single h => exact .single ((World.mem_permute p ..).2 h)
  | tail _ h ih => exact ih.tail ((World.mem_permute p ..).2 h)

private def Fixes (S : Finset ℕ) (p : Equiv.Perm ℕ) : Prop := ∀ i ∈ S, p i = i

private def Supports (S : Finset ℕ) (a : World) : Prop :=
  ∀ p : Equiv.Perm ℕ, Fixes S p → World.permute p a = a

private theorem Supports.mono {S T : Finset ℕ} {a : World} (h : Supports S a) (hst : S ⊆ T) :
    Supports T a := fun p hp => h p fun i hi => hp i (hst hi)

private theorem Supports.permute {S : Finset ℕ} {a : World} (h : Supports S a)
    (p : Equiv.Perm ℕ) : Supports (S.map p.toEmbedding) (World.permute p a) := by
  intro q hq
  let r := (p.trans q).trans p.symm
  have hr : Fixes S r := by
    intro i hi
    have he := hq (p i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    simp [r, he]
  calc
    World.permute q (World.permute p a) = World.permute p (World.permute r a) := by
      rw [World.permute_comp, World.permute_comp]
      apply congrArg (fun e : Equiv.Perm ℕ => World.permute e a)
      apply Equiv.ext
      intro i
      simp [r]
    _ = World.permute p a := congrArg _ (h r hr)

private theorem supports_of_members {S : Finset ℕ} {a : World}
    (h : ∀ p, Fixes S p → ∀ x, World.Mem (World.permute p x) a ↔ World.Mem x a) :
    Supports S a := by
  intro p hp
  apply World.ext
  intro x
  obtain ⟨y, rfl⟩ := (World.permute p).surjective x
  rw [World.mem_permute, h p hp]

private theorem supports_atom (i : ℕ) : Supports {i} (World.atom i) := by
  intro p hp
  rw [World.permute_atom, hp i (Finset.mem_singleton_self i)]

/-- Each object reached by a nonempty chain of memberships must be supported by
adjoining one atom to the support of the starting object. -/
private def Good (a : World) : Prop :=
  ∃ S : Finset ℕ, Supports S a ∧ ∀ x, Descendant a x → ∃ j, Supports (insert j S) x

private theorem Good.descendant {a b : World} (ha : Good a) (hb : Descendant a b) : Good b := by
  obtain ⟨S, _, hS⟩ := ha
  obtain ⟨j, hj⟩ := hS b hb
  refine ⟨insert j S, hj, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hS x (hb.trans hx)
  exact ⟨k, hk.mono (Finset.insert_subset_insert _ (Finset.subset_insert _ _))⟩

private theorem Good.permute {a : World} (ha : Good a) (p : Equiv.Perm ℕ) :
    Good (World.permute p a) := by
  obtain ⟨S, hS, h⟩ := ha
  refine ⟨S.map p.toEmbedding, hS.permute p, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := (World.permute p).surjective x
  have hy := desc_permute p.symm hx
  rw [World.permute_inv, World.permute_inv] at hy
  obtain ⟨j, hj⟩ := h y hy
  exact ⟨p j, by simpa only [Finset.map_insert, Equiv.toEmbedding_apply] using hj.permute p⟩

private theorem good_of_members {a : World} {S : Finset ℕ} (hS : Supports S a)
    (h : ∀ x, World.Mem x a → ∃ j, Supports (insert j S) x)
    (hd : ∀ x y, World.Mem x a → Descendant x y → ∃ j, Supports (insert j S) y) :
    Good a := by
  refine ⟨S, hS, fun y hy => ?_⟩
  induction hy using Relation.TransGen.head_induction_on with
  | single hy => exact h y hy
  | head hx hy _ => exact hd _ y hx hy

private abbrev Model := {a : World // Good a}

private def rel (x a : Model) : Prop := World.Mem x.val a.val

private theorem model_members {a b : Model}
    (h : ∀ x : Model, rel x a ↔ rel x b) : a = b := by
  apply Subtype.ext
  apply World.ext
  intro x
  constructor
  · intro hx
    let y : Model := ⟨x, a.property.descendant (.single hx)⟩
    exact (h y).1 hx
  · intro hx
    let y : Model := ⟨x, b.property.descendant (.single hx)⟩
    exact (h y).2 hx

private def modelPermute (p : Equiv.Perm ℕ) : Model ≃ Model where
  toFun a := ⟨World.permute p a.val, a.property.permute p⟩
  invFun a := ⟨World.permute p.symm a.val, a.property.permute p.symm⟩
  left_inv a := Subtype.ext (World.permute_inv p a.val)
  right_inv a := Subtype.ext (World.permute_inv p.symm a.val)

private theorem rel_permute (p : Equiv.Perm ℕ) (x a : Model) :
    rel (modelPermute p x) (modelPermute p a) ↔ rel x a := World.mem_permute p x.val a.val

private theorem holds_equiv {M : Type} {r : M → M → Prop} (e : M ≃ M)
    (he : ∀ x a, r (e x) (e a) ↔ r x a) {n : ℕ} (f : BoundedFormula n)
    (env : Fin n → M) : f.holds r (e ∘ env) ↔ f.holds r env := by
  induction f with
  | falsum => rfl
  | equal i j => exact e.injective.eq_iff
  | member i j => exact he (env i) (env j)
  | implies f g ihf ihg => simp only [BoundedFormula.holds, ihf, ihg]
  | boundedForall i f ih =>
    simp only [BoundedFormula.holds]
    constructor
    · intro h x hx
      have hh := h (e x) ((he x (env i)).2 hx)
      rw [← Fin.comp_cons] at hh
      exact (ih _).1 hh
    · intro h y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [← Fin.comp_cons]
      exact (ih _).2 (h x ((he x (env i)).1 hy))

private theorem Fixes.mono {S T : Finset ℕ} {p : Equiv.Perm ℕ} (h : Fixes T p) (hST : S ⊆ T) :
    Fixes S p := fun i hi => h i (hST hi)

private theorem Fixes.symm {S : Finset ℕ} {p : Equiv.Perm ℕ} (h : Fixes S p) : Fixes S p.symm := by
  intro i hi
  exact p.symm_apply_eq.mpr (h i hi).symm

private theorem Supports.mem_iff {S : Finset ℕ} {a : World} (ha : Supports S a)
    {p : Equiv.Perm ℕ} (hp : Fixes S p) (x : World) :
    World.Mem (World.permute p x) a ↔ World.Mem x a := by
  simpa only [ha p hp] using World.mem_permute p x a

private theorem Supports.model_fixed {S : Finset ℕ} {a : Model} (ha : Supports S a.val)
    {p : Equiv.Perm ℕ} (hp : Fixes S p) : modelPermute p a = a := Subtype.ext (ha p hp)

private theorem model_realize {s : Set World} {S : Finset ℕ} (hs : s.Countable)
    (hinv : ∀ p : Equiv.Perm ℕ, Fixes S p → ∀ x, World.permute p x ∈ s ↔ x ∈ s)
    (h : ∀ x ∈ s, ∃ j, Supports (insert j S) x)
    (hd : ∀ x ∈ s, ∀ y, Descendant x y → ∃ j, Supports (insert j S) y) :
    ∃ a : Model, ∀ x : Model, rel x a ↔ x.val ∈ s := by
  obtain ⟨a, ha⟩ := World.realize hs
  have hS : Supports S a := supports_of_members fun p hp x => by
    rw [ha, ha, hinv p hp]
  refine ⟨⟨a, good_of_members hS ?_ ?_⟩, fun x => ha x.val⟩
  · exact fun x hx => h x ((ha x).1 hx)
  · exact fun x y hx hy => hd x ((ha x).1 hx) y hy

private theorem model_empty : ∃ a : Model, ∀ x, ¬ rel x a := by
  obtain ⟨a, ha⟩ := model_realize (S := ∅) (s := ∅) Set.countable_empty
    (fun _ _ _ => Iff.rfl) (fun _ h => h.elim) (fun _ h => h.elim)
  exact ⟨a, fun x hx => (ha x).1 hx⟩

private theorem model_pairing (a b : Model) :
    ∃ c : Model, ∀ x, rel x c ↔ x = a ∨ x = b := by
  classical
  obtain ⟨Sa, ha, hda⟩ := a.property
  obtain ⟨Sb, hb, hdb⟩ := b.property
  let S := Sa ∪ Sb
  have hSa : Sa ⊆ S := Finset.subset_union_left
  have hSb : Sb ⊆ S := Finset.subset_union_right
  let s : Set World := {a.val, b.val}
  suffices ∃ c : Model, ∀ x : Model, rel x c ↔ x.val ∈ s by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun x => (hc x).trans ?_⟩
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  refine model_realize (S := S) (s := s) ((Set.countable_singleton _).insert _) ?_ ?_ ?_
  · intro p hp x
    have hpa := (ha.mono hSa) p hp
    have hpb := (hb.mono hSb) p hp
    have move_eq (y : World) (hy : World.permute p y = y) :
        World.permute p x = y ↔ x = y := by
      simpa only [hy] using (World.permute p).injective.eq_iff (a := x) (b := y)
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff, move_eq _ hpa, move_eq _ hpb]
  · intro x hx
    rcases (show x = a.val ∨ x = b.val from hx) with rfl | rfl
    · exact ⟨0, ha.mono (hSa.trans (Finset.subset_insert _ _))⟩
    · exact ⟨0, hb.mono (hSb.trans (Finset.subset_insert _ _))⟩
  · intro x hx y hy
    rcases (show x = a.val ∨ x = b.val from hx) with rfl | rfl
    · obtain ⟨j, hj⟩ := hda y hy
      exact ⟨j, hj.mono (Finset.insert_subset_insert _ hSa)⟩
    · obtain ⟨j, hj⟩ := hdb y hy
      exact ⟨j, hj.mono (Finset.insert_subset_insert _ hSb)⟩

private theorem model_union (a : Model) :
    ∃ b : Model, ∀ x, rel x b ↔ ∃ y, rel y a ∧ rel x y := by
  obtain ⟨S, hS, hdesc⟩ := a.property
  let s : Set World := {x | ∃ y, World.Mem y a.val ∧ World.Mem x y}
  have hs : s.Countable := by
    let _ : Countable {y // World.Mem y a.val} := (World.members_countable a.val).to_subtype
    have he : s = ⋃ y : {y // World.Mem y a.val}, {x | World.Mem x y.val} := by
      ext x
      simp only [s, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
    rw [he]
    exact Set.countable_iUnion fun y => World.members_countable y.val
  suffices ∃ b : Model, ∀ x : Model, rel x b ↔ x.val ∈ s by
    obtain ⟨b, hb⟩ := this
    refine ⟨b, fun x => (hb x).trans ?_⟩
    constructor
    · rintro ⟨y, hya, hxy⟩
      exact ⟨⟨y, a.property.descendant (.single hya)⟩, hya, hxy⟩
    · rintro ⟨y, hya, hxy⟩
      exact ⟨y.val, hya, hxy⟩
  refine model_realize (S := S) hs ?_ ?_ ?_
  · intro p hp x
    constructor
    · rintro ⟨y, hya, hxy⟩
      obtain ⟨z, rfl⟩ := (World.permute p).surjective y
      exact ⟨z, (hS.mem_iff hp z).1 hya, (World.mem_permute p x z).1 hxy⟩
    · rintro ⟨y, hya, hxy⟩
      exact ⟨World.permute p y, (hS.mem_iff hp y).2 hya, (World.mem_permute p x y).2 hxy⟩
  · rintro x ⟨y, hya, hxy⟩
    exact hdesc x (desc_head hya (.single hxy))
  · rintro x ⟨y, hya, hxy⟩ z hz
    exact hdesc z (desc_head hya (desc_head hxy hz))

private def graph {n : ℕ} (f : BoundedFormula (n + 2)) (params : Fin n → Model)
    (c x y : Model) : Prop :=
  f.holds rel (Fin.cons x (Fin.cons y params)) ∧ ∀ z, rel z y → rel z c

private theorem graph_permute {n : ℕ} (f : BoundedFormula (n + 2)) (params : Fin n → Model)
    (c x y : Model) (p : Equiv.Perm ℕ) (hparams : ∀ i, modelPermute p (params i) = params i)
    (hc : modelPermute p c = c) :
    graph f params c (modelPermute p x) (modelPermute p y) ↔ graph f params c x y := by
  have he : modelPermute p ∘ params = params := funext hparams
  have hf := holds_equiv (modelPermute p) (rel_permute p) f (Fin.cons x (Fin.cons y params))
  rw [Fin.comp_cons, Fin.comp_cons, he] at hf
  refine and_congr hf ?_
  constructor
  · intro h z hz
    have hh := h (modelPermute p z) ((rel_permute p z y).2 hz)
    exact (rel_permute p z c).1 (hc.symm ▸ hh)
  · intro h w hw
    obtain ⟨z, rfl⟩ := (modelPermute p).surjective w
    rw [← hc]
    exact (rel_permute p z c).2 (h z ((rel_permute p z y).1 hw))

private theorem desc_of_subset {a c x : World} (h : ∀ w, World.Mem w a → World.Mem w c)
    (hd : Descendant a x) : Descendant c x := by
  obtain ⟨w, hw, hx⟩ := Relation.TransGen.head'_iff.1 hd
  exact .head' (h w hw) hx

/-- Uniqueness controls the support of the output. The flat bound places every descendant
of the output among the descendants of the bound. -/
private theorem model_replacement (n : ℕ) (f : BoundedFormula (n + 2)) (params : Fin n → Model)
    (a c : Model) (h : ∀ x, rel x a → ∃! y, graph f params c x y) :
    ∃ b, ∀ y, rel y b ↔ ∃ x, rel x a ∧ graph f params c x y := by
  classical
  obtain ⟨Sa, ha, hda⟩ := a.property
  obtain ⟨Sc, hc, hdc⟩ := c.property
  have hparam (i : Fin n) : ∃ T, Supports T (params i).val :=
    ⟨(params i).property.choose, (params i).property.choose_spec.1⟩
  choose T hT using hparam
  let S := Sa ∪ Sc ∪ (Finset.univ.biUnion T)
  have hSa : Sa ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hSc : Sc ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hST (i : Fin n) : T i ⊆ S := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
  let D := {x : Model // rel x a}
  have hex (x : D) : ∃! y, graph f params c x.val y := h x.val x.property
  simp only [ExistsUnique] at hex
  choose output hout hunique using hex
  let s : Set World := Set.range fun x : D => (output x).val
  have hD : Countable D := by
    let _ : Countable {y // World.Mem y a.val} := (World.members_countable a.val).to_subtype
    let e : D → {y // World.Mem y a.val} := fun x => ⟨x.val.val, x.property⟩
    have he : Function.Injective e := by
      intro x y heq
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {z // World.Mem z a.val} => z.val) heq
    exact he.countable
  let move (p : Equiv.Perm ℕ) (hp : Fixes S p) (x : D) : D :=
    ⟨modelPermute p x.val, ((ha.mono hSa).mem_iff hp x.val.val).2 x.property⟩
  have hmove (p : Equiv.Perm ℕ) (hp : Fixes S p) (x : D) :
      output (move p hp x) = modelPermute p (output x) := by
    apply Eq.symm
    apply hunique (move p hp x)
    exact (graph_permute f params c x.val (output x) p
      (fun i => ((hT i).mono (hST i)).model_fixed hp) ((hc.mono hSc).model_fixed hp)).2 (hout x)
  have hclosed (p : Equiv.Perm ℕ) (hp : Fixes S p) (x : World) (hx : x ∈ s) :
      World.permute p x ∈ s := by
    obtain ⟨i, rfl⟩ := hx
    exact ⟨move p hp i, congrArg Subtype.val (hmove p hp i)⟩
  suffices ∃ b : Model, ∀ y : Model, rel y b ↔ y.val ∈ s by
    obtain ⟨b, hb⟩ := this
    refine ⟨b, fun y => (hb y).trans ?_⟩
    constructor
    · rintro ⟨x, hx⟩
      have he : output x = y := Subtype.ext hx
      exact ⟨x.val, x.property, he ▸ hout x⟩
    · rintro ⟨x, hxa, hxy⟩
      let i : D := ⟨x, hxa⟩
      exact ⟨i, congrArg Subtype.val (hunique i y hxy).symm⟩
  refine model_realize (S := S) (Set.countable_range (fun x : D => (output x).val)) ?_ ?_ ?_
  · intro p hp x
    exact ⟨fun hx => by
      have hh := hclosed p.symm hp.symm _ hx
      rwa [World.permute_inv] at hh, hclosed p hp x⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := hda x.val.val (.single x.property)
    have hx : Supports (insert j S) x.val.val := hj.mono (Finset.insert_subset_insert _ hSa)
    refine ⟨j, fun p hp => ?_⟩
    have hp' := hp.mono (Finset.subset_insert j S)
    have he : move p hp' x = x := Subtype.ext (hx.model_fixed hp)
    have hh := hmove p hp' x
    rw [he] at hh
    exact (congrArg Subtype.val hh).symm
  · rintro _ ⟨x, rfl⟩ z hz
    have hsub (w : World) (hw : World.Mem w (output x).val) : World.Mem w c.val :=
      (hout x).2 ⟨w, (output x).property.descendant (.single hw)⟩ hw
    obtain ⟨j, hj⟩ := hdc z (desc_of_subset hsub hz)
    exact ⟨j, hj.mono (Finset.insert_subset_insert _ hSc)⟩

private theorem desc_atom {i : ℕ} {x : World} (h : Descendant (World.atom i) x) :
    x = World.atom i := by
  induction h with
  | single hm => exact (World.mem_atom _ _).1 hm
  | tail _ hm ih =>
    rw [ih] at hm
    exact (World.mem_atom _ _).1 hm

private def modelAtom (i : ℕ) : Model :=
  ⟨World.atom i, ⟨{i}, supports_atom i, fun _ hx =>
    ⟨i, (desc_atom hx).symm ▸ (supports_atom i).mono (Finset.subset_insert _ _)⟩⟩⟩

private theorem modelAtom_injective : Function.Injective modelAtom :=
  fun _ _ h => World.atom_injective (congrArg Subtype.val h)

private theorem permute_modelAtom (p : Equiv.Perm ℕ) (i : ℕ) :
    modelPermute p (modelAtom i) = modelAtom (p i) := Subtype.ext (World.permute_atom p i)

private theorem model_atoms : ∃ a : Model, ∀ i, rel (modelAtom i) a := by
  suffices ∃ a : Model, ∀ x : Model, rel x a ↔ x.val ∈ Set.range World.atom by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, fun i => (ha _).2 ⟨i, rfl⟩⟩
  refine model_realize (S := ∅) (Set.countable_range World.atom) ?_ ?_ ?_
  · intro p _ x
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := p.surjective i
      exact ⟨j, (World.permute p).injective ((World.permute_atom p j).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, (World.permute_atom p i).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, by simpa only [Finset.insert_empty] using supports_atom i⟩
  · rintro _ ⟨i, rfl⟩ y hy
    rw [desc_atom hy]
    exact ⟨i, by simpa only [Finset.insert_empty] using supports_atom i⟩

private theorem ordered_pair_union {p x y : Model} (h : IsOrderedPair rel p x y) (z : Model) :
    (∃ w, rel w p ∧ rel z w) ↔ z = x ∨ z = y := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  constructor
  · rintro ⟨w, hw, hzw⟩
    rcases (hp w).1 hw with rfl | rfl
    · exact Or.inl ((hs z).1 hzw)
    · exact (ht z).1 hzw
  · intro hz
    exact ⟨t, (hp t).2 (Or.inr rfl), (ht z).2 hz⟩

/-- If the atoms reached in two membership steps form a finite set, every support contains it. -/
private theorem finite_atom_support {o : Model} {S A : Finset ℕ} (hs : Supports S o.val)
    (hu : ∀ i, (∃ w, rel w o ∧ rel (modelAtom i) w) ↔ i ∈ A) : A ⊆ S := by
  intro i hi
  by_contra hn
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (S ∪ A)
  have hkS : k ∉ S := fun h => hk (Finset.mem_union_left _ h)
  have hkA : k ∉ A := fun h => hk (Finset.mem_union_right _ h)
  let p := Equiv.swap i k
  have hp : Fixes S p := fun j hj => Equiv.swap_apply_of_ne_of_ne
    (fun h => hn (h ▸ hj)) (fun h => hkS (h ▸ hj))
  obtain ⟨w, hwo, hiw⟩ := (hu i).2 hi
  have hw := (rel_permute p w o).2 hwo
  rw [hs.model_fixed hp] at hw
  have hkw := (rel_permute p (modelAtom i) w).2 hiw
  rw [permute_modelAtom, show p i = k from Equiv.swap_apply_left i k] at hkw
  exact hkA ((hu k).1 ⟨modelPermute p w, hw, hkw⟩)

private theorem no_products : ¬ HasCartesianProducts rel := by
  intro h
  obtain ⟨a, ha⟩ := model_atoms
  obtain ⟨c, hc⟩ := h a a
  obtain ⟨S, _, hdesc⟩ := c.property
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset S
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (insert i S)
  have hij : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i S)
  have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
  obtain ⟨s, hs⟩ := model_pairing (modelAtom i) (modelAtom i)
  obtain ⟨t, ht⟩ := model_pairing (modelAtom i) (modelAtom j)
  obtain ⟨p, hp⟩ := model_pairing s t
  have hord : IsOrderedPair rel p (modelAtom i) (modelAtom j) :=
    ⟨s, t, fun z => by simpa only [or_self] using hs z, ht, hp⟩
  have hpc : rel p c := (hc p).2 ⟨_, _, ha i, ha j, hord⟩
  obtain ⟨k, hk⟩ := hdesc p.val (.single hpc)
  have hsub : ({i, j} : Finset ℕ) ⊆ insert k S := finite_atom_support hk fun u => by
    rw [ordered_pair_union hord]
    simp only [modelAtom_injective.eq_iff, Finset.mem_insert, Finset.mem_singleton]
  have hik : i = k := (Finset.mem_insert.1 (hsub (Finset.mem_insert_self i _))).resolve_right hi
  have hjk : j = k := (Finset.mem_insert.1
    (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))).resolve_right hjS
  exact hij (hjk.trans hik.symm)

end OMA.P_mo_185143

open OMA.P_mo_185143 in
theorem OMA.solution : type_of% @OMA.S_mo_185143.main := by
  refine ⟨Model, rel, ⟨fun _ _ => model_members, model_empty, model_pairing, model_union, ?_⟩,
    no_products⟩
  exact model_replacement
