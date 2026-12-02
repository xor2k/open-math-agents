import OMAStatements.S_mo_196734

/-!
For the increasing 0–1–2 trees identified by Richard Stanley in MathOverflow 196734, order
the two branches at the root, allowing an empty branch. This gives the coefficient recurrence
for the exponential generating function.
-/

namespace OMA.S_mo_196734.Proof

open Finset

private def children {α : Type*} [Fintype α] [DecidableEq α] (p : α → α) (v : α) :
    Finset α :=
  univ.filter (fun i => p i = v ∧ i ≠ v)

private def BoundedParent {α : Type*} [Fintype α] [LinearOrder α] (p : α → α) : Prop :=
  (∀ i, p i ≤ i) ∧ ∀ v, (children p v).card ≤ 2

/-- A branch is an increasing tree on its own label set, with its root a fixed point. -/
private def IsBranch {α : Type*} [Fintype α] [LinearOrder α] (p : α → α) : Prop :=
  BoundedParent p ∧ ∀ i j, p i = i → p j = j → i = j

private abbrev Branch (α : Type*) [Fintype α] [LinearOrder α] :=
  {p : α → α // IsBranch p}

private instance {α : Type*} [Fintype α] [LinearOrder α] : DecidablePred (@IsBranch α _ _) := by
  intro p
  unfold IsBranch BoundedParent
  infer_instance

private lemma children_card_eq {n : ℕ} (p : Fin n → Fin n)
    (h : ∀ i, p i = i ↔ (i : ℕ) = 0) (v : Fin n) :
    (children p v).card = numChildren p v := by
  unfold numChildren
  congr 1
  ext i
  simp only [children, mem_filter, mem_univ, true_and, Nat.pos_iff_ne_zero]
  by_cases hv : p i = v
  · have hi : i = v ↔ (i : ℕ) = 0 := by rw [← hv, eq_comm, h]
    simp [hv, hi]
  · simp [hv]

private lemma branch_fixed_iff {n : ℕ} {p : Fin n → Fin n} (hp : IsBranch p) (i : Fin n) :
    p i = i ↔ i.val = 0 := by
  have fixed_zero (j : Fin n) (hj : j.val = 0) : p j = j := by
    apply Fin.ext
    have h := hp.1.1 j
    change (p j).val ≤ j.val at h
    omega
  refine ⟨fun hi => ?_, fixed_zero i⟩
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have h := hp.2 i z hi (fixed_zero z rfl)
  exact congrArg Fin.val h

private lemma isBranch_fin_iff {n : ℕ} (p : Fin n → Fin n) :
    IsBranch p ↔
      (∀ i : Fin n, (i : ℕ) = 0 → p i = i) ∧
        (∀ i : Fin n, 0 < (i : ℕ) → p i < i) ∧ ∀ v, numChildren p v ≤ 2 := by
  constructor
  · intro hp
    refine ⟨fun i => (branch_fixed_iff hp i).mpr, fun i hi => ?_, fun v => ?_⟩
    · exact lt_of_le_of_ne (hp.1.1 i) (fun h => (Nat.ne_of_gt hi) ((branch_fixed_iff hp i).mp h))
    · rw [← children_card_eq p (branch_fixed_iff hp)]
      exact hp.1.2 v
  · rintro ⟨hzero, hlt, hdegree⟩
    have hfixed (i : Fin n) : p i = i ↔ i.val = 0 := by
      refine ⟨fun h => ?_, hzero i⟩
      by_contra hi
      exact (ne_of_lt (hlt i (Nat.pos_of_ne_zero hi))) h
    refine ⟨⟨fun i => ?_, fun v => ?_⟩, fun i j hi hj => ?_⟩
    · by_cases hi : i.val = 0
      · exact le_of_eq (hzero i hi)
      · exact (hlt i (Nat.pos_of_ne_zero hi)).le
    · rw [children_card_eq p hfixed]
      exact hdegree v
    · exact Fin.ext (((hfixed i).mp hi).trans ((hfixed j).mp hj).symm)

private lemma count_eq_card_branch (n : ℕ) : count n = Fintype.card (Branch (Fin n)) := by
  rw [Fintype.card_subtype]
  unfold count
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  exact (isBranch_fin_iff p).symm

private lemma card_branch_zero : Fintype.card (Branch (Fin 0)) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨id, ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩⟩, ?_⟩
  intro p
  apply Subtype.ext
  funext i
  exact i.elim0

private lemma card_branch_one : Fintype.card (Branch (Fin 1)) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨id, ⟨⟨fun _ => le_rfl, ?_⟩, fun _ _ _ _ => Subsingleton.elim _ _⟩⟩, ?_⟩
  · intro v
    have h : children id v = ∅ := by
      ext i
      simp [children]
    rw [h, card_empty]
    omega
  · intro p
    apply Subtype.ext
    funext i
    exact Subsingleton.elim _ _

private def roots {n : ℕ} (p : Fin n → Fin n) : Finset (Fin n) :=
  univ.filter (fun i => p i = i)

private def IsForest {n : ℕ} (p : Fin n → Fin n) : Prop :=
  BoundedParent p ∧ (roots p).card ≤ 2

private abbrev Forest (n : ℕ) := {p : Fin n → Fin n // IsForest p}

private instance {n : ℕ} : DecidablePred (@IsForest n) := by
  intro p
  unfold IsForest BoundedParent
  infer_instance

/-- Adjoining a new least vertex makes each forest root a child of that vertex. -/
private def adjoin {n : ℕ} (p : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => if p i = i then 0 else (p i).succ)

@[simp] private lemma adjoin_zero {n : ℕ} (p : Fin n → Fin n) : adjoin p 0 = 0 := rfl

@[simp] private lemma adjoin_succ {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    adjoin p i.succ = if p i = i then 0 else (p i).succ := by
  simp [adjoin]

private def strip {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (i : Fin n) : Fin n :=
  if h : p i.succ = 0 then i else (p i.succ).pred h

private lemma adjoin_fixed_iff {n : ℕ} (p : Fin n → Fin n) (x : Fin (n + 1)) :
    adjoin p x = x ↔ x.val = 0 := by
  refine Fin.cases (by simp) (fun i => ?_) x
  by_cases h : p i = i
  · simp [h, Ne.symm (Fin.succ_ne_zero i)]
  · simp [h]

private lemma adjoin_le_iff {n : ℕ} (p : Fin n → Fin n) :
    (∀ x, adjoin p x ≤ x) ↔ ∀ i, p i ≤ i := by
  constructor
  · intro h i
    by_cases hi : p i = i
    · exact hi.le
    · simpa [hi] using h i.succ
  · intro h x
    refine Fin.cases (by simp) (fun i => ?_) x
    by_cases hi : p i = i
    · simp [hi]
    · simpa [hi] using h i

private lemma children_adjoin_zero {n : ℕ} (p : Fin n → Fin n) :
    children (adjoin p) 0 = (roots p).map (Fin.succEmb n) := by
  ext x
  refine Fin.cases (by simp [children, mem_map]) (fun i => ?_) x
  change i.succ ∈ children (adjoin p) 0 ↔ (Fin.succEmb n) i ∈ _
  rw [mem_map']
  by_cases h : p i = i <;> simp [children, roots, h]

private lemma children_adjoin_succ {n : ℕ} (p : Fin n → Fin n) (j : Fin n) :
    children (adjoin p) j.succ = (children p j).map (Fin.succEmb n) := by
  ext x
  refine Fin.cases (by simp [children, mem_map]) (fun i => ?_) x
  change i.succ ∈ children (adjoin p) j.succ ↔ (Fin.succEmb n) i ∈ _
  rw [mem_map']
  by_cases h : p i = i
  · simp [children, h, Ne.symm (Fin.succ_ne_zero j)]
  · simp [children, h]

private lemma isBranch_adjoin_iff {n : ℕ} (p : Fin n → Fin n) :
    IsBranch (adjoin p) ↔ IsForest p := by
  constructor
  · intro h
    refine ⟨⟨(adjoin_le_iff p).mp h.1.1, fun i => ?_⟩, ?_⟩
    · simpa only [children_adjoin_succ, card_map] using h.1.2 i.succ
    · simpa only [children_adjoin_zero, card_map] using h.1.2 0
  · intro h
    refine ⟨⟨(adjoin_le_iff p).mpr h.1.1, fun v => ?_⟩, fun i j hi hj => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) v
      · simpa only [children_adjoin_zero, card_map] using h.2
      · simpa only [children_adjoin_succ, card_map] using h.1.2 i
    · exact Fin.ext (((adjoin_fixed_iff p i).mp hi).trans ((adjoin_fixed_iff p j).mp hj).symm)

private lemma strip_adjoin {n : ℕ} (p : Fin n → Fin n) : strip (adjoin p) = p := by
  funext i
  by_cases h : p i = i <;> simp [strip, h]

private lemma adjoin_strip {n : ℕ} {p : Fin (n + 1) → Fin (n + 1)} (hp : IsBranch p) :
    adjoin (strip p) = p := by
  funext x
  refine Fin.cases ?_ (fun i => ?_) x
  · exact (Fin.le_zero_iff.mp (hp.1.1 0)).symm
  · by_cases h : p i.succ = 0
    · simp [strip, h]
    · have hne : (p i.succ).pred h ≠ i := by
        intro he
        have hfix : p i.succ = i.succ := by rw [← Fin.succ_pred (p i.succ) h, he]
        simpa using (branch_fixed_iff hp i.succ).mp hfix
      simp [strip, h, hne]

private def rootEquiv (n : ℕ) : Forest n ≃ Branch (Fin (n + 1)) where
  toFun p := ⟨adjoin p.val, (isBranch_adjoin_iff _).mpr p.property⟩
  invFun p := ⟨strip p.val, by
    apply (isBranch_adjoin_iff _).mp
    rw [adjoin_strip p.property]
    exact p.property⟩
  left_inv p := Subtype.ext (strip_adjoin p.val)
  right_inv p := Subtype.ext (adjoin_strip p.property)

/-- Repeatedly following the parent of a vertex reaches its component root. -/
private def componentRoot {n : ℕ} (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (i : Fin n) : Fin n :=
  if h : p i = i then i
  else
    have : p i < i := lt_of_le_of_ne (hp i) h
    componentRoot p hp (p i)
termination_by i.val

private lemma componentRoot_of_fixed {n : ℕ} (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (i : Fin n) (h : p i = i) : componentRoot p hp i = i := by
  rw [componentRoot]
  simp [h]

private lemma componentRoot_parent {n : ℕ} (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (i : Fin n) : componentRoot p hp (p i) = componentRoot p hp i := by
  by_cases h : p i = i
  · rw [h]
  · conv_rhs => rw [componentRoot]
    simp [h]

private lemma componentRoot_fixed {n : ℕ} (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (i : Fin n) : p (componentRoot p hp i) = componentRoot p hp i := by
  by_cases hi : p i = i
  · rwa [componentRoot_of_fixed p hp i hi]
  · have : p i < i := lt_of_le_of_ne (hp i) hi
    rw [← componentRoot_parent p hp i]
    exact componentRoot_fixed p hp (p i)
termination_by i.val

private lemma componentRoot_color {n : ℕ} (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (c : Fin n → Bool) (hc : ∀ i, c (p i) = c i) (i : Fin n) :
    c (componentRoot p hp i) = c i := by
  by_cases hi : p i = i
  · rw [componentRoot_of_fixed p hp i hi]
  · have : p i < i := lt_of_le_of_ne (hp i) hi
    rw [← componentRoot_parent p hp i, componentRoot_color p hp c hc (p i), hc i]
termination_by i.val

/-- A coloring is constant on components and assigns different colors to distinct roots. -/
private def IsColor {n : ℕ} (p : Fin n → Fin n) (c : Fin n → Bool) : Prop :=
  (∀ i, c (p i) = c i) ∧ ∀ i j, p i = i → p j = j → c i = c j → i = j

private instance {n : ℕ} (p : Fin n → Fin n) : DecidablePred (IsColor p) := by
  intro c
  unfold IsColor
  infer_instance

private abbrev Colored (n : ℕ) :=
  Σ c : Fin n → Bool, {p : Forest n // IsColor p.val c}

private lemma forest_zero_fixed {n : ℕ} (p : Forest (n + 1)) : p.val 0 = 0 :=
  Fin.le_zero_iff.mp (p.property.1.1 0)

private lemma nonzero_roots_eq {n : ℕ} (p : Forest (n + 1)) {i j : Fin (n + 1)}
    (hi : p.val i = i) (hj : p.val j = j) (hi0 : i ≠ 0) (hj0 : j ≠ 0) : i = j := by
  have h0 : 0 ∈ roots p.val := by simp [roots, forest_zero_fixed p]
  have hcard : ((roots p.val).erase 0).card ≤ 1 := by
    have h := card_erase_add_one h0
    have hle := p.property.2
    omega
  exact card_le_one_iff.mp hcard
    (mem_erase.mpr ⟨hi0, by simp [roots, hi]⟩)
    (mem_erase.mpr ⟨hj0, by simp [roots, hj]⟩)

private def orient {n : ℕ} (p : Forest (n + 1)) (b : Bool) (i : Fin (n + 1)) : Bool :=
  if componentRoot p.val p.property.1.1 i = 0 then b else !b

private lemma orient_isColor {n : ℕ} (p : Forest (n + 1)) (b : Bool) :
    IsColor p.val (orient p b) := by
  refine ⟨fun i => ?_, fun i j hi hj h => ?_⟩
  · simp only [orient, componentRoot_parent]
  · simp only [orient, componentRoot_of_fixed _ _ i hi, componentRoot_of_fixed _ _ j hj] at h
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact hi0.trans hj0.symm
    · cases b <;> simp [hi0, hj0] at h
    · cases b <;> simp [hi0, hj0] at h
    · exact nonzero_roots_eq p hi hj hi0 hj0

private lemma orient_eq_color {n : ℕ} (p : Forest (n + 1)) {c : Fin (n + 1) → Bool}
    (hc : IsColor p.val c) : orient p (c 0) = c := by
  funext i
  have he := componentRoot_color p.val p.property.1.1 c hc.1 i
  by_cases hi : componentRoot p.val p.property.1.1 i = 0
  · simpa [orient, hi] using he
  · have hn : c (componentRoot p.val p.property.1.1 i) ≠ c 0 := by
      intro h
      exact hi (hc.2 _ _ (componentRoot_fixed p.val p.property.1.1 i) (forest_zero_fixed p) h)
    simpa [orient, hi] using (he.symm.trans (Bool.eq_not_of_ne hn)).symm

/-- A nonempty forest has two colorings, distinguished by the color of its least vertex. -/
private def orientEquiv (n : ℕ) : Colored (n + 1) ≃ Bool × Forest (n + 1) where
  toFun x := (x.1 0, x.2.val)
  invFun x := ⟨orient x.2 x.1, ⟨x.2, orient_isColor x.2 x.1⟩⟩
  left_inv x := Sigma.subtype_ext (orient_eq_color x.2.val x.2.property) rfl
  right_inv x := by
    apply Prod.ext
    · simp [orient, componentRoot_of_fixed _ _ 0 (forest_zero_fixed x.2)]
    · rfl

private abbrev ColorClass {n : ℕ} (c : Fin n → Bool) (b : Bool) :=
  {i : Fin n // c i = b}

private def restrictMap {n : ℕ} {p : Fin n → Fin n} {c : Fin n → Bool}
    (hc : ∀ i, c (p i) = c i) (b : Bool) (i : ColorClass c b) : ColorClass c b :=
  ⟨p i.val, (hc i.val).trans i.property⟩

private lemma children_restrict_card {n : ℕ} {p : Fin n → Fin n} {c : Fin n → Bool}
    (hc : ∀ i, c (p i) = c i) {b : Bool} (v : ColorClass c b) :
    (children (restrictMap hc b) v).card = (children p v.val).card := by
  let e : ColorClass c b ↪ Fin n := Function.Embedding.subtype _
  rw [← card_map e]
  congr 1
  ext i
  simp only [mem_map, children, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hj, hjne⟩, rfl⟩
    exact ⟨congrArg Subtype.val hj, fun he => hjne (Subtype.ext he)⟩
  · rintro ⟨hi, hine⟩
    have hib : c i = b := by
      rw [← hc i, hi]
      exact v.property
    exact ⟨⟨i, hib⟩, ⟨Subtype.ext hi, fun he => hine (congrArg Subtype.val he)⟩, rfl⟩

private def restrictBranch {n : ℕ} {c : Fin n → Bool} (p : Forest n)
    (hc : IsColor p.val c) (b : Bool) : Branch (ColorClass c b) :=
  ⟨restrictMap hc.1 b, by
    refine ⟨⟨fun i => p.property.1.1 i.val, fun v => ?_⟩, fun i j hi hj => ?_⟩
    · exact (children_restrict_card hc.1 v).trans_le (p.property.1.2 v.val)
    · exact Subtype.ext (hc.2 _ _ (congrArg Subtype.val hi) (congrArg Subtype.val hj)
        (i.property.trans j.property.symm))⟩

private def joinMap {n : ℕ} {c : Fin n → Bool}
    (p : ∀ b, Branch (ColorClass c b)) (i : Fin n) : Fin n :=
  ((p (c i)).val ⟨i, rfl⟩).val

private lemma joinMap_preserves {n : ℕ} {c : Fin n → Bool}
    (p : ∀ b, Branch (ColorClass c b)) (i : Fin n) : c (joinMap p i) = c i :=
  ((p (c i)).val ⟨i, rfl⟩).property

private lemma joinMap_of_mem {n : ℕ} {c : Fin n → Bool}
    (p : ∀ b, Branch (ColorClass c b)) {b : Bool} (i : ColorClass c b) :
    joinMap p i.val = ((p b).val i).val := by
  obtain ⟨i, hi⟩ := i
  subst b
  rfl

private lemma restrict_joinMap {n : ℕ} {c : Fin n → Bool}
    (p : ∀ b, Branch (ColorClass c b)) (b : Bool) :
    restrictMap (joinMap_preserves p) b = (p b).val := by
  funext i
  exact Subtype.ext (joinMap_of_mem p i)

private lemma joinMap_isColor {n : ℕ} {c : Fin n → Bool}
    (p : ∀ b, Branch (ColorClass c b)) : IsColor (joinMap p) c := by
  refine ⟨joinMap_preserves p, fun i j hi hj h => ?_⟩
  let a : ColorClass c (c j) := ⟨i, h⟩
  let b : ColorClass c (c j) := ⟨j, rfl⟩
  have ha : (p (c j)).val a = a :=
    Subtype.ext ((joinMap_of_mem p a).symm.trans hi)
  have hb : (p (c j)).val b = b :=
    Subtype.ext ((joinMap_of_mem p b).symm.trans hj)
  exact congrArg Subtype.val ((p (c j)).property.2 a b ha hb)

private def joinForest {n : ℕ} {c : Fin n → Bool}
    (p : ∀ b, Branch (ColorClass c b)) : Forest n :=
  ⟨joinMap p, by
    refine ⟨⟨fun i => (p (c i)).property.1.1 ⟨i, rfl⟩, fun v => ?_⟩, ?_⟩
    · let u : ColorClass c (c v) := ⟨v, rfl⟩
      have h := children_restrict_card (joinMap_preserves p) u
      rw [restrict_joinMap] at h
      change (children (joinMap p) u.val).card ≤ 2
      rw [← h]
      exact (p (c v)).property.1.2 u
    · have h : (roots (joinMap p)).card ≤ (univ : Finset Bool).card := by
        apply card_le_card_of_injOn c
        · intro i _
          simp
        · intro i hi j hj he
          exact (joinMap_isColor p).2 i j (by simpa [roots] using hi)
            (by simpa [roots] using hj) he
      simpa using h⟩

/-- For a fixed coloring, restriction and disjoint union identify forests with pairs of branches. -/
private def colorClassEquiv {n : ℕ} (c : Fin n → Bool) :
    {p : Forest n // IsColor p.val c} ≃ (∀ b, Branch (ColorClass c b)) where
  toFun p b := restrictBranch p.val p.property b
  invFun p := ⟨joinForest p, joinMap_isColor p⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv p := by
    funext b
    exact Subtype.ext (restrict_joinMap p b)

private lemma children_conjugate_card {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (p : α → α) (v : α) :
    (children (fun y => e (p (e.symm y))) (e v)).card = (children p v).card := by
  rw [← card_map e.toEmbedding]
  congr 1
  ext y
  obtain ⟨i, rfl⟩ := e.surjective y
  change e i ∈ _ ↔ e.toEmbedding i ∈ _
  rw [mem_map']
  simp [children]

private lemma isBranch_conjugate {α β : Type*} [Fintype α] [Fintype β]
    [LinearOrder α] [LinearOrder β] (e : α ≃o β) {p : α → α} (hp : IsBranch p) :
    IsBranch (fun b => e (p (e.symm b))) := by
  refine ⟨⟨fun i => ?_, fun v => ?_⟩, fun i j hi hj => ?_⟩
  · simpa using e.monotone (hp.1.1 (e.symm i))
  · obtain ⟨u, rfl⟩ := e.surjective v
    exact (children_conjugate_card e.toEquiv p u).trans_le (hp.1.2 u)
  · obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    have hx : p x = x := by simpa using hi
    have hy : p y = y := by simpa using hj
    exact congrArg e (hp.2 x y hx hy)

/-- Increasing relabeling preserves the parent relation and the numbers of children. -/
private def branchCongr {α β : Type*} [Fintype α] [Fintype β]
    [LinearOrder α] [LinearOrder β] (e : α ≃o β) : Branch α ≃ Branch β where
  toFun p := ⟨fun b => e (p.val (e.symm b)), isBranch_conjugate e p.property⟩
  invFun p := ⟨fun a => e.symm (p.val (e a)), isBranch_conjugate e.symm p.property⟩
  left_inv p := by
    apply Subtype.ext
    funext a
    simp
  right_inv p := by
    apply Subtype.ext
    funext b
    simp

private lemma card_branch_on_card (α : Type*) [Fintype α] [LinearOrder α] :
    Fintype.card (Branch α) = Fintype.card (Branch (Fin (Fintype.card α))) :=
  Fintype.card_congr (branchCongr (Fintype.orderIsoFinOfCardEq α rfl)).symm

private def colorFinsetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun c := univ.filter (fun i => c i = true)
  invFun s i := decide (i ∈ s)
  left_inv c := by
    funext i
    cases hi : c i <;> simp [hi]
  right_inv s := by
    ext i
    simp

private lemma card_colorClass_true {n : ℕ} (c : Fin n → Bool) :
    Fintype.card (ColorClass c true) = ((colorFinsetEquiv n) c).card :=
  Fintype.card_subtype _

private lemma card_colorClass_false {n : ℕ} (c : Fin n → Bool) :
    Fintype.card (ColorClass c false) = n - ((colorFinsetEquiv n) c).card := by
  rw [Fintype.card_subtype]
  have h : (univ.filter fun i => c i = false) = ((colorFinsetEquiv n) c)ᶜ := by
    ext i
    cases hi : c i <;> simp [colorFinsetEquiv, hi]
  rw [h, card_compl, Fintype.card_fin]

private lemma card_colored (n : ℕ) :
    Fintype.card (Colored n) =
      ∑ k ∈ range (n + 1), n.choose k * Fintype.card (Branch (Fin k)) *
        Fintype.card (Branch (Fin (n - k))) := by
  rw [Fintype.card_sigma]
  calc
    (∑ c : Fin n → Bool, Fintype.card {p : Forest n // IsColor p.val c}) =
        ∑ s : Finset (Fin n), Fintype.card (Branch (Fin s.card)) *
          Fintype.card (Branch (Fin (n - s.card))) := by
      apply Fintype.sum_equiv (colorFinsetEquiv n)
      intro c
      rw [Fintype.card_congr (colorClassEquiv c), Fintype.card_pi, Fintype.prod_bool]
      exact congrArg₂ (· * ·)
        ((card_branch_on_card (ColorClass c true)).trans
          (congrArg (fun k => Fintype.card (Branch (Fin k))) (card_colorClass_true c)))
        ((card_branch_on_card (ColorClass c false)).trans
          (congrArg (fun k => Fintype.card (Branch (Fin k))) (card_colorClass_false c)))
    _ = _ := by
      have h : (univ : Finset (Finset (Fin n))) = (univ : Finset (Fin n)).powerset := by
        ext s
        simp
      rw [h, sum_powerset_apply_card (fun k => Fintype.card (Branch (Fin k)) *
        Fintype.card (Branch (Fin (n - k))))]
      simp only [card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_assoc]

private lemma card_branch_rec (n : ℕ) (hn : 1 ≤ n) :
    2 * Fintype.card (Branch (Fin (n + 1))) =
      ∑ k ∈ range (n + 1), n.choose k * Fintype.card (Branch (Fin k)) *
        Fintype.card (Branch (Fin (n - k))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← card_colored, Fintype.card_congr (orientEquiv m), Fintype.card_prod, Fintype.card_bool,
    Fintype.card_congr (rootEquiv (m + 1))]

end OMA.S_mo_196734.Proof

theorem OMA.solution : type_of% @OMA.S_mo_196734.main := by
  open OMA.S_mo_196734.Proof in
  have hcount (n : ℕ) : (if n = 0 then 1 else OMA.S_mo_196734.count n) =
      Fintype.card (Branch (Fin n)) := by
    split_ifs with h
    · subst n
      exact card_branch_zero.symm
    · exact count_eq_card_branch n
  refine ⟨hcount 0 |>.trans card_branch_zero, hcount 1 |>.trans card_branch_one, ?_⟩
  intro n hn
  simp only [hcount]
  exact card_branch_rec n hn
