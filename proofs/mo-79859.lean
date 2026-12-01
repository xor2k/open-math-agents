import OMAStatements.S_mo_79859

namespace OMA.P_mo_79859

open FirstOrder OMA.S_mo_79859

noncomputable section

/-- A king is the sole element with its profile. -/
private def IsKing {M T : Type*} (p : M → T) (a : M) : Prop :=
  ∀ b, p b = p a → b = a

section Pairs

variable {M T I : Type*} (p : M → T) (wit : M → I → M)

/-- Keep each king and its chosen witnesses with their original identities. -/
private def Court :=
  {a : M // IsKing p a ∨ ∃ b : {b : M // IsKing p b}, ∃ i, wit b i = a}

private def Common :=
  {t : T // ∃ a : M, p a = t ∧ ¬ IsKing p a}

/-- The extra slot represents each nonsingleton type even when there are no requests. -/
private def Nodes :=
  Court p wit ⊕ (Common p × Fin 3 × Option I)

variable [Finite T] [Finite I]

private instance : Finite {a : M // IsKing p a} :=
  Finite.of_injective (fun a => p a.val) fun a b h =>
    Subtype.ext (b.property a.val h)

private instance : Finite (Court p wit) := by
  apply Finite.of_surjective
    (f := fun x : {a : M // IsKing p a} ⊕ ({a : M // IsKing p a} × I) =>
      match x with
      | .inl a => (⟨a, Or.inl a.property⟩ : Court p wit)
      | .inr (a, i) => ⟨wit a i, Or.inr ⟨a, i, rfl⟩⟩)
  rintro ⟨a, ha | ⟨b, i, rfl⟩⟩
  · exact ⟨.inl ⟨a, ha⟩, rfl⟩
  · exact ⟨.inr (b, i), rfl⟩

private instance : Finite (Nodes p wit) := by
  unfold Nodes Common
  infer_instance

private def origin : Nodes p wit → M
  | .inl a => a.val
  | .inr (t, _, _) => t.property.choose

private def layer : Nodes p wit → Fin 3
  | .inl _ => 0
  | .inr (_, l, _) => l

private def courtNode (a : M)
    (h : IsKing p a ∨ ∃ b : {b : M // IsKing p b}, ∃ i, wit b i = a) :
    Nodes p wit := .inl ⟨a, h⟩

private def target (a : Nodes p wit) (i : I) (h : ¬ IsKing p (wit (origin p wit a) i)) :
    Nodes p wit :=
  .inr (⟨p (wit (origin p wit a) i), ⟨_, rfl, h⟩⟩, layer p wit a + 1, some i)

omit [Finite T] [Finite I] in
private theorem target_profile (a : Nodes p wit) (i : I) (h) :
    p (origin p wit (target p wit a i h)) = p (wit (origin p wit a) i) :=
  (show ∃ x, p x = p (wit (origin p wit a) i) ∧ ¬ IsKing p x from
    ⟨_, rfl, h⟩).choose_spec.1

omit [Finite T] [Finite I] in
private theorem target_common (a : Nodes p wit) (i : I) (h) :
    ¬ IsKing p (origin p wit (target p wit a i h)) :=
  (show ∃ x, p x = p (wit (origin p wit a) i) ∧ ¬ IsKing p x from
    ⟨_, rfl, h⟩).choose_spec.2

/-- Requests between distinct nonkings go to the next layer modulo three. The slot determines
the request at the source, and the layer rule precludes a request in the reverse direction. -/
private def Request (a b : Nodes p wit) (i : I) : Prop :=
  ¬ IsKing p (origin p wit a) ∧ wit (origin p wit a) i ≠ origin p wit a ∧
    ∃ h, b = target p wit a i h

omit [Finite T] [Finite I] in
private theorem request_unique {a b : Nodes p wit} {i j : I}
    (hi : Request p wit a b i) (hj : Request p wit a b j) : i = j := by
  obtain ⟨_, _, hi, hb⟩ := hi
  obtain ⟨_, _, hj, hc⟩ := hj
  have hh := hb.symm.trans hc
  change Sum.inr _ = Sum.inr _ at hh
  exact Option.some.inj (congrArg (fun x : Common p × Fin 3 × Option I => x.2.2)
    (Sum.inr.inj hh))

omit [Finite T] [Finite I] in
private theorem request_layer {a b : Nodes p wit} {i : I}
    (h : Request p wit a b i) : layer p wit b = layer p wit a + 1 := by
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

omit [Finite T] [Finite I] in
private theorem request_ne {a b : Nodes p wit} {i : I}
    (h : Request p wit a b i) : a ≠ b := by
  intro hab
  subst b
  have hh := request_layer p wit h
  revert hh
  generalize layer p wit a = k
  fin_cases k <;> decide

omit [Finite T] [Finite I] in
private theorem request_not_reverse {a b : Nodes p wit} {i j : I}
    (h : Request p wit a b i) (h' : Request p wit b a j) : False := by
  have hh := (request_layer p wit h').trans
    (congrArg (fun x : Fin 3 => x + 1) (request_layer p wit h))
  revert hh
  generalize layer p wit a = k
  fin_cases k <;> decide

omit [Finite T] [Finite I] in
private theorem request_target_common {a b : Nodes p wit} {i : I}
    (h : Request p wit a b i) : ¬ IsKing p (origin p wit b) := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact target_common p wit a i _

omit [Finite T] [Finite I] in
private theorem request_target_profile {a b : Nodes p wit} {i : I}
    (h : Request p wit a b i) :
    p (origin p wit b) = p (wit (origin p wit a) i) := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact target_profile p wit a i _

omit [Finite T] [Finite I] in
private theorem origin_eq_of_king {a b : Nodes p wit} (h : origin p wit a = origin p wit b)
    (hk : IsKing p (origin p wit a)) : a = b := by
  have hr (t : Common p) (l : Fin 3) (i : Option I) :
      ¬ IsKing p (origin p wit (.inr (t, l, i))) := t.property.choose_spec.2
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext h)
    | inr b =>
      obtain ⟨t, l, i⟩ := b
      exact False.elim (hr t l i (h ▸ hk))
  | inr a =>
    obtain ⟨t, l, i⟩ := a
    exact False.elim (hr t l i hk)

omit [Finite T] [Finite I] in
private theorem exists_alternate (a : M) (h : ¬ IsKing p a) :
    ∃ b, p b = p a ∧ b ≠ a := by
  classical
  by_contra hn
  apply h
  intro b hb
  by_contra hba
  exact hn ⟨b, hb, hba⟩

private def rankNode (a : Nodes p wit) : ℕ :=
  (Finite.equivFin (Nodes p wit) a).val

private theorem rankNode_inj : Function.Injective (rankNode p wit) :=
  fun _ _ h => (Finite.equivFin (Nodes p wit)).injective (Fin.ext h)

/-- The first coordinate of the ordered pair of old elements assigned to two nodes.
A request fixes both coordinates. An edge meeting a king uses both stored origins.
On the remaining pairs of distinct nodes, an alternate representative can break a tie. -/
private def pair (a b : Nodes p wit) : M := by
  classical
  exact
    if a = b ∨ IsKing p (origin p wit a) ∨ IsKing p (origin p wit b) then origin p wit a
    else if ∃ i, Request p wit a b i then origin p wit a
    else if h : ∃ i, Request p wit b a i then wit (origin p wit b) h.choose
    else if h : origin p wit a = origin p wit b ∧
        rankNode p wit a < rankNode p wit b ∧ ¬ IsKing p (origin p wit a) then
      (exists_alternate p _ h.2.2).choose
    else origin p wit a

private theorem pair_profile (a b : Nodes p wit) :
    p (pair p wit a b) = p (origin p wit a) := by
  classical
  unfold pair
  split_ifs with h₁ h₂ h₃ h₄
  · rfl
  · rfl
  · exact (request_target_profile p wit h₃.choose_spec).symm
  · exact (exists_alternate p _ h₄.2.2).choose_spec.1
  · rfl

private theorem pair_of_king_right {a b : Nodes p wit} (h : IsKing p (origin p wit b)) :
    pair p wit a b = origin p wit a := by
  classical
  exact if_pos (Or.inr (Or.inr h))

private theorem pair_of_king_left {a b : Nodes p wit} (h : IsKing p (origin p wit a)) :
    pair p wit a b = origin p wit a := by
  classical
  exact if_pos (Or.inr (Or.inl h))

private theorem pair_self (a : Nodes p wit) : pair p wit a a = origin p wit a := by
  classical
  exact if_pos (Or.inl rfl)

private theorem pair_of_request {a b : Nodes p wit} {i : I} (h : Request p wit a b i) :
    pair p wit a b = origin p wit a ∧ pair p wit b a = wit (origin p wit a) i := by
  classical
  have ha := h.1
  have hb := request_target_common p wit h
  have hn := request_ne p wit h
  have hf : ¬ ∃ j, Request p wit b a j :=
    fun ⟨_, hj⟩ => request_not_reverse p wit h hj
  have ht : ∃ j, Request p wit a b j := ⟨i, h⟩
  have he := request_unique p wit ht.choose_spec h
  constructor
  · simp [pair, hn, ha, hb, ht]
  · simp [pair, hn.symm, ha, hb, hf, ht, he]

private theorem pair_eq_iff (a b : Nodes p wit) :
    pair p wit a b = pair p wit b a ↔ a = b := by
  classical
  constructor
  swap
  · rintro rfl
    rfl
  intro he
  by_contra hn
  have hnr : b ≠ a := fun h => hn h.symm
  by_cases ha : IsKing p (origin p wit a)
  · exact hn (origin_eq_of_king p wit
      ((pair_of_king_left p wit ha).symm.trans (he.trans (pair_of_king_right p wit ha))) ha)
  by_cases hb : IsKing p (origin p wit b)
  · exact hn (origin_eq_of_king p wit
      ((pair_of_king_left p wit hb).symm.trans (he.symm.trans (pair_of_king_right p wit hb)))
      hb).symm
  by_cases h₁ : ∃ i, Request p wit a b i
  · obtain ⟨i, hi⟩ := h₁
    obtain ⟨hl, hr⟩ := pair_of_request p wit hi
    rw [hl, hr] at he
    exact hi.2.1 he.symm
  by_cases h₂ : ∃ i, Request p wit b a i
  · obtain ⟨i, hi⟩ := h₂
    obtain ⟨hl, hr⟩ := pair_of_request p wit hi
    rw [hr, hl] at he
    exact hi.2.1 he
  by_cases ho : origin p wit a = origin p wit b
  · rcases lt_or_gt_of_ne (show rankNode p wit a ≠ rankNode p wit b from
        fun hh => hn (rankNode_inj p wit hh)) with hlt | hgt
    · have hd := (exists_alternate p _ ha).choose_spec.2
      apply hd
      simpa [pair, hn, hnr, ha, hb, h₁, h₂, ho, hlt, not_lt_of_gt hlt] using he
    · have hd := (exists_alternate p _ hb).choose_spec.2
      exact hd (by
        simpa [pair, hn, hnr, ha, hb, h₁, h₂, ho, hgt, not_lt_of_gt hgt]
          using he.symm)
  · have hor : origin p wit b ≠ origin p wit a := fun h => ho h.symm
    simp [pair, hn, hnr, ha, hb, h₁, h₂, ho, hor] at he

private theorem pair_witness (a : Nodes p wit) (i : I) :
    ∃ b, pair p wit a b = origin p wit a ∧ pair p wit b a = wit (origin p wit a) i := by
  classical
  by_cases he : wit (origin p wit a) i = origin p wit a
  · exact ⟨a, pair_self p wit a, (pair_self p wit a).trans he.symm⟩
  by_cases ha : IsKing p (origin p wit a)
  · let b := courtNode p wit (wit (origin p wit a) i) (Or.inr ⟨⟨_, ha⟩, i, rfl⟩)
    exact ⟨b, pair_of_king_left p wit ha, pair_of_king_right p wit ha⟩
  by_cases hb : IsKing p (wit (origin p wit a) i)
  · let b := courtNode p wit (wit (origin p wit a) i) (Or.inl hb)
    exact ⟨b, pair_of_king_right p wit hb, pair_of_king_left p wit hb⟩
  exact ⟨target p wit a i hb, pair_of_request p wit ⟨ha, he, hb, rfl⟩⟩

private def nodeFor (a : M) : Nodes p wit := by
  classical
  exact if h : IsKing p a then courtNode p wit a (Or.inl h)
    else .inr (⟨p a, a, rfl, h⟩, 0, none)

end Pairs

section Syntax

variable {L : Language}
variable (noFunctions : ∀ n : ℕ, IsEmpty (L.Functions (n + 1)))

private def termView : L.Term (Fin 2) → Fin 2 ⊕ L.Constants
  | .var i => .inl i
  | @Language.Term.func _ _ 0 c _ => .inr c
  | @Language.Term.func _ _ (n + 1) f _ => (noFunctions n).false f |>.elim

private theorem realize_termView {A : Type*} [L.Structure A] (x : Fin 2 → A)
    (t : L.Term (Fin 2)) :
    t.realize x = Sum.elim x (fun c : L.Constants => (c : A)) (termView noFunctions t) := by
  cases t with
  | var i => rfl
  | @func n f ts =>
    cases n with
    | zero =>
      change Language.Structure.funMap f _ = (f : A)
      exact Language.funMap_eq_coe_constants
    | succ n => exact (noFunctions n).false f |>.elim

open scoped Classical

private def subformulas : Formula2 L → Finset (Formula2 L)
  | .falsum => {.falsum}
  | .equal t s => {.equal t s}
  | .rel r ts => {.rel r ts}
  | .imp f g => insert (.imp f g) (subformulas f ∪ subformulas g)
  | .all i f => insert (.all i f) (subformulas f)

private theorem mem_subformulas (f : Formula2 L) : f ∈ subformulas f := by
  cases f <;> simp [subformulas]

private def atomTerms : Formula2 L → Finset (L.Term (Fin 2))
  | .equal t s => {t, s}
  | .rel _ ts => Finset.univ.image ts
  | _ => ∅

private def atomRel : Formula2 L → Finset (Σ n, L.Relations n)
  | .rel r _ => {⟨_, r⟩}
  | _ => ∅

private def constants (fs : Finset (Formula2 L)) : Finset L.Constants :=
  (fs.biUnion atomTerms).biUnion fun t =>
    (termView noFunctions t).elim (fun _ => ∅) (fun c => {c})

private def relations (fs : Finset (Formula2 L)) : Finset (Σ n, L.Relations n) :=
  fs.biUnion atomRel

private theorem mem_constants {fs : Finset (Formula2 L)} {f : Formula2 L}
    (hf : f ∈ fs) {t : L.Term (Fin 2)} (ht : t ∈ atomTerms f)
    {c : L.Constants} (hc : termView noFunctions t = .inr c) :
    c ∈ constants noFunctions fs := by
  apply Finset.mem_biUnion.mpr
  exact ⟨t, Finset.mem_biUnion.mpr ⟨f, hf, ht⟩, by simp [hc]⟩

private theorem mem_relations {fs : Finset (Formula2 L)} {n : ℕ} {r : L.Relations n}
    {ts : Fin n → L.Term (Fin 2)} (h : Formula2.rel r ts ∈ fs) :
    (⟨n, r⟩ : Σ n, L.Relations n) ∈ relations fs :=
  Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_singleton_self _⟩

private def other (i : Fin 2) : Fin 2 := i.rev

private theorem other_other (i : Fin 2) : other (other i) = i := Fin.rev_rev i

private theorem other_ne (i : Fin 2) : other i ≠ i := by
  fin_cases i <;> decide

private theorem eq_or_other (j i : Fin 2) : j = i ∨ j = other i := by
  fin_cases j <;> fin_cases i <;> decide

end Syntax

private structure Fragment (L : FirstOrder.Language) where
  noFunctions : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))
  formulas : Finset (Formula2 L)

namespace Fragment

variable {L : FirstOrder.Language} {M : Type*} [L.Structure M] (F : Fragment L)

open scoped Classical

private abbrev Const := ↥(constants F.noFunctions F.formulas)
private abbrev Rel := ↥(relations F.formulas)
private abbrev Query := Fin 2 × ↥F.formulas

private def unaryRel (a : M) (r : F.Rel)
    (args : Fin r.val.1 → Option (F.Const)) : Prop :=
  Language.Structure.RelMap r.val.2 fun j => (args j).elim a (fun c => (c.val : M))

private def universal (a : M) (q : F.Query) : Prop :=
  ∀ b : M, q.2.val.Realize (Function.update (fun _ => a) q.1 b)

/-- Record equality to named constants, all unary relation patterns with those constants,
and the truth of every universal query with the other variable set to this element. -/
private def profile (a : M) :
    (F.Const → Prop) ×
    ((r : F.Rel) → (Fin r.val.1 → Option (F.Const)) → Prop) ×
    (F.Query → Prop) :=
  (fun c => a = (c.val : M), F.unaryRel a, F.universal a)

private def witness (a : M) (q : F.Query) : M :=
  if h : ¬ F.universal a q then (not_forall.mp h).choose else a

private theorem witness_falsifies (a : M) (q : F.Query) (h : ¬ F.universal a q) :
    ¬ q.2.val.Realize (Function.update (fun _ => a) q.1 (F.witness a q)) := by
  rw [witness, dif_pos h]
  exact (not_forall.mp h).choose_spec

variable (M) in
private abbrev Carrier :=
  Nodes (F.profile (M := M)) (F.witness (M := M))

private abbrev source (a : F.Carrier M) : M :=
  origin F.profile F.witness a

private abbrev edge (a b : F.Carrier M) : M :=
  pair F.profile F.witness a b

private theorem constant_king (c : F.Const) : IsKing F.profile (c.val : M) := by
  intro b h
  have hh := congrFun (congrArg Prod.fst h) c
  change (b = (c.val : M)) = ((c.val : M) = (c.val : M)) at hh
  rw [hh]

private def constNode (c : F.Const) : F.Carrier M :=
  courtNode F.profile F.witness (c.val : M) (Or.inl (F.constant_king c))

private theorem constNode_king (c : F.Const) :
    IsKing F.profile (F.source (F.constNode (M := M) c)) :=
  F.constant_king c

private def pairedEnv (x : Fin 2 → F.Carrier M) (i : Fin 2) : M :=
  F.edge (x i) (x (other i))

private theorem paired_update (x : Fin 2 → F.Carrier M) (i : Fin 2) (b : F.Carrier M) :
    F.pairedEnv (Function.update x i b) =
      Function.update (fun _ => F.edge (x (other i)) b) i (F.edge b (x (other i))) := by
  funext j
  rcases eq_or_other j i with rfl | rfl
  · simp [pairedEnv, other_ne]
  · simp [pairedEnv, other_other, other_ne]

private theorem update_pairedEnv (x : Fin 2 → F.Carrier M) (i : Fin 2) (b : M) :
    Function.update (F.pairedEnv x) i b =
      Function.update (fun _ => F.edge (x (other i)) (x i)) i b := by
  funext j
  rcases eq_or_other j i with rfl | rfl
  · simp
  · simp [pairedEnv, other_other, other_ne]

private def HasOther {n : ℕ} (args : Fin n → F.Carrier M) (a : F.Carrier M) : Prop :=
  ∃ j, ¬ IsKing F.profile (F.source (args j)) ∧ args j ≠ a

/-- A relation tuple with two distinct nonkings uses their pair labels. A tuple with at most
one nonking uses origins. Tuples with more than two nonkings cannot arise from the atoms
under consideration. -/
private def relationArg {n : ℕ} (args : Fin n → F.Carrier M) (j : Fin n) : M :=
  if IsKing F.profile (F.source (args j)) then F.source (args j)
  else if h : F.HasOther args (args j) then F.edge (args j) (args h.choose)
  else F.source (args j)

private abbrev finiteStructure [Nonempty M] : L.Structure (F.Carrier M) where
  funMap := fun {n} => match n with
    | 0 => fun c _ =>
      if h : c ∈ constants F.noFunctions F.formulas then F.constNode ⟨c, h⟩
      else nodeFor F.profile F.witness (Classical.choice ‹Nonempty M›)
    | n + 1 => fun f _ => (F.noFunctions n).false f |>.elim
  RelMap r args := Language.Structure.RelMap r (F.relationArg args)

private def tagTerm {f : Formula2 L} (hf : f ∈ F.formulas) {t : L.Term (Fin 2)}
    (ht : t ∈ atomTerms f) : Fin 2 ⊕ F.Const :=
  match h : termView F.noFunctions t with
  | .inl i => .inl i
  | .inr c => .inr ⟨c, mem_constants F.noFunctions hf ht h⟩

private def evalOld (x : Fin 2 → F.Carrier M) (t : Fin 2 ⊕ F.Const) : M :=
  t.elim (F.pairedEnv x) (fun c => (c.val : M))

private def evalNew (x : Fin 2 → F.Carrier M) (t : Fin 2 ⊕ F.Const) : F.Carrier M :=
  t.elim x (F.constNode)

private theorem realize_old (x : Fin 2 → F.Carrier M) {f : Formula2 L} (hf : f ∈ F.formulas)
    {t : L.Term (Fin 2)} (ht : t ∈ atomTerms f) :
    t.realize (F.pairedEnv x) =
      F.evalOld x (F.tagTerm hf ht) := by
  refine (realize_termView F.noFunctions (F.pairedEnv x) t).trans ?_
  unfold tagTerm
  split <;> rename_i i hi <;> (conv_lhs => rw [hi]) <;> rfl

private theorem realize_new [Nonempty M] (x : Fin 2 → F.Carrier M) {f : Formula2 L} (hf : f ∈ F.formulas)
    {t : L.Term (Fin 2)} (ht : t ∈ atomTerms f) :
    @Language.Term.realize L (F.Carrier M) F.finiteStructure _ x t =
      F.evalNew x (F.tagTerm hf ht) := by
  refine (@realize_termView L F.noFunctions (F.Carrier M) F.finiteStructure x t).trans ?_
  unfold tagTerm
  split
  · rename_i i hi
    rw [hi]
    rfl
  · rename_i c hc
    conv_lhs => rw [hc]
    change (if h : c ∈ constants F.noFunctions F.formulas then F.constNode ⟨c, h⟩
      else nodeFor F.profile F.witness (Classical.choice ‹Nonempty M›)) =
      F.constNode ⟨c, mem_constants F.noFunctions hf ht hc⟩
    exact dif_pos _

private theorem mixed_eq (x : Fin 2 → F.Carrier M) (i : Fin 2) (c : F.Const) :
    x i = F.constNode c ↔ F.pairedEnv x i = (c.val : M) := by
  change x i = F.constNode c ↔ F.edge (x i) (x (other i)) = (c.val : M)
  constructor
  · intro hn
    rw [hn]
    exact pair_of_king_left F.profile F.witness (F.constNode_king (M := M) c)
  · intro hm
    have hp : F.profile (F.edge (x i) (x (other i))) = F.profile (F.source (x i)) :=
      pair_profile F.profile F.witness (x i) (x (other i))
    rw [hm] at hp
    have ho := F.constant_king c _ hp.symm
    exact (origin_eq_of_king F.profile F.witness (a := F.constNode c) (b := x i)
      ho.symm (F.constNode_king (M := M) c)).symm

private theorem eval_eq_iff (x : Fin 2 → F.Carrier M) (s t : Fin 2 ⊕ F.Const) :
    F.evalNew x s = F.evalNew x t ↔
      F.evalOld x s = F.evalOld x t := by
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      rcases eq_or_other j i with rfl | rfl
      · simp
      · change x i = x (other i) ↔ F.edge (x i) (x (other i)) = F.edge (x (other i)) (x (other (other i)))
        rw [other_other, pair_eq_iff]
    | inr c => exact F.mixed_eq x i c
  | inr c =>
    cases t with
    | inl i =>
      exact eq_comm.trans ((F.mixed_eq x i c).trans eq_comm)
    | inr d =>
      change F.constNode c = F.constNode d ↔
        F.source (F.constNode c) = F.source (F.constNode d)
      exact ⟨congrArg F.source, fun h =>
        origin_eq_of_king F.profile F.witness h (F.constNode_king (M := M) c)⟩

private theorem relationArg_at_const {n : ℕ} (x : Fin 2 → F.Carrier M)
    (args : Fin n → Fin 2 ⊕ F.Const) {j : Fin n} {c : F.Const}
    (hc : args j = .inr c) :
    F.relationArg (fun k => F.evalNew x (args k)) j =
      (c.val : M) := by
  have hn : F.evalNew x (args j) = F.constNode c := by rw [hc]; rfl
  rw [relationArg, hn, if_pos (F.constNode_king (M := M) c)]
  rfl

private theorem relationArg_at_var {n : ℕ} (x : Fin 2 → F.Carrier M)
    (args : Fin n → Fin 2 ⊕ F.Const) {j : Fin n} {i : Fin 2}
    (hi : args j = .inl i) :
    let ys := fun k => F.evalNew x (args k)
    F.relationArg ys j =
      if F.HasOther ys (x i) then F.edge (x i) (x (other i)) else F.source (x i) := by
  let ys := fun k => F.evalNew x (args k)
  change F.relationArg ys j = _
  have hj : ys j = x i := by simp [ys, hi, evalNew]
  by_cases hk : IsKing F.profile (F.source (x i))
  · simp [relationArg, hj, hk, pair_of_king_left F.profile F.witness hk]
  by_cases h : F.HasOther ys (x i)
  · have hout : ys h.choose = x (other i) := by
      obtain ⟨hn, hne⟩ := h.choose_spec
      cases htag : args h.choose with
      | inl k =>
        have hy : ys h.choose = x k := by
          change F.evalNew x (args h.choose) = x k
          rw [htag]
          rfl
        rcases eq_or_other k i with he | he
        · exact (hne (hy.trans (congrArg x he))).elim
        · exact hy.trans (congrArg x he)
      | inr c =>
        have hy : ys h.choose = F.constNode c := by
          change F.evalNew x (args h.choose) = F.constNode c
          rw [htag]
          rfl
        exact (hn (hy.symm ▸ F.constNode_king (M := M) c)).elim
    rw [relationArg, hj, if_neg hk, dif_pos h, hout, if_pos h]
  · rw [relationArg, hj, if_neg hk, dif_neg h, if_neg h]

/-- If an old pair label differs from the origin and its partner is absent from the tuple,
every variable position uses the same element. Its unary relation pattern is in the profile. -/
private theorem relation_agrees (x : Fin 2 → F.Carrier M) (r : F.Rel)
    (args : Fin r.val.1 → Fin 2 ⊕ F.Const) :
    Language.Structure.RelMap r.val.2
        (F.relationArg (fun j => F.evalNew x (args j))) ↔
      Language.Structure.RelMap r.val.2 (fun j => F.evalOld x (args j)) := by
  let ys := fun j => F.evalNew x (args j)
  change Language.Structure.RelMap r.val.2 (F.relationArg ys) ↔ _
  by_cases h : ∃ i : Fin 2, ¬ F.HasOther ys (x i) ∧
      F.edge (x i) (x (other i)) ≠ F.source (x i)
  · obtain ⟨i, hsingle, hpair⟩ := h
    have hne : x (other i) ≠ x i := by
      intro h
      rw [h] at hpair
      exact hpair (pair_self F.profile F.witness (x i))
    have hc : ¬ IsKing F.profile (F.source (x (other i))) := fun hc =>
      hpair (pair_of_king_right F.profile F.witness hc)
    have htag (j : Fin r.val.1) (k : Fin 2) (hj : args j = .inl k) : k = i := by
      rcases eq_or_other k i with hki | hki
      · exact hki
      · have hy : ys j = x (other i) := by simp [ys, hj, evalNew, hki]
        exact (hsingle ⟨j, hy.symm ▸ hc, fun hh => hne (hy.symm.trans hh)⟩).elim
    let pat : Fin r.val.1 → Option (F.Const) :=
      fun j => (args j).elim (fun _ => none) some
    have hnew : F.relationArg ys =
        fun j => (pat j).elim (F.source (x i)) (fun c => (c.val : M)) := by
      funext j
      cases hj : args j with
      | inl k =>
        have he := htag j k hj
        subst k
        simpa [pat, hj, hsingle, ys] using F.relationArg_at_var x args hj
      | inr c =>
        simpa [pat, hj, ys] using F.relationArg_at_const x args hj
    have hold : (fun j => F.evalOld x (args j)) =
        fun j => (pat j).elim (F.edge (x i) (x (other i))) (fun c => (c.val : M)) := by
      funext j
      cases hj : args j with
      | inl k => simp [evalOld, pairedEnv, pat, hj, htag j k hj]
      | inr c => simp [evalOld, pat, hj]
    rw [hnew, hold]
    have hp := pair_profile F.profile F.witness (x i) (x (other i))
    have hr := congrFun (congrFun (congrArg Prod.fst (congrArg Prod.snd hp)) r) pat
    exact Iff.of_eq hr.symm
  · have heq : F.relationArg ys = fun j => F.evalOld x (args j) := by
      funext j
      cases hj : args j with
      | inl i =>
        have he := F.relationArg_at_var x args hj
        change F.relationArg ys j = _ at he
        rw [he]
        simp only [evalOld, Sum.elim_inl, pairedEnv]
        split
        · rfl
        · rename_i hn
          by_contra hne
          exact h ⟨i, hn, fun hd => hne hd.symm⟩
      | inr c =>
        simpa [evalOld, hj, ys] using F.relationArg_at_const x args hj
    rw [heq]

/-- Quantified subformulas are unary observations of the element assigned to the other
variable. A false universal has its chosen counterexample on a prescribed pair. -/
private theorem realize_agrees [Nonempty M] (f : Formula2 L) (hf : subformulas f ⊆ F.formulas)
    (x : Fin 2 → F.Carrier M) :
    @Formula2.Realize L (F.Carrier M) F.finiteStructure f x ↔
      f.Realize (F.pairedEnv x) := by
  induction f generalizing x with
  | falsum => rfl
  | equal t s =>
    have hm := hf (mem_subformulas (.equal t s))
    have ht : t ∈ atomTerms (.equal t s) := by simp [atomTerms]
    have hs : s ∈ atomTerms (.equal t s) := by simp [atomTerms]
    simp only [Formula2.Realize, F.realize_new x hm ht,
      F.realize_new x hm hs, F.realize_old x hm ht,
      F.realize_old x hm hs]
    exact F.eval_eq_iff x _ _
  | rel r ts =>
    have hm := hf (mem_subformulas (.rel r ts))
    let r' : F.Rel := ⟨⟨_, r⟩, mem_relations hm⟩
    have ht (j : Fin r'.val.1) : ts j ∈ atomTerms (.rel r ts) :=
      Finset.mem_image_of_mem ts (Finset.mem_univ j)
    let args : Fin r'.val.1 → Fin 2 ⊕ F.Const :=
      fun j => F.tagTerm hm (ht j)
    have hnew : (fun j => @Language.Term.realize L (F.Carrier M) F.finiteStructure
        _ x (ts j)) = fun j => F.evalNew x (args j) :=
      funext fun j => F.realize_new x hm (ht j)
    have hold : (fun j => (ts j).realize (F.pairedEnv x)) =
        fun j => F.evalOld x (args j) :=
      funext fun j => F.realize_old x hm (ht j)
    change Language.Structure.RelMap r
        (F.relationArg (fun j => @Language.Term.realize L (F.Carrier M)
          F.finiteStructure _ x (ts j))) ↔
      Language.Structure.RelMap r (fun j => (ts j).realize (F.pairedEnv x))
    rw [hnew, hold]
    exact F.relation_agrees x r' args
  | imp f g ihf ihg =>
    have hf' : subformulas f ⊆ F.formulas := fun _ h => hf (by simp [subformulas, h])
    have hg' : subformulas g ⊆ F.formulas := fun _ h => hf (by simp [subformulas, h])
    simp only [Formula2.Realize, ihf hf' x, ihg hg' x]
  | all i f ih =>
    have hf' : subformulas f ⊆ F.formulas := fun _ h => hf (by simp [subformulas, h])
    let a := x (other i)
    let q : F.Query := (i, ⟨f, hf' (mem_subformulas f)⟩)
    have hcheck (b : F.Carrier M) :
        @Formula2.Realize L (F.Carrier M) F.finiteStructure f (Function.update x i b) ↔
          f.Realize (Function.update (fun _ => F.edge a b) i (F.edge b a)) := by
      exact (ih hf' (Function.update x i b)).trans (by rw [paired_update])
    have hprofile (b : F.Carrier M) : F.universal (F.edge a b) q ↔ F.universal (F.source a) q :=
      Iff.of_eq (congrFun (congrArg Prod.snd
        (congrArg Prod.snd (pair_profile F.profile F.witness a b))) q)
    simp only [Formula2.Realize, F.update_pairedEnv x i]
    change (∀ b, @Formula2.Realize L (F.Carrier M) F.finiteStructure f
      (Function.update x i b)) ↔ F.universal (F.edge a (x i)) q
    rw [hprofile (x i)]
    constructor
    · intro hn
      by_contra hm
      obtain ⟨b, hb₁, hb₂⟩ := pair_witness F.profile F.witness a q
      change F.edge a b = F.source a at hb₁
      change F.edge b a = F.witness (F.source a) q at hb₂
      have hh := (hcheck b).mp (hn b)
      rw [hb₁, hb₂] at hh
      exact F.witness_falsifies (F.source a) q hm hh
    · intro hm b
      exact (hcheck b).mpr ((hprofile b).mpr hm (F.edge b a))

end Fragment

private theorem realize_equiv {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]
    (g : A ≃[L] B) (f : Formula2 L) (x : Fin 2 → A) :
    f.Realize (g ∘ x) ↔ f.Realize x := by
  induction f generalizing x with
  | falsum => rfl
  | equal t s =>
    simp only [Formula2.Realize, Language.HomClass.realize_term g]
    exact g.toEquiv.injective.eq_iff
  | rel r ts =>
    simp only [Formula2.Realize, Language.HomClass.realize_term g]
    exact g.map_rel r _
  | imp f h ihf ihh => simp only [Formula2.Realize, ihf, ihh]
  | all i f ih =>
    simp only [Formula2.Realize]
    constructor
    · intro h a
      apply (ih (Function.update x i a)).mp
      rw [Function.comp_update]
      exact h (g a)
    · intro h b
      obtain ⟨a, rfl⟩ := g.toEquiv.surjective b
      change f.Realize (Function.update (g ∘ x) i (g a))
      rw [← Function.comp_update]
      exact (ih (Function.update x i a)).mpr (h a)

universe u v w

private theorem finite_model {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (noFunctions : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))) (f : Formula2 L)
    (hf : ∀ x : Fin 2 → M, f.Realize x) :
    ∃ (B : Type w) (_ : L.Structure B) (_ : Nonempty B) (_ : Finite B),
      ∀ x : Fin 2 → B, f.Realize x := by
  let F : Fragment L := ⟨noFunctions, subformulas f⟩
  let A := F.Carrier M
  have : Finite A := inferInstanceAs (Finite (Nodes F.profile F.witness))
  have : Nonempty A := ⟨nodeFor F.profile F.witness (Classical.choice ‹Nonempty M›)⟩
  let : L.Structure A := F.finiteStructure
  let g := Finite.equivFin A
  let B : Type w := ULift.{w} (Fin (Nat.card A))
  let h : A ≃ B := g.trans Equiv.ulift.symm
  let : L.Structure B := h.inducedStructure
  have : Nonempty B := ⟨h (Classical.choice ‹Nonempty A›)⟩
  have : Finite B := Finite.of_injective h.symm h.symm.injective
  refine ⟨B, inferInstance, inferInstance, inferInstance, fun x => ?_⟩
  apply (realize_equiv h.inducedStructureEquiv.symm f x).mp
  exact (F.realize_agrees f (Finset.Subset.rfl) _).mpr (hf _)

end

end OMA.P_mo_79859

theorem OMA.solution : type_of% @OMA.S_mo_79859.main := by
  intro L hL f _ ⟨M, sM, nM, hf⟩
  exact OMA.P_mo_79859.finite_model (M := M) hL f hf
