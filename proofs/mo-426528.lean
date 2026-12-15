import OMAStatements.S_mo_426528
import Mathlib

open OMA.S_mo_426528
namespace Empire

def Ed (P : ProofCircuit) (s : Switching P)
    (R : Nat → Fin P.numNodes → Fin P.numNodes → Prop) :=
  ∀ i u v, P.wires[i]? = some (u,v) → wireActive P s i = true → R i u v

def Good (P : ProofCircuit) : Prop :=
  ∀ s : Switching P,
  (∀ i, P.wires.length ≤ i → wireActive P s i = true) ∧
  (∀ f : Fin P.numNodes → Prop, Ed P s (fun _ x y => f x = f y) → ∀ x y, f x = f y) ∧
  (∀ d : Nat → Bool, ∃ f : Fin P.numNodes → Bool, Ed P s (fun i x y => (f x ^^ f y) = d i))

variable {P : ProofCircuit} {s : Switching P}

lemma flipColor (h : Good P) (s : Switching P) (d : Nat → Bool)
    (x : Fin P.numNodes) (b : Bool) :
    ∃ f : Fin P.numNodes → Bool, Ed P s (fun i u v => (f u ^^ f v) = d i) ∧ f x = b := by
  obtain ⟨f,hf⟩ := (h s).2.2 d
  refine ⟨fun y => (f y ^^ f x) ^^ b, ?_, by simp⟩
  intro i u v e a
  rw [← hf i u v e a]
  dsimp only
  cases f u <;> cases f v <;> cases f x <;> cases b <;> rfl

lemma along {N} {w : List (Fin N × Fin N)} {a : Nat → Bool}
    {x y t} (h : EdgeWalk w a x y t) {α : Type} (f : Fin N → α)
    (hf : ∀ i u v, i ∈ t → w[i]? = some (u,v) → a i = true → f u = f v) :
    f x = f y := by
  induction h with
  | nil => rfl
  | @step u v z i t ha he _ ih =>
    refine Eq.trans ?_ (ih (fun j p q hj => hf j p q (List.mem_cons_of_mem _ hj)))
    exact he.elim (fun e => hf i u v (by simp) e ha) (fun e => (hf i v u (by simp) e ha).symm)

lemma net (h : Good P) : NetCriterion P := by
  intro s
  constructor
  · intro x y
    let f := fun z => Reachable P.wires (wireActive P s) z y
    have e : Ed P s (fun _ u v => f u = f v) := by
      intro i u v he ha
      apply propext
      constructor
      · rintro ⟨t,ht⟩
        exact ⟨_, .step ha (.inr he) ht⟩
      · rintro ⟨t,ht⟩
        exact ⟨_, .step ha (.inl he) ht⟩
    exact ((h s).2.1 f e x y).mpr ⟨[], .nil y⟩
  · intro x t hn hd hw
    generalize hy : x = y at hw
    cases hw with
    | nil => contradiction
    | @step u v z i t ha he ht =>
      obtain ⟨f,hf⟩ := (h s).2.2 (fun j => decide (i = j))
      have eq := along ht f (by
        intro j p q hj e a
        have ne : i ≠ j := by rintro rfl; exact (List.nodup_cons.mp hd).1 hj
        simpa [ne] using hf j p q e a)
      subst y
      rcases he with e | e
      · simpa [eq] using hf i _ _ e ha
      · simpa [eq] using hf i _ _ e ha

def All {α : Type} (w : List (α × α)) (R : Nat → α → α → Prop) :=
  ∀ i u v, w[i]? = some (u,v) → R i u v

lemma app {α : Type} (w z : List (α × α)) (R : Nat → α → α → Prop) :
    All (w ++ z) R ↔ All w R ∧ All z (fun i => R (w.length + i)) := by
  constructor
  · intro h
    constructor
    · intro i u v e
      apply h
      rw [List.getElem?_append_left, e]
      exact List.getElem?_eq_some_iff.mp e |>.choose
    · intro i u v e
      apply h
      simpa [List.getElem?_append_right] using e
  · rintro ⟨h,k⟩ i u v e
    by_cases hi : i < w.length
    · rw [List.getElem?_append_left hi] at e
      exact h i u v e
    · rw [List.getElem?_append_right (by omega)] at e
      simpa [Nat.add_sub_of_le (by omega : w.length ≤ i)] using k _ u v e

lemma mapped {α β : Type} (w : List (α × α)) (f : α → β) (R : Nat → β → β → Prop) :
    All (w.map fun e => (f e.1,f e.2)) R ↔ All w (fun i x y => R i (f x) (f y)) := by
  unfold All
  simp only [List.getElem?_map, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
  grind

lemma cons {α : Type} (u v : α) (w : List (α × α)) (R : Nat → α → α → Prop) :
    All ((u,v)::w) R ↔ R 0 u v ∧ All w (fun i => R (i+1)) := by
  constructor
  · intro h
    exact ⟨h 0 u v rfl, fun i => h (i+1)⟩
  · rintro ⟨h,k⟩ (_|i) a b e
    · simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact h
    · exact k i a b e

lemma empty {α : Type} (R : Nat → α → α → Prop) : All [] R := by simp [All]

lemma ed (P : ProofCircuit) (s : Switching P) (R) :
    Ed P s R ↔ All P.wires (fun i x y => wireActive P s i = true → R i x y) := Iff.rfl

lemma sumAll {m n} (F : Fin (m+n) → Prop) :
    (∀ x, F x) ↔ (∀ x, F (Fin.castAdd n x)) ∧ (∀ y, F (Fin.natAdd m y)) := by
  exact ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h x => Fin.addCases h.1 h.2 x⟩

lemma lastAll {m} (F : Fin (m+1) → Prop) :
    (∀ x, F x) ↔ (∀ x : Fin m, F x.castSucc) ∧ F (Fin.last m) := by
  exact ⟨fun h => ⟨fun _ => h _, h _⟩, fun h x => Fin.lastCases h.2 h.1 x⟩

def On (P : ProofCircuit) (s : Switching P) (i : Nat) (x : Fin P.numNodes) :=
  P.kind x = .sw → i ≠ (if s x then P.swLeft x else P.swRight x)

lemma active (P : ProofCircuit) (s : Switching P) (i) :
    wireActive P s i = true ↔ ∀ x, On P s i x := by
  simp only [wireActive, List.all_eq_true, List.mem_finRange, forall_const, On]
  apply forall_congr'
  intro x
  cases P.kind x <;> cases s x <;> simp

variable {Q : ProofCircuit}

def Both (P Q : ProofCircuit) (s : Switching P) (t : Switching Q) (i : Nat) :=
  wireActive P s i = true ∧
  ∀ y, Q.kind y = .sw → i ≠ P.wires.length + (if t y then Q.swLeft y else Q.swRight y)

lemma bothL {t : Switching Q} {i} (hi : i < P.wires.length) :
    Both P Q s t i ↔ wireActive P s i = true := by
  exact and_iff_left_of_imp (fun _ _ _ => by omega)

lemma bothR (h : Good P) (t : Switching Q) (i) :
    Both P Q s t (P.wires.length + i) ↔ wireActive Q t i = true := by
  simp [Both, (h s).1 _ (Nat.le_add_right _ _), active Q, On]

lemma cutAct (u : Fin P.numNodes) (v : Fin Q.numNodes)
    (s : Switching (cutCircuit P Q u v)) (i) :
    wireActive (cutCircuit P Q u v) s i = true ↔
    Both P Q (fun x => s (Fin.castAdd _ x)) (fun y => s (Fin.natAdd _ y)) i := by
  erw [active, sumAll]
  simp [On, cutCircuit, Both, active, apply_ite (P.wires.length + ·)]

lemma joinAct (u : Fin P.numNodes) (v : Fin Q.numNodes)
    (s : Switching (joinNonSwCircuit P Q u v)) (i) :
    wireActive (joinNonSwCircuit P Q u v) s i = true ↔
    Both P Q (fun x => s (Fin.castAdd _ x).castSucc)
      (fun y => s (Fin.natAdd _ y).castSucc) i := by
  erw [active, lastAll, sumAll]
  simp [On, joinNonSwCircuit, Both, active, apply_ite (P.wires.length + ·)]

lemma swAct (u v : Fin P.numNodes) (s : Switching (addSwCircuit P u v)) (i) :
    wireActive (addSwCircuit P u v) s i = true ↔
    wireActive P (fun x => s x.castSucc) i = true ∧
    i ≠ (if s (Fin.last _) then P.wires.length else P.wires.length + 1) := by
  erw [active, lastAll]
  simp [active, On, addSwCircuit]

lemma restrictAll {α : Type} (P : ProofCircuit) (s : Switching P)
    (A : Nat → Prop) (h : ∀ i, i < P.wires.length → (A i ↔ wireActive P s i = true))
    (f : Fin P.numNodes → α) (R : Nat → α → α → Prop) :
    All (P.wires.map fun e => (f e.1,f e.2)) (fun i x y => A i → R i x y) ↔
      Ed P s (fun i x y => R i (f x) (f y)) := by
  rw [mapped]
  constructor <;> intro k i u v e a <;> apply k i u v e
  · exact (h i (List.getElem?_eq_some_iff.mp e).choose).mpr a
  · exact (h i (List.getElem?_eq_some_iff.mp e).choose).mp a

lemma parts {α : Type} (h : Good P) (s : Switching P) (t : Switching Q)
    (f : Fin P.numNodes → α) (g : Fin Q.numNodes → α) (R : Nat → α → α → Prop) :
    All (P.wires.map (fun e => (f e.1,f e.2)) ++ Q.wires.map (fun e => (g e.1,g e.2)))
      (fun i x y => Both P Q s t i → R i x y) ↔
    Ed P s (fun i x y => R i (f x) (f y)) ∧
    Ed Q t (fun i x y => R (P.wires.length+i) (g x) (g y)) := by
  rw [app, List.length_map]
  exact and_congr (restrictAll P s _ (fun _ hi => bothL hi) f R)
    (restrictAll Q t _ (fun i _ => bothR h t i) g (fun i => R (P.wires.length+i)))

lemma cutEd (h : Good P) (k : Good Q) (u : Fin P.numNodes) (v : Fin Q.numNodes)
    (s : Switching (cutCircuit P Q u v)) (R) :
    Ed (cutCircuit P Q u v) s R ↔
    (Ed P (fun x => s (Fin.castAdd _ x)) (fun i x y => R i (Fin.castAdd _ x) (Fin.castAdd _ y)) ∧
     Ed Q (fun x => s (Fin.natAdd _ x)) (fun i x y => R (P.wires.length+i) (Fin.natAdd _ x) (Fin.natAdd _ y))) ∧
    R (P.wires.length+Q.wires.length) (Fin.castAdd _ u) (Fin.natAdd _ v) := by
  rw [ed]
  simp only [cutAct]
  unfold cutCircuit
  refine (app _ _ _).trans (and_congr (parts h _ _ (Fin.castAdd _) (Fin.natAdd _) R) ?_)
  simp [cons, empty, bothR h, (k _).1 _ le_rfl]
  rfl

lemma joinEd (h : Good P) (k : Good Q) (u : Fin P.numNodes) (v : Fin Q.numNodes)
    (s : Switching (joinNonSwCircuit P Q u v)) (R) :
    Ed (joinNonSwCircuit P Q u v) s R ↔
    (Ed P (fun x => s (Fin.castAdd _ x).castSucc)
       (fun i x y => R i (Fin.castAdd _ x).castSucc (Fin.castAdd _ y).castSucc) ∧
     Ed Q (fun x => s (Fin.natAdd _ x).castSucc)
       (fun i x y => R (P.wires.length+i) (Fin.natAdd _ x).castSucc (Fin.natAdd _ y).castSucc)) ∧
    R (P.wires.length+Q.wires.length) (Fin.castAdd _ u).castSucc (Fin.last _) ∧
    R (P.wires.length+Q.wires.length+1) (Fin.natAdd _ v).castSucc (Fin.last _) := by
  rw [ed]
  simp only [joinAct]
  unfold joinNonSwCircuit
  refine (app _ _ _).trans (and_congr (parts h _ _ (fun x => (Fin.castAdd _ x).castSucc)
    (fun y => (Fin.natAdd _ y).castSucc) R) ?_)
  simp [cons, empty, Nat.add_assoc, bothR h, (k _).1 _ le_rfl, (k _).1 _ (Nat.le_succ _)]
  rfl

lemma swEd (h : Good P) (u v : Fin P.numNodes)
    (s : Switching (addSwCircuit P u v)) (R) :
    Ed (addSwCircuit P u v) s R ↔
    Ed P (fun x => s x.castSucc) (fun i x y => R i x.castSucc y.castSucc) ∧
    R (if s (Fin.last _) then P.wires.length+1 else P.wires.length)
      (if s (Fin.last _) then v.castSucc else u.castSucc) (Fin.last _) := by
  rw [ed]
  simp only [swAct]
  unfold addSwCircuit
  refine (app _ _ _).trans (and_congr (restrictAll P _ _ ?_ Fin.castSucc R) ?_)
  · intro i hi
    exact and_iff_left (by split <;> omega)
  · cases e : s (Fin.last P.numNodes) <;>
      simp [cons, empty, (h _).1 _ le_rfl, (h _).1 _ (Nat.le_succ _)] <;> rfl

lemma tailBoth (h : Good P) (k : Good Q) (t : Switching Q) {i}
    (hi : P.wires.length + Q.wires.length ≤ i) : Both P Q s t i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show P.wires.length ≤ i by omega)
  exact (bothR h t j).mpr ((k t).1 _ (by omega))

def merge {m n} (f : Fin m → Bool) (g : Fin n → Bool) : Fin (m+n) → Bool :=
  Fin.addCases f g

def extend {m} (f : Fin m → Bool) (b : Bool) : Fin (m+1) → Bool :=
  Fin.lastCases b f

lemma cutGood (h : Good P) (k : Good Q) (u : Fin P.numNodes) (v : Fin Q.numNodes) :
    Good (cutCircuit P Q u v) := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    apply (cutAct _ _ _ _).mpr
    simp [cutCircuit] at hi
    exact tailBoth h k _ (by omega)
  · intro f hf
    obtain ⟨⟨a,b⟩,c⟩ := (cutEd h k _ _ _ _).mp hf
    have e : ∀ x : Fin (P.numNodes + Q.numNodes), f x = f (Fin.castAdd _ u) := by
      rw [sumAll]
      exact ⟨fun x => (h _).2.1 _ a x u, fun y => ((k _).2.1 _ b y v).trans c.symm⟩
    exact fun x y => (e x).trans (e y).symm
  · intro d
    obtain ⟨f,a,b⟩ := flipColor h (fun x => s (Fin.castAdd _ x)) d u false
    obtain ⟨g,c,e⟩ := flipColor k (fun x => s (Fin.natAdd _ x))
      (fun i => d (P.wires.length+i)) v (d (P.wires.length+Q.wires.length))
    refine ⟨merge f g, (cutEd h k _ _ _ _).mpr ?_⟩
    simpa [merge,b,e] using And.intro a c

lemma joinGood (h : Good P) (k : Good Q) (u : Fin P.numNodes) (v : Fin Q.numNodes) :
    Good (joinNonSwCircuit P Q u v) := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    apply (joinAct _ _ _ _).mpr
    simp [joinNonSwCircuit] at hi
    exact tailBoth h k _ (by omega)
  · intro f hf
    obtain ⟨⟨a,b⟩,c,d⟩ := (joinEd h k _ _ _ _).mp hf
    have e : ∀ x : Fin (P.numNodes + Q.numNodes + 1), f x = f (Fin.last _) := by
      rw [lastAll]
      exact ⟨(sumAll (fun x => f x.castSucc = f (Fin.last _))).mpr ⟨fun x => ((h _).2.1 _ a x u).trans c,
        fun y => ((k _).2.1 _ b y v).trans d⟩, rfl⟩
    exact fun x y => (e x).trans (e y).symm
  · intro d
    obtain ⟨f,a,b⟩ := flipColor h (fun x => s (Fin.castAdd _ x).castSucc) d u
      (d (P.wires.length+Q.wires.length))
    obtain ⟨g,c,e⟩ := flipColor k (fun x => s (Fin.natAdd _ x).castSucc)
      (fun i => d (P.wires.length+i)) v (d (P.wires.length+Q.wires.length+1))
    refine ⟨extend (merge f g) false, (joinEd h k _ _ _ _).mpr ?_⟩
    simpa [extend,merge,b,e,-Fin.castSucc_natAdd] using And.intro a c

lemma swGood (h : Good P) (u v : Fin P.numNodes) :
    Good (addSwCircuit P u v) := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    apply (swAct _ _ _ _).mpr
    simp [addSwCircuit] at hi
    exact ⟨(h _).1 i (by omega), by split <;> omega⟩
  · intro f hf
    obtain ⟨a,b⟩ := (swEd h _ _ _ _).mp hf
    have e : ∀ x : Fin (P.numNodes + 1), f x = f (Fin.last _) := by
      rw [lastAll]
      refine ⟨fun x => ?_, rfl⟩
      by_cases hs : s (Fin.last P.numNodes) = true
      · erw [if_pos hs] at b
        exact ((h _).2.1 _ a x v).trans b
      · erw [if_neg hs] at b
        exact ((h _).2.1 _ a x u).trans b
    exact fun x y => (e x).trans (e y).symm
  · intro d
    obtain ⟨f,a⟩ := (h (fun x => s x.castSucc)).2.2 d
    let z := if s (Fin.last _) then v else u
    let i := if s (Fin.last _) then P.wires.length+1 else P.wires.length
    refine ⟨extend f (f z ^^ d i), (swEd h _ _ _ _).mpr ?_⟩
    cases e : s (Fin.last P.numNodes) <;> simpa [extend,z,i,e] using a

lemma sound {A} (d : NonPlanarDeriv A) : Good A.circuit := by
  induction d with
  | comp i o =>
    intro s
    refine ⟨fun _ _ => ?_, fun f _ x y => congrArg f ?_, fun _ => ⟨fun _ => false, ?_⟩⟩
    · rw [active]; intro x; simp [On, compTwoSided]
    · exact Subsingleton.elim (α := Fin 1) x y
    · rw [ed]; exact empty _
  | tensorI _ _ _ _ _ _ _ _ _ _ _ h k
  | parE _ _ _ _ _ _ _ _ _ _ _ h k => exact joinGood h k _ _
  | parI _ _ _ _ _ _ _ _ h
  | tensorE _ _ _ _ _ _ _ _ h => exact swGood h _ _
  | cut _ _ _ _ _ _ _ _ _ _ _ h k => exact cutGood h k _ _

lemma embed {A} (d : PlanarDeriv A) : Nonempty (NonPlanarDeriv A) := by
  induction d with
  | comp i o => exact ⟨.comp i o⟩
  | tensorI _ _ l a b r e f n h k =>
    simpa only [List.map_nil, List.nil_append, List.append_nil] using Nonempty.intro (NonPlanarDeriv.tensorI h.some k.some l [] a [] r b e f n)
  | parE _ _ l a b r e f n h k =>
    simpa only [List.map_nil, List.nil_append, List.append_nil] using Nonempty.intro (NonPlanarDeriv.parE h.some k.some l [] a [] r b e f n)
  | parI _ l r a b e n h =>
    simpa only [List.map_nil, List.nil_append, List.append_nil] using Nonempty.intro (NonPlanarDeriv.parI h.some l [] r a b (by simpa using e) n)
  | tensorE _ l r a b e n h =>
    simpa only [List.map_nil, List.nil_append, List.append_nil] using Nonempty.intro (NonPlanarDeriv.tensorE h.some l [] r a b (by simpa using e) n)
  | cutLR _ _ l a b r e f g h k =>
    simpa only [List.map_nil, List.nil_append, List.append_nil, cutCircuit] using Nonempty.intro (NonPlanarDeriv.cut h.some k.some l [] a [] r b e f g)
  | cutRL _ _ a r l b e f g h k =>
    simpa only [List.map_nil, List.nil_append, List.append_nil, cutCircuit] using Nonempty.intro (NonPlanarDeriv.cut h.some k.some [] r a l [] b e f g)
  | cutTop _ _ a l r b e f g h k =>
    simpa only [List.map_nil, List.nil_append, List.append_nil, cutCircuit] using Nonempty.intro (NonPlanarDeriv.cut h.some k.some [] [] a l r b e f g)
  | cutBot _ _ l r a b e f g h k =>
    simpa only [List.map_nil, List.nil_append, List.append_nil, cutCircuit] using Nonempty.intro (NonPlanarDeriv.cut h.some k.some l r a [] [] b e f g)

variable {A B : TwoSidedCircuit}

lemma single (d : PlanarDeriv A) (hn : A.circuit.numNodes = 1) (x : Fin A.circuit.numNodes) :
    A.compIn x = A.inputs.map PortRef.label ∧ A.compOut x = A.outputs.map PortRef.label := by
  cases d with
  | comp i o => simp [compTwoSided, Function.comp_def]
  | tensorI _ _ _ a b | parE _ _ _ a b
  | cutLR _ _ _ a b | cutRL _ _ a _ _ b
  | cutTop _ _ a _ _ b | cutBot _ _ _ _ a b =>
    have := a.node.isLt
    have := b.node.isLt
    simp only [cutCircuit, joinNonSwCircuit] at hn
    omega
  | parI _ _ _ a | tensorE _ _ _ a =>
    have := a.node.isLt
    simp only [addSwCircuit] at hn
    omega

def Possible (o i : List Nat) :=
  ∃ x, x ∈ o ∧ x ∈ i ∧ (o.head? = some x ∨ o.getLast? = some x ∨ i = [x])

lemma noCut (d : PlanarDeriv A) (e : PlanarDeriv B)
    (a : PortRef A.circuit.numNodes) (b : PortRef B.circuit.numNodes)
    (h : Possible (A.outputs.map PortRef.label) (B.inputs.map PortRef.label))
    (ins outs : List (PortRef (A.circuit.numNodes+B.circuit.numNodes))) :
    ¬ RealizesTarget ⟨cutCircuit A.circuit B.circuit a.node b.node,ins,outs,
      cutCompSig A.compIn B.compIn, cutCompSig A.compOut B.compOut⟩ := by
  rintro ⟨n,_,_,i,j,ne,ii,io,ji,jo⟩
  simp only [cutCircuit] at n i j ne ii io ji jo
  have ha := a.node.isLt
  have hb := b.node.isLt
  have na : A.circuit.numNodes = 1 := by omega
  have nb : B.circuit.numNodes = 1 := by omega
  have ax := single d na a.node
  have bx := single e nb b.node
  have splitNodes : ∀ x : Fin (A.circuit.numNodes+B.circuit.numNodes),
      x = Fin.castAdd _ a.node ∨ x = Fin.natAdd _ b.node := by
    intro x
    simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega
  rw [← ax.2, ← bx.1] at h
  rcases splitNodes i with rfl | rfl <;> rcases splitNodes j with rfl | rfl <;>
    simp [cutCompSig] at ne ii io ji jo
  · rw [io,ji] at h
    simp [Possible] at h
  · rw [jo,ii] at h
    simp [Possible] at h

lemma impossible (d : PlanarDeriv A) : ¬ RealizesTarget A := by
  cases d with
  | comp => simp [RealizesTarget, compTwoSided]
  | tensorI _ _ _ a b | parE _ _ _ a b =>
    intro h
    have := a.node.isLt
    have := b.node.isLt
    have n := h.1
    simp only [joinNonSwCircuit] at n
    omega
  | parI _ _ _ a | tensorE _ _ _ a =>
    intro h
    have hk := h.2.1 (Fin.last _)
    simp [addSwCircuit] at hk
  | cutLR d e _ a b _ i j h
  | cutRL d e a _ _ b i j h
  | cutTop d e a _ _ b i j h
  | cutBot d e _ _ a b i j h =>
    apply noCut d e a b
    rw [i,j]
    exact ⟨a.label, by simp, by simp [h], by simp [h]⟩

lemma exampleDeriv : Nonempty (NonPlanarDeriv planarCounterex) := by
  exact ⟨.cut (.comp [0] [1,2,3]) (.comp [4,2,5] [6])
    [⟨1,⟨0,by decide⟩⟩] [⟨3,⟨0,by decide⟩⟩] ⟨2,⟨0,by decide⟩⟩
    [⟨4,⟨0,by decide⟩⟩] [⟨5,⟨0,by decide⟩⟩] ⟨2,⟨0,by decide⟩⟩ rfl rfl rfl⟩

lemma witnessEd (s : Fin 4 → Bool) (R : Nat → Fin 4 → Fin 4 → Prop) :
    Ed empireWitness s R ↔
      (s 1 = false → R 0 0 1) ∧ (s 1 = true → R 1 2 1) ∧
      (s 3 = false → R 2 1 3) ∧ (s 3 = true → R 3 2 3) ∧ R 4 0 2 := by
  erw [ed]
  unfold empireWitness
  simp only [cons, empty, wireActive, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil, List.all_cons, List.all_nil]
  cases a : s 1 <;> cases b : s 3 <;> simp [Fin.reduceFinMk, a,b]

lemma witnessGood : Good empireWitness := by
  intro s
  change Fin 4 → Bool at s
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change 5 ≤ i at hi
    erw [active]
    intro x
    change Fin 4 at x
    fin_cases x <;> simp [On, empireWitness] <;> split <;> omega
  · intro f hf
    change Fin 4 → Prop at f
    have e := (witnessEd s (fun _ x y => f x = f y)).mp hf
    have all : ∀ x : Fin 4, f x = f 0 := by
      intro x
      fin_cases x <;> simp [Fin.reduceFinMk] <;> grind
    exact fun x y => (all x).trans (all y).symm
  · intro d
    let a := if s 1 then d 4 ^^ d 1 else d 0
    let b := if s 3 then d 4 ^^ d 3 else a ^^ d 2
    let f : Fin 4 → Bool := ![false,a,d 4,b]
    refine ⟨f, (witnessEd s (fun i x y => (f x ^^ f y) = d i)).mpr ?_⟩
    cases e : s 1 <;> cases g : s 3 <;> simp [f,a,b,e,g]
    cases d 4 <;> cases d 1 <;> cases d 2 <;> rfl

lemma outside : ¬ SwitchingEmpire empireWitness ⟨1,by decide⟩ ⟨3,by decide⟩ := by
  intro h
  obtain ⟨t,ht⟩ := h (fun _ => false)
  let f : Fin 4 → Bool := ![false,false,false,true]
  have e : Ed empireWitness (fun _ => false) (fun i x y => i ≠ 2 → f x = f y) :=
    (witnessEd _ _).mpr (by simp [f])
  have z := along ht f (by
    intro i u v _ he ha
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ha
    exact e i u v he a (of_decide_eq_true b))
  exact Bool.false_ne_true z

lemma forget {x y : Fin P.numNodes} {t}
    (c : Fin P.numNodes)
    (h : EdgeWalk P.wires (fun i => wireActive P s i && decide (i ≠ P.swMain c)) x y t) :
    EdgeWalk P.wires (fun i => decide (i ≠ P.swMain c)) x y t := by
  induction h with
  | nil => exact .nil _
  | step a e _ ih => exact .step (Bool.and_eq_true_iff.mp a).2 e ih

end Empire

open Empire

theorem OMA.solution : type_of% @OMA.S_mo_426528.main := by
  refine ⟨?_, ⟨net witnessGood, rfl, ?_, outside⟩,
    fun _ h => embed h.some, fun _ h => net (sound h.some),
    net (sound exampleDeriv.some), ?_, exampleDeriv, fun _ h d => impossible d.some h⟩
  · intro P c
    refine ⟨fun _ => ⟨[], .nil _⟩, ?_, fun _ _ h v hv s => h s v hv⟩
    intro v h
    obtain ⟨t,ht⟩ := h (fun _ => false)
    exact ⟨t, Empire.forget c ht⟩
  · exact ⟨[1,3], .step (v := ⟨2,by decide⟩) rfl (.inr rfl)
      (.step rfl (.inl rfl) (.nil _))⟩
  · exact ⟨rfl, by intro i; unfold planarCounterex cutCircuit; dsimp; split <;> rfl,
      rfl, ⟨0,by decide⟩, ⟨1,by decide⟩, by decide, rfl, rfl, rfl, rfl⟩
