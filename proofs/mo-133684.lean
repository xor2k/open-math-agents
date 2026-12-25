import OMAStatements.S_mo_133684

/-!
# A theory of ordinal numbers extending arithmetic that interprets ZF* + V = OD

Source: https://mathoverflow.net/questions/133684
Credit: @Kay0k1
-/

namespace Mo133684

open OMA.S_mo_133684 Function

/-! ### Uniformly definable relations -/

/-- The assignment with `x` in front of `e`. -/
def cons {M : Type} (x : M) (e : ℕ → M) : ℕ → M
  | 0 => x
  | n + 1 => e n

lemma upd_cons {M : Type} (x q : M) (e : ℕ → M) : update (cons x e) 0 q = cons q e := by
  funext n
  cases n with
  | zero => simp [cons]
  | succ n => simp [cons]

/-- A bound for the variables of a formula. -/
def bd : SetFm → ℕ
  | .atom p => max p.1 p.2 + 1
  | .eq i j => max i j + 1
  | .neg φ => bd φ
  | .and φ ψ => max (bd φ) (bd ψ)
  | .all _ φ => bd φ

lemma sat_congr {M : Type} (E : M → M → Prop) (φ : SetFm) :
    ∀ e e' : ℕ → M, (∀ n < bd φ, e n = e' n) → (Sat (mem E) φ e ↔ Sat (mem E) φ e') := by
  induction φ with
  | atom p =>
    intro e e' h
    have h1 : bd (.atom p) = max p.1 p.2 + 1 := rfl
    show E (e p.1) (e p.2) ↔ E (e' p.1) (e' p.2)
    rw [h _ (by omega), h _ (by omega)]
  | eq i j =>
    intro e e' h
    have h1 : bd (.eq i j) = max i j + 1 := rfl
    show e i = e j ↔ e' i = e' j
    rw [h _ (by omega), h _ (by omega)]
  | neg φ ih => exact fun e e' h => not_congr (ih e e' h)
  | and φ ψ ih ih' =>
    intro e e' h
    have h1 : bd (.and φ ψ) = max (bd φ) (bd ψ) := rfl
    exact and_congr (ih e e' fun n hn => h n (by omega)) (ih' e e' fun n hn => h n (by omega))
  | all i φ ih =>
    intro e e' h
    refine forall_congr' fun x => ih _ _ fun n hn => ?_
    rw [update_apply, update_apply, h n hn]

/-- Substitution of variables. -/
lemma ren (φ : SetFm) : ∀ σ : ℕ → ℕ, ∃ φ' : SetFm, ∀ (M : Type) (E : M → M → Prop) (e : ℕ → M),
    Sat (mem E) φ' e ↔ Sat (mem E) φ (e ∘ σ) := by
  induction φ with
  | atom p => exact fun σ => ⟨.atom (σ p.1, σ p.2), fun _ _ _ => Iff.rfl⟩
  | eq i j => exact fun σ => ⟨.eq (σ i) (σ j), fun _ _ _ => Iff.rfl⟩
  | neg φ ih =>
    intro σ
    obtain ⟨φ', h⟩ := ih σ
    exact ⟨.neg φ', fun M E e => not_congr (h M E e)⟩
  | and φ ψ ih ih' =>
    intro σ
    obtain ⟨φ', h⟩ := ih σ
    obtain ⟨ψ', h'⟩ := ih' σ
    exact ⟨.and φ' ψ', fun M E e => and_congr (h M E e) (h' M E e)⟩
  | all i φ ih =>
    intro σ
    obtain ⟨k, hk⟩ : ∃ k, ∀ n < bd φ, σ n ≠ k := by
      refine ⟨(Finset.range (bd φ)).sup σ + 1, fun n hn h => ?_⟩
      have := Finset.le_sup (f := σ) (Finset.mem_range.2 hn)
      omega
    obtain ⟨φ', h⟩ := ih (update σ i k)
    refine ⟨.all k φ', fun M E e => forall_congr' fun x => (h M E _).trans ?_⟩
    refine sat_congr E φ _ _ fun n hn => ?_
    by_cases hi : n = i
    · subst hi; simp
    · simp [hi, hk n hn]

abbrev Rl := ∀ M : Type, (M → M → Prop) → (ℕ → M) → Prop

/-- The relation is defined by one formula in all structures. -/
def D (R : Rl) : Prop := ∃ φ : SetFm, ∀ M E e, Sat (mem E) φ e ↔ R M E e

abbrev R1 := ∀ M : Type, (M → M → Prop) → M → Prop
abbrev R2 := ∀ M : Type, (M → M → Prop) → M → M → Prop
abbrev R3 := ∀ M : Type, (M → M → Prop) → M → M → M → Prop

abbrev D1 (P : R1) : Prop := ∀ i, D fun M E e => P M E (e i)
abbrev D2 (P : R2) : Prop := ∀ i j, D fun M E e => P M E (e i) (e j)
abbrev D3 (P : R3) : Prop := ∀ i j k, D fun M E e => P M E (e i) (e j) (e k)

variable {R Q : Rl}

lemma dC (h : D R) (h' : ∀ M E e, R M E e ↔ Q M E e) : D Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun M E e => (hφ M E e).trans (h' M E e)⟩

lemma dR (h : D R) (σ : ℕ → ℕ) : D fun M E e => R M E (e ∘ σ) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', h'⟩ := ren φ σ
  exact ⟨φ', fun M E e => (h' M E e).trans (hφ M E _)⟩

lemma mk1 {P : R1} (h : D fun M E e => P M E (e 0)) : D1 P := fun i =>
  dR h (fun _ => i)
lemma mk2 {P : R2} (h : D fun M E e => P M E (e 0) (e 1)) : D2 P := fun i j =>
  dR h (cons i fun _ => j)
lemma mk3 {P : R3} (h : D fun M E e => P M E (e 0) (e 1) (e 2)) : D3 P := fun i j k =>
  dR h (cons i (cons j fun _ => k))

lemma dMem (i j : ℕ) : D fun _ E e => E (e i) (e j) := ⟨.atom (i, j), fun _ _ _ => Iff.rfl⟩
lemma dEq (i j : ℕ) : D fun _ _ e => e i = e j := ⟨.eq i j, fun _ _ _ => Iff.rfl⟩

lemma dNot (h : D R) : D fun M E e => ¬ R M E e := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.neg φ, fun M E e => not_congr (hφ M E e)⟩

lemma dAnd (h : D R) (h' : D Q) : D fun M E e => R M E e ∧ Q M E e := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨.and φ ψ, fun M E e => and_congr (hφ M E e) (hψ M E e)⟩

lemma dOr (h : D R) (h' : D Q) : D fun M E e => R M E e ∨ Q M E e :=
  dC (dNot (dAnd (dNot h) (dNot h'))) fun _ _ _ => by tauto

lemma dImp (h : D R) (h' : D Q) : D fun M E e => R M E e → Q M E e :=
  dC (dNot (dAnd h (dNot h'))) fun _ _ _ => by tauto

lemma dIff (h : D R) (h' : D Q) : D fun M E e => (R M E e ↔ Q M E e) :=
  dC (dAnd (dImp h h') (dImp h' h)) fun _ _ _ => by tauto

/-- Quantifiers: the new variable has number `0`, and the other numbers are shifted. -/
lemma dAll (h : D R) : D fun M E e => ∀ x, R M E (cons x e) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', h'⟩ := ren φ (cons (bd φ) id)
  refine ⟨.all (bd φ) φ', fun M E e => forall_congr' fun x => ((h' M E _).trans ?_).trans
    (hφ M E _)⟩
  refine sat_congr E φ _ _ fun n hn => ?_
  cases n with
  | zero => simp [cons]
  | succ n =>
    have h1 : n ≠ bd φ := by omega
    simp [cons, h1]

lemma dEx (h : D R) : D fun M E e => ∃ x, R M E (cons x e) :=
  dC (dNot (dAll (dNot h))) fun _ _ _ => by push Not; rfl

/-! ### Set theory in an arbitrary model of ZF -/

section

variable {M : Type} (E : M → M → Prop)

/-- The class `X` is definable with parameters. -/
def Cl (X : M → Prop) : Prop := ∃ (φ : SetFm) (e : ℕ → M), ∀ q, Sat (mem E) φ (cons q e) ↔ X q

def Emp (z : M) : Prop := ∀ x, ¬ E x z
def IsS (x s : M) : Prop := ∀ q, E q s ↔ E q x ∨ q = x
def IsP (x y p : M) : Prop := ∀ q, E q p ↔ q = x ∨ q = y
def OP (x y z : M) : Prop := ∃ u v, IsP E x x u ∧ IsP E x y v ∧ IsP E u v z
def In (f i x : M) : Prop := ∃ z, OP E i x z ∧ E z f
/-- `a` is a finite ordinal. -/
def Nt (a : M) : Prop := Ord E a ∧ ∀ b, E b a ∨ b = a → Emp E b ∨ ∃ c, IsS E c b

/-- `f` is the recursion with start `B` and step `H` up to `b`. -/
def Ap (B : M → Prop) (H : M → M → Prop) (f b : M) : Prop :=
  (∀ z, Emp E z → ∀ x, In E f z x ↔ B x) ∧
    ∀ i, E i b → ∀ j, IsS E i j → ∀ y, In E f j y ↔ ∃ x, In E f i x ∧ H x y

def Rec (B : M → Prop) (H : M → M → Prop) (b c : M) : Prop := ∃ f, Ap E B H f b ∧ In E f b c

def Add (a b c : M) : Prop := Rec E (fun x => x = a) (IsS E) b c
def Mul (a b c : M) : Prop := Rec E (Emp E) (fun x y => Add E x a y) b c

end

lemma dEmp : D1 fun _ E z => Emp E z := mk1 (dC (dAll (dNot (dMem 0 1))) fun _ _ _ => Iff.rfl)
lemma dS : D2 fun _ E x s => IsS E x s :=
  mk2 (dC (dAll (dIff (dMem 0 2) (dOr (dMem 0 1) (dEq 0 1)))) fun _ _ _ => Iff.rfl)
lemma dP : D3 fun _ E x y p => IsP E x y p :=
  mk3 (dC (dAll (dIff (dMem 0 3) (dOr (dEq 0 1) (dEq 0 2)))) fun _ _ _ => Iff.rfl)
lemma dOP : D3 fun _ E x y z => OP E x y z :=
  mk3 (dC (dEx (dEx (dAnd (dP 2 2 1) (dAnd (dP 2 3 0) (dP 1 0 4))))) fun _ _ _ => Iff.rfl)
lemma dIn : D3 fun _ E f i x => In E f i x :=
  mk3 (dC (dEx (dAnd (dOP 2 3 0) (dMem 0 1))) fun _ _ _ => Iff.rfl)
lemma dOrd : D1 fun _ E a => Ord E a :=
  mk1 (dC (dAnd (dAll (dImp (dMem 0 1) (dAll (dImp (dMem 0 1) (dMem 0 2)))))
    (dAll (dAll (dImp (dMem 1 2) (dImp (dMem 0 2) (dOr (dMem 1 0) (dOr (dEq 1 0) (dMem 0 1))))))))
    fun _ _ _ => Iff.rfl)
lemma dNt : D1 fun _ E a => Nt E a :=
  mk1 (dC (dAnd (dOrd 0) (dAll (dImp (dOr (dMem 0 1) (dEq 0 1))
    (dOr (dEmp 0) (dEx (dS 0 1)))))) fun _ _ _ => Iff.rfl)

lemma dAp {BB : R2} {HH : R3} (hB : D2 BB) (hH : D3 HH) :
    D3 fun M E p f b => Ap E (BB M E p) (HH M E p) f b :=
  mk3 (dC (dAnd (dAll (dImp (dEmp 0) (dAll (dIff (dIn 3 1 0) (hB 2 0)))))
    (dAll (dImp (dMem 0 3) (dAll (dImp (dS 1 0) (dAll (dIff (dIn 4 1 0)
      (dEx (dAnd (dIn 5 3 0) (hH 4 0 1)))))))))) fun _ _ _ => Iff.rfl)

lemma dRec {BB : R2} {HH : R3} (hB : D2 BB) (hH : D3 HH) :
    D3 fun M E p b c => Rec E (BB M E p) (HH M E p) b c :=
  mk3 (dC (dEx (dAnd (dAp hB hH 1 0 2) (dIn 0 2 3))) fun _ _ _ => Iff.rfl)

lemma dAdd : D3 fun _ E a b c => Add E a b c :=
  dRec (BB := fun _ _ p x => x = p) (HH := fun _ E _ x y => IsS E x y)
    (fun i j => dEq j i) (fun _ j k => dS j k)
lemma dMul : D3 fun _ E a b c => Mul E a b c :=
  dRec (BB := fun _ E _ x => Emp E x) (HH := fun _ E p x y => Add E x p y)
    (fun _ j => dEmp j) (fun i j k => dAdd j i k)

section

variable {M : Type} {E : M → M → Prop}

lemma cl (h : D R) (e : ℕ → M) : Cl E fun q => R M E (cons q e) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, e, fun q => hφ M E _⟩

variable (h : ZF E)
include h

lemma sep {X : M → Prop} (hX : Cl E X) (a : M) : ∃ b, ∀ q, E q b ↔ E q a ∧ X q := by
  obtain ⟨φ, e, hφ⟩ := hX
  obtain ⟨b, hb⟩ := h.separation φ (cons a e) 0 a
  refine ⟨b, fun q => ?_⟩
  rw [hb, upd_cons, hφ]

lemma minim {X : M → Prop} (hX : Cl E X) (a : M) (ha : ∃ x, E x a ∧ X x) :
    ∃ x, E x a ∧ X x ∧ ∀ y, E y x → E y a → ¬ X y := by
  obtain ⟨b, hb⟩ := sep h hX a
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy, h1⟩ := h.foundation b ⟨x, (hb x).2 hx⟩
  exact ⟨y, ((hb y).1 hy).1, ((hb y).1 hy).2, fun z hz hza hX => h1 z hz ((hb z).2 ⟨hza, hX⟩)⟩

lemma cyc {x y z : M} (h1 : E x y) (h2 : E y z) (h3 : E z x) : False := by
  obtain ⟨p, hp⟩ := h.pairing x y
  obtain ⟨s, hs⟩ := h.pairing z z
  obtain ⟨t, ht⟩ := h.pairing p s
  obtain ⟨u, hu⟩ := h.union t
  have hU : ∀ q, E q u ↔ q = x ∨ q = y ∨ q = z := by
    intro q
    rw [hu]
    constructor
    · rintro ⟨w, hw, hq⟩
      rcases (ht w).1 hw with rfl | rfl
      · rcases (hp q).1 hq with rfl | rfl <;> simp
      · rcases (hs q).1 hq with rfl | rfl <;> simp
    · rintro (hq | hq | hq)
      · exact ⟨p, (ht p).2 (Or.inl rfl), (hp q).2 (Or.inl hq)⟩
      · exact ⟨p, (ht p).2 (Or.inl rfl), (hp q).2 (Or.inr hq)⟩
      · exact ⟨s, (ht s).2 (Or.inr rfl), (hs q).2 (Or.inl hq)⟩
  obtain ⟨w, hw, hmin⟩ := h.foundation u ⟨x, (hU x).2 (Or.inl rfl)⟩
  rcases (hU w).1 hw with rfl | rfl | rfl
  · exact hmin z h3 ((hU z).2 (Or.inr (Or.inr rfl)))
  · exact hmin x h1 ((hU x).2 (Or.inl rfl))
  · exact hmin y h2 ((hU y).2 (Or.inr (Or.inl rfl)))

lemma irr (x : M) : ¬ E x x := fun hx => cyc h hx hx hx

lemma asym {x y : M} (h1 : E x y) (h2 : E y x) : False := by
  obtain ⟨p, hp⟩ := h.pairing x y
  obtain ⟨w, hw, hmin⟩ := h.foundation p ⟨x, (hp x).2 (Or.inl rfl)⟩
  rcases (hp w).1 hw with rfl | rfl
  · exact hmin y h2 ((hp y).2 (Or.inr rfl))
  · exact hmin x h1 ((hp x).2 (Or.inl rfl))

lemma ord_mem {a b : M} (ha : Ord E a) (hb : E b a) : Ord E b := by
  refine ⟨fun c hc d hd => ?_, fun c d hc hd => ha.2 c d (ha.1 b hb c hc) (ha.1 b hb d hd)⟩
  have hc' := ha.1 b hb c hc
  rcases ha.2 d b (ha.1 c hc' d hd) hb with h1 | rfl | h1
  · exact h1
  · exact (asym h hd hc).elim
  · exact (cyc h hd hc h1).elim

lemma ord_ss {a c : M} (ha : Ord E a) (hc : ∀ x, E x c → ∀ y, E y x → E y c)
    (hs : ∀ x, E x c → E x a) (hne : c ≠ a) : E c a := by
  have hX : Cl E fun q => ¬ E q c := cl (dNot (dMem 0 1)) (fun _ => c)
  obtain ⟨d, hd, hdc, hmin⟩ := minim h hX a (by
    by_contra h1
    push Not at h1
    exact hne (h.ext _ _ fun x => ⟨hs x, h1 x⟩))
  have h1 : d = c := by
    refine h.ext _ _ fun y => ⟨fun hy => not_not.1 (hmin y hy (ha.1 d hd y hy)), fun hy => ?_⟩
    rcases ha.2 y d (hs y hy) hd with h2 | rfl | h2
    · exact h2
    · exact (hdc hy).elim
    · exact (hdc (hc y hy d h2)).elim
  exact h1 ▸ hd

lemma ord_tri {a b : M} (ha : Ord E a) (hb : Ord E b) : E a b ∨ a = b ∨ E b a := by
  obtain ⟨c, hc⟩ := sep h (cl (dMem 0 1) (fun _ => b) : Cl E fun q => E q b) a
  have ht : ∀ x, E x c → ∀ y, E y x → E y c := fun x hx y hy =>
    (hc y).2 ⟨ha.1 x ((hc x).1 hx).1 y hy, hb.1 x ((hc x).1 hx).2 y hy⟩
  by_cases h1 : c = a
  · subst h1
    by_cases h2 : c = b
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (ord_ss h hb ht (fun x hx => ((hc x).1 hx).2) h2)
  · by_cases h2 : c = b
    · subst h2
      exact Or.inr (Or.inr (ord_ss h ha ht (fun x hx => ((hc x).1 hx).1) h1))
    · have h3 := ord_ss h ha ht (fun x hx => ((hc x).1 hx).1) h1
      have h4 := ord_ss h hb ht (fun x hx => ((hc x).1 hx).2) h2
      exact (irr h c ((hc c).2 ⟨h3, h4⟩)).elim

lemma least {X : M → Prop} (hX : Cl E X) (ha : ∃ a, Ord E a ∧ X a) :
    ∃ a, Ord E a ∧ X a ∧ ∀ b, E b a → ¬ X b := by
  obtain ⟨a, ha, hXa⟩ := ha
  by_cases h1 : ∃ x, E x a ∧ X x
  · obtain ⟨x, hx, hXx, hmin⟩ := minim h hX a h1
    exact ⟨x, ord_mem h ha hx, hXx, fun b hb => hmin b hb (ha.1 x hx b hb)⟩
  · push Not at h1
    exact ⟨a, ha, hXa, h1⟩

lemma ex_emp : ∃ z, Emp E z := by
  obtain ⟨w, ⟨z, -, hz⟩, -⟩ := h.infinity
  exact ⟨z, hz⟩

lemma ex_cup (a b : M) : ∃ u, ∀ q, E q u ↔ E q a ∨ E q b := by
  obtain ⟨p, hp⟩ := h.pairing a b
  obtain ⟨u, hu⟩ := h.union p
  refine ⟨u, fun q => (hu q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, hq⟩
    rcases (hp z).1 hz with rfl | rfl
    exacts [Or.inl hq, Or.inr hq]
  · rintro (hq | hq)
    exacts [⟨a, (hp a).2 (Or.inl rfl), hq⟩, ⟨b, (hp b).2 (Or.inr rfl), hq⟩]

lemma ex_S (x : M) : ∃ s, IsS E x s := by
  obtain ⟨p, hp⟩ := h.pairing x x
  obtain ⟨u, hu⟩ := ex_cup h x p
  refine ⟨u, fun q => ?_⟩
  rw [hu, hp, or_self]

lemma S_uniq {x s t : M} (h1 : IsS E x s) (h2 : IsS E x t) : s = t :=
  h.ext _ _ fun q => (h1 q).trans (h2 q).symm

lemma S_inj {x y s : M} (h1 : IsS E x s) (h2 : IsS E y s) : x = y := by
  rcases (h2 x).1 ((h1 x).2 (Or.inr rfl)) with h3 | h3
  · rcases (h1 y).1 ((h2 y).2 (Or.inr rfl)) with h4 | h4
    · exact (asym h h3 h4).elim
    · exact h4.symm
  · exact h3

lemma emp_uniq {x y : M} (h1 : Emp E x) (h2 : Emp E y) : x = y :=
  h.ext _ _ fun q => ⟨fun h3 => (h1 q h3).elim, fun h3 => (h2 q h3).elim⟩

lemma ord_S {x s : M} (hx : Ord E x) (hs : IsS E x s) : Ord E s := by
  constructor
  · intro b hb c hc
    rcases (hs b).1 hb with h1 | rfl
    · exact (hs c).2 (Or.inl (hx.1 b h1 c hc))
    · exact (hs c).2 (Or.inl hc)
  · intro b c hb hc
    rcases (hs b).1 hb with h1 | rfl <;> rcases (hs c).1 hc with h2 | rfl
    · exact hx.2 b c h1 h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl rfl)

/-! ### Ordered pairs -/

omit h in
lemma op_inj {x y x' y' z : M} (h1 : OP E x y z) (h2 : OP E x' y' z) : x = x' ∧ y = y' := by
  obtain ⟨u, v, hu, hv, hz⟩ := h1
  obtain ⟨u', v', hu', hv', hz'⟩ := h2
  have a1 := (hz' u).1 ((hz u).2 (Or.inl rfl))
  have a2 := (hz' v).1 ((hz v).2 (Or.inr rfl))
  have a3 := (hz v').1 ((hz' v').2 (Or.inr rfl))
  have hx : x' = x := by
    rcases a1 with rfl | rfl
    · simpa using (hu x').1 ((hu' x').2 (Or.inl rfl))
    · simpa using (hu x').1 ((hv' x').2 (Or.inl rfl))
  subst hx
  have b1 : y = x' ∨ y = y' := by
    have hy := (hv y).2 (Or.inr rfl)
    rcases a2 with rfl | rfl
    · left; simpa using (hu' y).1 hy
    · exact (hv' y).1 hy
  have b2 : y' = x' ∨ y' = y := by
    have hy := (hv' y').2 (Or.inr rfl)
    rcases a3 with rfl | rfl
    · left; simpa using (hu y').1 hy
    · exact (hv y').1 hy
  refine ⟨rfl, ?_⟩
  rcases b1 with b1 | b1
  · rcases b2 with b2 | b2
    · rw [b1, b2]
    · exact b2.symm
  · exact b1

lemma op_ex (x y : M) : ∃ z, OP E x y z := by
  obtain ⟨u, hu⟩ := h.pairing x x
  obtain ⟨v, hv⟩ := h.pairing x y
  obtain ⟨z, hz⟩ := h.pairing u v
  exact ⟨z, u, v, hu, hv, hz⟩

lemma op_uniq {x y z z' : M} (h1 : OP E x y z) (h2 : OP E x y z') : z = z' := by
  obtain ⟨u, v, hu, hv, hz⟩ := h1
  obtain ⟨u', v', hu', hv', hz'⟩ := h2
  obtain rfl : u = u' := h.ext _ _ fun q => (hu q).trans (hu' q).symm
  obtain rfl : v = v' := h.ext _ _ fun q => (hv q).trans (hv' q).symm
  exact h.ext _ _ fun q => (hz q).trans (hz' q).symm

/-! ### Finite ordinals and recursion -/

lemma nt_mem {a b : M} (ha : Nt E a) (hb : E b a) : Nt E b := by
  refine ⟨ord_mem h ha.1 hb, fun c hc => ha.2 c (Or.inl ?_)⟩
  rcases hc with hc | rfl
  exacts [ha.1.1 b hb c hc, hb]

lemma nt_S {a s : M} (ha : Nt E a) (hs : IsS E a s) : Nt E s := by
  refine ⟨ord_S h ha.1 hs, fun b hb => ?_⟩
  rcases hb with hb | rfl
  · exact ha.2 b ((hs b).1 hb)
  · exact Or.inr ⟨a, hs⟩

omit h in
lemma nt_emp {z : M} (hz : Emp E z) : Nt E z := by
  refine ⟨⟨fun b hb => (hz b hb).elim, fun b _ hb => (hz b hb).elim⟩, fun b hb => ?_⟩
  rcases hb with hb | rfl
  exacts [(hz b hb).elim, Or.inl hz]

lemma nt_ind {X : M → Prop} (hX : Cl E X) (h0 : ∀ z, Emp E z → X z)
    (h1 : ∀ n s, Nt E n → X n → IsS E n s → X s) : ∀ n, Nt E n → X n := by
  intro n hn
  by_contra hc
  have hY : Cl E fun q => Nt E q ∧ ¬ X q := by
    obtain ⟨φ, e, hφ⟩ := hX
    obtain ⟨ψ, hψ⟩ := dNt 0
    exact ⟨.and ψ (.neg φ), e, fun q => and_congr (hψ M E _) (not_congr (hφ q))⟩
  obtain ⟨a, -, ⟨ha, hXa⟩, hmin⟩ := least h hY ⟨n, hn.1, hn, hc⟩
  rcases ha.2 a (Or.inr rfl) with h2 | ⟨c, hs⟩
  · exact hXa (h0 a h2)
  · have hca : E c a := (hs c).2 (Or.inr rfl)
    have hcn := nt_mem h ha hca
    exact hXa (h1 c a hcn (not_not.1 fun h3 => hmin c hca ⟨hcn, h3⟩) hs)

section

variable {BB : R2} {HH : R3} (dB : D2 BB) (dH : D3 HH) {p : M}
  (hB : ∃ b, Nt E b ∧ ∀ x, BB M E p x ↔ x = b)
  (hH : ∀ x, Nt E x → ∃ y, Nt E y ∧ ∀ y', HH M E p x y' ↔ y' = y)

include hB hH

lemma ap_val {f b : M} (hb : Ord E b) (hf : Ap E (BB M E p) (HH M E p) f b) :
    ∀ i, Nt E i → (E i b ∨ i = b) → ∃ x, Nt E x ∧ ∀ x', In E f i x' ↔ x' = x := by
  have hX : Cl E fun i => (E i b ∨ i = b) → ∃ x, Nt E x ∧ ∀ x', In E f i x' ↔ x' = x :=
    cl (dImp (dOr (dMem 0 2) (dEq 0 2)) (dEx (dAnd (dNt 0) (dAll (dIff (dIn 3 2 0) (dEq 0 1))))))
      (cons f fun _ => b)
  refine nt_ind h hX ?_ ?_
  · intro z hz _
    obtain ⟨x, hx, h1⟩ := hB
    exact ⟨x, hx, fun x' => (hf.1 z hz x').trans (h1 x')⟩
  · intro n s _ ih hs hsb
    have hn : E n b := by
      have h1 : E n s := (hs n).2 (Or.inr rfl)
      rcases hsb with h2 | rfl
      exacts [hb.1 s h2 n h1, h1]
    obtain ⟨x, hx, h1⟩ := ih (Or.inl hn)
    obtain ⟨y, hy, h2⟩ := hH x hx
    refine ⟨y, hy, fun y' => ?_⟩
    rw [hf.2 n hn s hs y', ← h2]
    exact ⟨fun ⟨u, hu, h3⟩ => (h1 u).1 hu ▸ h3, fun h3 => ⟨x, (h1 x).2 rfl, h3⟩⟩

omit hB hH in
lemma ap_agree {f b g c : M} (hb : Ord E b) (hc : Ord E c)
    (hf : Ap E (BB M E p) (HH M E p) f b) (hg : Ap E (BB M E p) (HH M E p) g c) :
    ∀ i, Nt E i → (E i b ∨ i = b) → (E i c ∨ i = c) → ∀ x, In E f i x ↔ In E g i x := by
  have hX : Cl E fun i => (E i b ∨ i = b) → (E i c ∨ i = c) → ∀ x, In E f i x ↔ In E g i x :=
    cl (dImp (dOr (dMem 0 2) (dEq 0 2)) (dImp (dOr (dMem 0 4) (dEq 0 4))
      (dAll (dIff (dIn 2 1 0) (dIn 4 1 0))))) (cons f (cons b (cons g fun _ => c)))
  refine nt_ind h hX ?_ ?_
  · exact fun z hz _ _ x => (hf.1 z hz x).trans (hg.1 z hz x).symm
  · intro n s _ ih hs hsb hsc x
    have h1 : E n s := (hs n).2 (Or.inr rfl)
    have hn : E n b := by
      rcases hsb with h2 | rfl
      exacts [hb.1 s h2 n h1, h1]
    have hn' : E n c := by
      rcases hsc with h2 | rfl
      exacts [hc.1 s h2 n h1, h1]
    rw [hf.2 n hn s hs x, hg.2 n hn' s hs x]
    exact exists_congr fun u => and_congr_left fun _ => ih (Or.inl hn) (Or.inl hn') u

include dB dH in
lemma ap_ex : ∀ b, Nt E b → ∃ f, Ap E (BB M E p) (HH M E p) f b := by
  have hX : Cl E fun b => ∃ f, Ap E (BB M E p) (HH M E p) f b :=
    cl (dEx (dAp dB dH 2 0 1)) (fun _ => p)
  refine nt_ind h hX ?_ ?_
  · intro z hz
    obtain ⟨b, -, hb⟩ := hB
    obtain ⟨t, ht⟩ := op_ex h z b
    obtain ⟨f, hf⟩ := h.pairing t t
    refine ⟨f, fun z' hz' x => ?_, fun i hi => (hz i hi).elim⟩
    obtain rfl := emp_uniq h hz hz'
    rw [hb]
    constructor
    · rintro ⟨w, hw, hwf⟩
      obtain rfl : w = t := by simpa using (hf w).1 hwf
      exact (op_inj hw ht).2
    · rintro rfl
      exact ⟨t, ht, (hf t).2 (Or.inl rfl)⟩
  · rintro b s hb ⟨f, hf⟩ hs
    obtain ⟨x, hx, hxf⟩ := ap_val h hB hH hb.1 hf b hb (Or.inr rfl)
    obtain ⟨y, hy, hyH⟩ := hH x hx
    have hbs : E b s := (hs b).2 (Or.inr rfl)
    -- extend `f` by the pair `(s, y)`
    obtain ⟨t, ht⟩ := op_ex h s y
    obtain ⟨t', ht'⟩ := h.pairing t t
    obtain ⟨u, hu⟩ := ex_cup h f t'
    have hQ : Cl E fun z => ∃ i x, OP E i x z ∧
        (((E i b ∨ i = b) ∧ In E f i x) ∨ (i = s ∧ x = y)) :=
      cl (dEx (dEx (dAnd (dOP 1 0 2) (dOr (dAnd (dOr (dMem 1 3) (dEq 1 3)) (dIn 4 1 0))
        (dAnd (dEq 1 5) (dEq 0 6)))))) (cons b (cons f (cons s fun _ => y)))
    obtain ⟨g, hg⟩ := sep h hQ u
    have hG : ∀ i x, In E g i x ↔ ((E i b ∨ i = b) ∧ In E f i x) ∨ (i = s ∧ x = y) := by
      intro i x
      constructor
      · rintro ⟨z, hz, hzg⟩
        obtain ⟨-, i', x', hz', h1⟩ := (hg z).1 hzg
        obtain ⟨rfl, rfl⟩ := op_inj hz hz'
        exact h1
      · intro h1
        obtain ⟨z, hz⟩ := op_ex h i x
        refine ⟨z, hz, (hg z).2 ⟨(hu z).2 ?_, i, x, hz, h1⟩⟩
        rcases h1 with ⟨-, z', hz', h1⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (op_uniq h hz hz' ▸ h1)
        · exact Or.inr ((ht' z).2 (Or.inl (op_uniq h hz ht)))
    have hlow : ∀ i, E i b ∨ i = b → ∀ x, In E g i x ↔ In E f i x := by
      intro i hi x
      rw [hG]
      have h1 : i ≠ s := by
        rintro rfl
        rcases hi with h2 | rfl
        exacts [asym h h2 hbs, irr h _ hbs]
      simp [h1, hi]
    have htop : ∀ x, In E g s x ↔ x = y := by
      intro x
      rw [hG]
      have h1 : ¬ (E s b ∨ s = b) := by
        rintro (h2 | rfl)
        exacts [asym h h2 hbs, irr h _ hbs]
      simp [h1]
    refine ⟨g, fun z hz x' => ?_, fun i hi j hj y' => ?_⟩
    · rw [hlow z ?_ x', hf.1 z hz x']
      rcases ord_tri h (nt_emp hz).1 hb.1 with h1 | h1 | h1
      exacts [Or.inl h1, Or.inr h1, (hz _ h1).elim]
    · have hi' := (hs i).1 hi
      have h3 : (∃ x, In E g i x ∧ HH M E p x y') ↔ ∃ x, In E f i x ∧ HH M E p x y' :=
        exists_congr fun u => and_congr_left fun _ => hlow i hi' u
      rw [h3]
      rcases hi' with h1 | rfl
      · have hjb : E j b ∨ j = b := by
          rcases ord_tri h (ord_S h (ord_mem h hb.1 h1) hj) hb.1 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr h2
          · rcases (hj b).1 h2 with h4 | rfl
            exacts [(asym h h4 h1).elim, (irr h _ h1).elim]
        rw [hlow j hjb y', hf.2 i h1 j hj y']
      · obtain rfl := S_uniq h hj hs
        rw [htop, ← hyH]
        exact ⟨fun h4 => ⟨x, (hxf x).2 rfl, h4⟩, fun ⟨v, hv, h4⟩ => (hxf v).1 hv ▸ h4⟩

omit hH in
include dB dH in
lemma rec_zero (hH : ∀ x, Nt E x → ∃ y, Nt E y ∧ ∀ y', HH M E p x y' ↔ y' = y) {z : M}
    (hz : Emp E z) (c : M) : Rec E (BB M E p) (HH M E p) z c ↔ BB M E p c := by
  constructor
  · rintro ⟨f, hf, h1⟩
    exact (hf.1 z hz c).1 h1
  · intro h1
    obtain ⟨f, hf⟩ := ap_ex h dB dH hB hH z (nt_emp hz)
    exact ⟨f, hf, (hf.1 z hz c).2 h1⟩

include dB dH in
lemma rec_succ {b s : M} (hb : Nt E b) (hs : IsS E b s) (c : M) :
    Rec E (BB M E p) (HH M E p) s c ↔
      ∃ x, Rec E (BB M E p) (HH M E p) b x ∧ HH M E p x c := by
  have hbs : E b s := (hs b).2 (Or.inr rfl)
  have down : ∀ f, Ap E (BB M E p) (HH M E p) f s → Ap E (BB M E p) (HH M E p) f b :=
    fun f hf => ⟨hf.1, fun i hi => hf.2 i ((hs i).2 (Or.inl hi))⟩
  constructor
  · rintro ⟨f, hf, h1⟩
    obtain ⟨x, hx, h2⟩ := (hf.2 b hbs s hs c).1 h1
    exact ⟨x, ⟨f, down f hf, hx⟩, h2⟩
  · rintro ⟨x, ⟨f, hf, hx⟩, h2⟩
    obtain ⟨g, hg⟩ := ap_ex h dB dH hB hH s (nt_S h hb hs)
    refine ⟨g, hg, (hg.2 b hbs s hs c).2 ⟨x, ?_, h2⟩⟩
    exact (ap_agree h hb.1 hb.1 hf (down g hg) b hb (Or.inr rfl) (Or.inr rfl) x).1 hx

include dB dH in
lemma rec_val {b : M} (hb : Nt E b) :
    ∃ c, Nt E c ∧ ∀ c', Rec E (BB M E p) (HH M E p) b c' ↔ c' = c := by
  obtain ⟨f, hf⟩ := ap_ex h dB dH hB hH b hb
  obtain ⟨c, hc, h1⟩ := ap_val h hB hH hb.1 hf b hb (Or.inr rfl)
  refine ⟨c, hc, fun c' => ⟨?_, fun h2 => ⟨f, hf, (h1 c').2 h2⟩⟩⟩
  rintro ⟨g, hg, h2⟩
  exact (h1 c').1 ((ap_agree h hb.1 hb.1 hg hf b hb (Or.inr rfl) (Or.inr rfl) c').1 h2)

end

/-! ### Addition and multiplication -/

lemma stepS (x : M) (hx : Nt E x) : ∃ y, Nt E y ∧ ∀ y', IsS E x y' ↔ y' = y := by
  obtain ⟨y, hy⟩ := ex_S h x
  exact ⟨y, nt_S h hx hy, fun y' => ⟨fun h1 => S_uniq h h1 hy, fun h1 => h1 ▸ hy⟩⟩

lemma add_val {a b : M} (ha : Nt E a) (hb : Nt E b) :
    ∃ c, Nt E c ∧ ∀ c', Add E a b c' ↔ c' = c :=
  rec_val h (BB := fun _ _ p x => x = p) (HH := fun _ E _ x y => IsS E x y) (p := a)
    (fun i j => dEq j i) (fun _ j k => dS j k) ⟨a, ha, fun _ => Iff.rfl⟩ (stepS h) hb

lemma add_zero' {a z : M} (ha : Nt E a) (hz : Emp E z) : Add E a z a :=
  (rec_zero h (BB := fun _ _ p x => x = p) (HH := fun _ E _ x y => IsS E x y) (p := a)
    (fun i j => dEq j i) (fun _ j k => dS j k) ⟨a, ha, fun _ => Iff.rfl⟩ (stepS h) hz a).2 rfl

lemma add_succ' {a b s u v : M} (ha : Nt E a) (hb : Nt E b) (hs : IsS E b s) (hu : Add E a b u)
    (hv : IsS E u v) : Add E a s v :=
  (rec_succ h (BB := fun _ _ p x => x = p) (HH := fun _ E _ x y => IsS E x y) (p := a)
    (fun i j => dEq j i) (fun _ j k => dS j k) ⟨a, ha, fun _ => Iff.rfl⟩ (stepS h) hb hs v).2
    ⟨u, hu, hv⟩

lemma startE : ∃ b, Nt E b ∧ ∀ x, Emp E x ↔ x = b := by
  obtain ⟨z, hz⟩ := ex_emp h
  exact ⟨z, nt_emp hz, fun x => ⟨fun h1 => emp_uniq h h1 hz, fun h1 => h1 ▸ hz⟩⟩

lemma mul_val {a b : M} (ha : Nt E a) (hb : Nt E b) :
    ∃ c, Nt E c ∧ ∀ c', Mul E a b c' ↔ c' = c :=
  rec_val h (BB := fun _ E _ x => Emp E x) (HH := fun _ E p x y => Add E x p y) (p := a)
    (fun _ j => dEmp j) (fun i j k => dAdd j i k) (startE h) (fun _ hx => add_val h hx ha) hb

lemma mul_zero' {a z : M} (ha : Nt E a) (hz : Emp E z) : Mul E a z z :=
  (rec_zero h (BB := fun _ E _ x => Emp E x) (HH := fun _ E p x y => Add E x p y) (p := a)
    (fun _ j => dEmp j) (fun i j k => dAdd j i k) (startE h) (fun _ hx => add_val h hx ha) hz z).2 hz

lemma mul_succ' {a b s u v : M} (ha : Nt E a) (hb : Nt E b) (hs : IsS E b s) (hu : Mul E a b u)
    (hv : Add E u a v) : Mul E a s v :=
  (rec_succ h (BB := fun _ E _ x => Emp E x) (HH := fun _ E p x y => Add E x p y) (p := a)
    (fun _ j => dEmp j) (fun i j k => dAdd j i k) (startE h) (fun _ hx => add_val h hx ha)
    hb hs v).2 ⟨u, hu, hv⟩

/-- There is an infinite ordinal. -/
lemma ex_inf : ∃ a, Ord E a ∧ ¬ Nt E a := by
  by_contra hc
  push Not at hc
  obtain ⟨w, ⟨z, hzw, hz⟩, hw⟩ := h.infinity
  have h1 : ∀ n, Nt E n → E n w := by
    refine nt_ind h (cl (dMem 0 1) (fun _ => w) : Cl E fun q => E q w) ?_ ?_
    · exact fun z' hz' => emp_uniq h hz hz' ▸ hzw
    · intro n s _ hn hs
      obtain ⟨t, ht, h2⟩ := hw n hn
      exact S_uniq h h2 hs ▸ ht
  obtain ⟨a, ha⟩ := sep h (cl (dOrd 0) (fun _ => w) : Cl E fun q => Ord E q) w
  have h2 : ∀ q, E q a ↔ Ord E q := fun q =>
    (ha q).trans ⟨fun h => h.2, fun h => ⟨h1 q (hc q h), h⟩⟩
  refine irr h a ((h2 a).2 ⟨fun b hb c hc' => ?_, fun b c hb hc' => ?_⟩)
  · exact (h2 c).2 (ord_mem h ((h2 b).1 hb) hc')
  · exact ord_tri h ((h2 b).1 hb) ((h2 c).1 hc')

end

/-! ### The theory of ordinals -/

/-- The set `x` is correlated to the ordinal `u`. -/
def Ix (G : SetFm) {M : Type} (E : M → M → Prop) (x u : M) : Prop := Ord E u ∧ Rep E G u x

def LtR (G : SetFm) {M : Type} (E : M → M → Prop) (x y : M) : Prop :=
  ∃ u v, Ix G E x u ∧ Ix G E y v ∧ E u v
def AddR (G : SetFm) {M : Type} (E : M → M → Prop) (x y z : M) : Prop :=
  ∃ u v w, Ix G E x u ∧ Ix G E y v ∧ Ix G E z w ∧ Add E u v w
def MulR (G : SetFm) {M : Type} (E : M → M → Prop) (x y z : M) : Prop :=
  ∃ u v w, Ix G E x u ∧ Ix G E y v ∧ Ix G E z w ∧ Mul E u v w

variable (G : SetFm)

lemma dIx : D2 fun _ E x u => Ix G E x u := by
  refine mk2 (dAnd (dOrd 1) ?_)
  obtain ⟨φ, hφ⟩ := ren G (fun n => if n = 0 then 1 else 0)
  refine ⟨φ, fun M E e => (hφ M E e).trans ?_⟩
  have h1 : e ∘ (fun n => if n = 0 then 1 else 0) = fun n => if n = 0 then e 1 else e 0 := by
    funext n
    simp only [comp_apply]
    split_ifs <;> rfl
  rw [h1]
  rfl

lemma dLtR : D2 fun _ E x y => LtR G E x y :=
  mk2 (dC (dEx (dEx (dAnd (dIx G 2 1) (dAnd (dIx G 3 0) (dMem 1 0))))) fun _ _ _ => Iff.rfl)
lemma dAddR : D3 fun _ E x y z => AddR G E x y z :=
  mk3 (dC (dEx (dEx (dEx (dAnd (dIx G 3 2) (dAnd (dIx G 4 1) (dAnd (dIx G 5 0)
    (dAdd 2 1 0))))))) fun _ _ _ => Iff.rfl)
lemma dMulR : D3 fun _ E x y z => MulR G E x y z :=
  mk3 (dC (dEx (dEx (dEx (dAnd (dIx G 3 2) (dAnd (dIx G 4 1) (dAnd (dIx G 5 0)
    (dMul 2 1 0))))))) fun _ _ _ => Iff.rfl)

/-- The order, addition and multiplication are the ones given by `el`. -/
def Good {N : Type} (S : OStr N) : Prop :=
  (∀ x y, S.lt x y ↔ LtR G S.el x y) ∧ (∀ x y z, S.add x y z ↔ AddR G S.el x y z) ∧
    ∀ x y z, S.mul x y z ↔ MulR G S.el x y z

lemma sat_tr {N : Type} (S : OStr N) (φ : SetFm) :
    ∀ e, Sat S.I (tr φ) e ↔ Sat (mem S.el) φ e := by
  induction φ with
  | atom p => exact fun _ => Iff.rfl
  | eq i j => exact fun _ => Iff.rfl
  | neg φ ih => exact fun e => not_congr (ih e)
  | and φ ψ ih ih' => exact fun e => and_congr (ih e) (ih' e)
  | all i φ ih => exact fun e => forall_congr' fun x => ih _

def iffF (a b : Fm OAt) : Fm OAt := .and (.neg (.and a (.neg b))) (.neg (.and b (.neg a)))

lemma sat_iff {N : Type} (S : OStr N) (a b : Fm OAt) (e : ℕ → N) :
    Sat S.I (iffF a b) e ↔ (Sat S.I a e ↔ Sat S.I b e) := by
  show (¬ (Sat S.I a e ∧ ¬ Sat S.I b e) ∧ ¬ (Sat S.I b e ∧ ¬ Sat S.I a e)) ↔ _
  tauto

/-- Finitely many axioms suffice. -/
lemma ex_B : ∃ B : Set (Fm OAt), B.Finite ∧ ∀ (N : Type) (S : OStr N), Models S.I B ↔ Good G S := by
  obtain ⟨φ, hφ⟩ := dLtR G 0 1
  obtain ⟨ψ, hψ⟩ := dAddR G 0 1 2
  obtain ⟨χ, hχ⟩ := dMulR G 0 1 2
  refine ⟨{iffF (.atom (.lt 0 1)) (tr φ), iffF (.atom (.add 0 1 2)) (tr ψ),
    iffF (.atom (.mul 0 1 2)) (tr χ)}, Set.toFinite _, fun N S => ?_⟩
  have h1 : ∀ e, Sat S.I (iffF (.atom (.lt 0 1)) (tr φ)) e ↔
      (S.lt (e 0) (e 1) ↔ LtR G S.el (e 0) (e 1)) := fun e => by
    rw [sat_iff, sat_tr, hφ]; rfl
  have h2 : ∀ e, Sat S.I (iffF (.atom (.add 0 1 2)) (tr ψ)) e ↔
      (S.add (e 0) (e 1) (e 2) ↔ AddR G S.el (e 0) (e 1) (e 2)) := fun e => by
    rw [sat_iff, sat_tr, hψ]; rfl
  have h3 : ∀ e, Sat S.I (iffF (.atom (.mul 0 1 2)) (tr χ)) e ↔
      (S.mul (e 0) (e 1) (e 2) ↔ MulR G S.el (e 0) (e 1) (e 2)) := fun e => by
    rw [sat_iff, sat_tr, hχ]; rfl
  constructor
  · intro H
    exact ⟨fun x y => (h1 (cons x fun _ => y)).1 (H _ (Or.inl rfl) _),
      fun x y z => (h2 (cons x (cons y fun _ => z))).1 (H _ (Or.inr (Or.inl rfl)) _),
      fun x y z => (h3 (cons x (cons y fun _ => z))).1 (H _ (Or.inr (Or.inr rfl)) _)⟩
  · rintro ⟨a, b, c⟩ θ (rfl | rfl | rfl) e
    exacts [(h1 e).2 (a _ _), (h2 e).2 (b _ _ _), (h3 e).2 (c _ _ _)]

/-- Formulas about ordinals can be translated to set theory. -/
lemma back (φ : Fm OAt) : ∃ ψ : SetFm, ∀ (N : Type) (S : OStr N), Good G S →
    ∀ e, Sat S.I φ e ↔ Sat (mem S.el) ψ e := by
  induction φ with
  | atom a =>
    cases a with
    | lt i j =>
      obtain ⟨ψ, h⟩ := dLtR G i j
      exact ⟨ψ, fun N S hS e => (hS.1 _ _).trans (h _ _ _).symm⟩
    | add i j k =>
      obtain ⟨ψ, h⟩ := dAddR G i j k
      exact ⟨ψ, fun N S hS e => (hS.2.1 _ _ _).trans (h _ _ _).symm⟩
    | mul i j k =>
      obtain ⟨ψ, h⟩ := dMulR G i j k
      exact ⟨ψ, fun N S hS e => (hS.2.2 _ _ _).trans (h _ _ _).symm⟩
    | el i j => exact ⟨.atom (i, j), fun _ _ _ _ => Iff.rfl⟩
  | eq i j => exact ⟨.eq i j, fun _ _ _ _ => Iff.rfl⟩
  | neg φ ih =>
    obtain ⟨ψ, h⟩ := ih
    exact ⟨.neg ψ, fun N S hS e => not_congr (h N S hS e)⟩
  | and φ φ' ih ih' =>
    obtain ⟨ψ, h⟩ := ih
    obtain ⟨ψ', h'⟩ := ih'
    exact ⟨.and ψ ψ', fun N S hS e => and_congr (h N S hS e) (h' N S hS e)⟩
  | all i φ ih =>
    obtain ⟨ψ, h⟩ := ih
    exact ⟨.all i ψ, fun N S hS e => forall_congr' fun x => h N S hS _⟩

variable {G}

section

variable {N : Type} {S : OStr N} (hS : Good G S) (hz : ZF S.el) {o : N → N}
  (ho : ∀ y, Ord S.el (o y) ∧ Rep S.el G (o y) y)
  (hu : ∀ y a, Ord S.el a → Rep S.el G a y → a = o y)
  (hs : ∀ a, Ord S.el a → ∃ y, o y = a) (hi : ∀ x y, o x = o y → x = y)

include ho hu

lemma ix_iff (y a : N) : Ix G S.el y a ↔ a = o y :=
  ⟨fun h => hu y a h.1 h.2, fun h => h ▸ ho y⟩

include hS

lemma lt_iff (x y : N) : S.lt x y ↔ S.el (o x) (o y) := by
  rw [hS.1, LtR]
  simp only [ix_iff ho hu]
  exact ⟨fun ⟨_, _, h1, h2, h3⟩ => h1 ▸ h2 ▸ h3, fun h => ⟨_, _, rfl, rfl, h⟩⟩

lemma add_iff (x y z : N) : S.add x y z ↔ Add S.el (o x) (o y) (o z) := by
  rw [hS.2.1, AddR]
  simp only [ix_iff ho hu]
  exact ⟨fun ⟨_, _, _, h1, h2, h3, h4⟩ => h1 ▸ h2 ▸ h3 ▸ h4, fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩⟩

lemma mul_iff (x y z : N) : S.mul x y z ↔ Mul S.el (o x) (o y) (o z) := by
  rw [hS.2.2, MulR]
  simp only [ix_iff ho hu]
  exact ⟨fun ⟨_, _, _, h1, h2, h3, h4⟩ => h1 ▸ h2 ▸ h3 ▸ h4, fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩⟩

include hz hs

lemma zero_iff (z : N) : S.Zero z ↔ Emp S.el (o z) := by
  constructor
  · intro h a ha
    obtain ⟨x, rfl⟩ := hs a (ord_mem hz (ho z).1 ha)
    exact h x ((lt_iff hS ho hu x z).2 ha)
  · exact fun h x hx => h _ ((lt_iff hS ho hu x z).1 hx)

include hi

lemma succ_iff (x y : N) : S.Succ x y ↔ IsS S.el (o x) (o y) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [lt_iff hS ho hu] at h1
    obtain ⟨s, h3⟩ := ex_S hz (o x)
    obtain ⟨u, rfl⟩ := hs s (ord_S hz (ho x).1 h3)
    rcases h2 u ((lt_iff hS ho hu x u).2 ((h3 _).2 (Or.inr rfl))) with rfl | h4
    · exact h3
    · rcases (h3 _).1 ((lt_iff hS ho hu y u).1 h4) with h5 | h5
      · exact (asym hz h1 h5).elim
      · rw [h5] at h1
        exact (irr hz _ h1).elim
  · intro h
    refine ⟨(lt_iff hS ho hu x y).2 ((h _).2 (Or.inr rfl)), fun u hu' => ?_⟩
    rw [lt_iff hS ho hu] at hu' ⊢
    rcases ord_tri hz (ho u).1 (ho y).1 with h1 | h1 | h1
    · rcases (h _).1 h1 with h2 | h2
      · exact (asym hz hu' h2).elim
      · rw [h2] at hu'
        exact (irr hz _ hu').elim
    · exact Or.inl (hi _ _ h1)
    · exact Or.inr h1

lemma fin_iff (x : N) : S.Fin x ↔ Nt S.el (o x) := by
  constructor
  · intro h
    refine ⟨(ho x).1, fun b hb => ?_⟩
    have hb' : Ord S.el b := by
      rcases hb with hb | rfl
      exacts [ord_mem hz (ho x).1 hb, (ho x).1]
    obtain ⟨y, rfl⟩ := hs b hb'
    rcases h y (hb.imp (lt_iff hS ho hu y x).2 (hi _ _)) with h1 | ⟨u, h1⟩
    · exact Or.inl ((zero_iff hS hz ho hu hs y).1 h1)
    · exact Or.inr ⟨o u, (succ_iff hS hz ho hu hs hi u y).1 h1⟩
  · intro h y hy
    have hy' : S.el (o y) (o x) ∨ o y = o x := hy.imp (lt_iff hS ho hu y x).1 (congrArg o)
    rcases h.2 _ hy' with h1 | ⟨c, h1⟩
    · exact Or.inl ((zero_iff hS hz ho hu hs y).2 h1)
    · obtain ⟨u, rfl⟩ := hs c (ord_mem hz (ho y).1 ((h1 c).2 (Or.inr rfl)))
      exact Or.inr ⟨u, (succ_iff hS hz ho hu hs hi u y).2 h1⟩

omit hs hi in
lemma least_ord (φ : Fm OAt) (e : ℕ → N) (i : ℕ) (hx : ∃ x, Sat S.I φ (update e i x)) :
    ∃ x, Sat S.I φ (update e i x) ∧ ∀ y, S.lt y x → ¬ Sat S.I φ (update e i y) := by
  obtain ⟨ψ, hψ⟩ := back G φ
  -- the variable `i` becomes the variable `0`
  obtain ⟨ψ', hψ'⟩ := ren ψ (fun n => if n = i then 0 else n + 1)
  have h1 : ∀ x, Sat (mem S.el) ψ' (cons x e) ↔ Sat S.I φ (update e i x) := by
    intro x
    rw [hψ', hψ N S hS]
    refine sat_congr _ _ _ _ fun n _ => ?_
    by_cases hn : n = i
    · subst hn; simp [cons]
    · simp [hn, cons]
  have hd : D fun M E e => ∃ y, Ix G E y (e 0) ∧ Sat (mem E) ψ' (cons y (fun n => e (n + 1))) := by
    have h2 : D fun M E e => Sat (mem E) ψ' e := ⟨ψ', fun _ _ _ => Iff.rfl⟩
    have h3 := dR h2 (cons 0 fun n => n + 2)
    refine dC (dEx (dAnd (dIx G 0 1) h3)) fun M E e => exists_congr fun y => and_congr Iff.rfl ?_
    refine sat_congr _ _ _ _ fun n _ => ?_
    cases n <;> rfl
  have hX : Cl S.el fun a => ∃ y, Ix G S.el y a ∧ Sat (mem S.el) ψ' (cons y e) := cl hd e
  obtain ⟨x, hx⟩ := hx
  obtain ⟨a, ha, ⟨y, hy, hy'⟩, hmin⟩ := least hz hX ⟨o x, (ho x).1, x, ho x, (h1 x).2 hx⟩
  refine ⟨y, (h1 y).1 hy', fun v hv hv' => ?_⟩
  rw [ix_iff ho hu] at hy
  subst hy
  exact hmin _ ((lt_iff hS ho hu v y).1 hv) ⟨v, ho v, (h1 v).2 hv'⟩

lemma arith : OrdinalArithmetic S := by
  have L := lt_iff hS ho hu
  have Z := zero_iff hS hz ho hu hs
  have C := succ_iff hS hz ho hu hs hi
  have F := fin_iff hS hz ho hu hs hi
  have A := add_iff hS ho hu
  have P := mul_iff hS ho hu
  have tot : ∀ x y, S.lt x y ∨ x = y ∨ S.lt y x := fun x y => by
    rw [L, L]
    exact (ord_tri hz (ho x).1 (ho y).1).imp_right (Or.imp_left (hi _ _))
  refine ⟨fun x h => irr hz _ ((L x x).1 h), fun x y z h1 h2 => (L x z).2
    ((ho z).1.1 _ ((L y z).1 h2) _ ((L x y).1 h1)), tot, least_ord hS hz ho hu,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, h1⟩ := ex_emp hz
    obtain ⟨x, rfl⟩ := hs z (nt_emp h1).1
    exact ⟨x, (Z x).2 h1, (F x).2 (nt_emp h1)⟩
  · intro x
    obtain ⟨s, h1⟩ := ex_S hz (o x)
    obtain ⟨y, rfl⟩ := hs s (ord_S hz (ho x).1 h1)
    exact ⟨y, (C x y).2 h1, fun h2 => (F y).2 (nt_S hz ((F x).1 h2) h1)⟩
  · exact fun x y h1 h2 => h2 x h1.1
  · exact fun x x' y h1 h2 => hi _ _ (S_inj hz ((C x y).1 h1) ((C x' y).1 h2))
  · intro x y hx hy
    obtain ⟨c, hc, h1⟩ := add_val hz ((F x).1 hx) ((F y).1 hy)
    obtain ⟨z, rfl⟩ := hs c hc.1
    exact ⟨z, (F z).2 hc, fun z' => ((A x y z').trans (h1 _)).trans ⟨hi _ _, fun h => h ▸ rfl⟩⟩
  · exact fun x z hx h1 => (A x z x).2 (add_zero' hz ((F x).1 hx) ((Z z).1 h1))
  · exact fun x y y' u v hx hy h1 h2 h3 => (A x y' v).2 (add_succ' hz ((F x).1 hx) ((F y).1 hy)
      ((C y y').1 h1) ((A x y u).1 h2) ((C u v).1 h3))
  · intro x y hx hy
    obtain ⟨c, hc, h1⟩ := mul_val hz ((F x).1 hx) ((F y).1 hy)
    obtain ⟨z, rfl⟩ := hs c hc.1
    exact ⟨z, (F z).2 hc, fun z' => ((P x y z').trans (h1 _)).trans ⟨hi _ _, fun h => h ▸ rfl⟩⟩
  · exact fun x z hx h1 => (P x z z).2 (mul_zero' hz ((F x).1 hx) ((Z z).1 h1))
  · exact fun x y y' u v hx hy h1 h2 h3 => (P x y' v).2 (mul_succ' hz ((F x).1 hx) ((F y).1 hy)
      ((C y y').1 h1) ((P x y u).1 h2) ((A u x v).1 h3))
  · intro φ e i h0 h1 x hx
    by_contra hc
    obtain ⟨y, hy, hmin⟩ := least_ord hS hz ho hu (.neg φ) e i ⟨x, hc⟩
    -- `y` is at most `x`, hence finite
    have hyF : S.Fin y := by
      rcases tot y x with h2 | rfl | h2
      · exact (F y).2 (nt_mem hz ((F x).1 hx) ((L y x).1 h2))
      · exact hx
      · exact (hmin x h2 hc).elim
    rcases hyF y (Or.inr rfl) with h2 | ⟨u, h2⟩
    · exact hy (h0 y h2)
    · have huF := (F u).2 (nt_mem hz ((F y).1 hyF) ((L u y).1 h2.1))
      exact hy (h1 u y huF (not_not.1 (hmin u h2.1)) h2)
  · obtain ⟨a, ha, h1⟩ := ex_inf hz
    obtain ⟨x, rfl⟩ := hs a ha
    exact ⟨x, fun h2 => h1 ((F x).1 h2)⟩

end

/-- Isomorphic structures satisfy the same formulas. -/
lemma sat_iso {M N : Type} (E : M → M → Prop) (g : N → M) (hi : Injective g) (hs : Surjective g)
    (φ : SetFm) : ∀ e, Sat (mem fun a b => E (g a) (g b)) φ e ↔ Sat (mem E) φ (g ∘ e) := by
  induction φ with
  | atom p => exact fun _ => Iff.rfl
  | eq i j => exact fun e => hi.eq_iff.symm
  | neg φ ih => exact fun e => not_congr (ih e)
  | and φ ψ ih ih' => exact fun e => and_congr (ih e) (ih' e)
  | all i φ ih =>
    intro e
    refine Iff.trans (forall_congr' fun x => ih _) (Iff.trans ?_ (hs.forall).symm)
    refine forall_congr' fun x => ?_
    rw [comp_update]

/-- The ordinals of a model of set theory. -/
lemma ords {M : Type} {E : M → M → Prop} (hc : Correlates E G) :
    ∃ (S : OStr {a // Ord E a}) (g : {a // Ord E a} → M), Good G S ∧ Bijective g ∧
      S.el = (fun a b => E (g a) (g b)) ∧ (∀ a b, S.lt a b ↔ E a.1 b.1) ∧
      ∀ a b, S.el a b ↔ ∃ x y, Rep E G a.1 x ∧ Rep E G b.1 y ∧ E x y := by
  choose g hg hg' using fun a : {a // Ord E a} => hc.1 a.1 a.2
  have hi : Injective g := by
    intro a b hab
    refine Subtype.ext ((hc.2 (g a)).unique ⟨a.2, hg a⟩ ⟨b.2, ?_⟩)
    rw [hab]
    exact hg b
  have hsu : Surjective g := by
    intro x
    obtain ⟨a, ⟨ha, h1⟩, -⟩ := hc.2 x
    exact ⟨⟨a, ha⟩, (hg' ⟨a, ha⟩ x h1).symm⟩
  have hx : ∀ (a : {a // Ord E a}) u, Ix G E (g a) u ↔ u = a.1 := by
    intro a u
    constructor
    · exact fun h => (hc.2 (g a)).unique h ⟨a.2, hg a⟩
    · rintro rfl
      exact ⟨a.2, hg a⟩
  let S : OStr {a // Ord E a} := ⟨fun a b => E a.1 b.1, fun a b c => Add E a.1 b.1 c.1,
    fun a b c => Mul E a.1 b.1 c.1, fun a b => E (g a) (g b)⟩
  refine ⟨S, g, ⟨fun a b => ?_, fun a b c => ?_, fun a b c => ?_⟩, ⟨hi, hsu⟩, rfl,
    fun _ _ => Iff.rfl, fun a b => ?_⟩
  · obtain ⟨φ, hφ⟩ := dLtR G 0 1
    have h1 : LtR G S.el a b ↔ LtR G E (g a) (g b) :=
      ((hφ _ S.el (cons a fun _ => b)).symm.trans (sat_iso E g hi hsu φ _)).trans (hφ _ E _)
    rw [h1, LtR]
    simp only [hx]
    exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, h1, h2, h3⟩ => by subst h1 h2; exact h3⟩
  · obtain ⟨φ, hφ⟩ := dAddR G 0 1 2
    have h1 : AddR G S.el a b c ↔ AddR G E (g a) (g b) (g c) :=
      ((hφ _ S.el (cons a (cons b fun _ => c))).symm.trans (sat_iso E g hi hsu φ _)).trans
        (hφ _ E _)
    rw [h1, AddR]
    simp only [hx]
    exact ⟨fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩,
      fun ⟨_, _, _, h1, h2, h3, h4⟩ => by subst h1 h2 h3; exact h4⟩
  · obtain ⟨φ, hφ⟩ := dMulR G 0 1 2
    have h1 : MulR G S.el a b c ↔ MulR G E (g a) (g b) (g c) :=
      ((hφ _ S.el (cons a (cons b fun _ => c))).symm.trans (sat_iso E g hi hsu φ _)).trans
        (hφ _ E _)
    rw [h1, MulR]
    simp only [hx]
    exact ⟨fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩,
      fun ⟨_, _, _, h1, h2, h3, h4⟩ => by subst h1 h2 h3; exact h4⟩
  · constructor
    · exact fun h => ⟨g a, g b, hg a, hg b, h⟩
    · rintro ⟨x, y, h1, h2, h3⟩
      rw [hg' a x h1, hg' b y h2] at h3
      exact h3

end Mo133684

open OMA.S_mo_133684 Mo133684 in
theorem OMA.solution : type_of% @OMA.S_mo_133684.main := by
  intro G
  obtain ⟨B, hfin, hB⟩ := ex_B G
  refine ⟨B, hfin, fun T hT => ?_⟩
  have split : ∀ (N : Type) (S : OStr N), Models S.I (ORD T B) ↔
      Models (mem S.el) T ∧ Good G S := by
    intro N S
    rw [← hB]
    constructor
    · exact fun H => ⟨fun φ hφ e => (sat_tr S φ e).1 (H _ (Or.inl ⟨φ, hφ, rfl⟩) e),
        fun φ hφ => H φ (Or.inr hφ)⟩
    · rintro ⟨h1, h2⟩ φ (⟨ψ, hψ, rfl⟩ | hφ) e
      exacts [(sat_tr S ψ e).2 (h1 ψ hψ e), h2 φ hφ e]
  have ordm : ∀ (M : Type) (E : M → M → Prop), Nonempty M → Models (mem E) T →
      ∃ (S : OStr {a // Ord E a}) (g : {a // Ord E a} → M), Models S.I (ORD T B) ∧
        Function.Bijective g ∧ S.el = (fun a b => E (g a) (g b)) ∧
        (∀ a b, S.lt a b ↔ E a.1 b.1) ∧
        ∀ a b, S.el a b ↔ ∃ x y, Rep E G a.1 x ∧ Rep E G b.1 y ∧ E x y := by
    intro M E hM hE
    obtain ⟨S, g, h1, h2, h3, h4, h5⟩ := ords (hT M E hM hE).2
    refine ⟨S, g, (split _ S).2 ⟨fun φ hφ e => ?_, h1⟩, h2, h3, h4, h5⟩
    rw [h3]
    exact (sat_iso E g h2.1 h2.2 φ e).2 (hE φ hφ _)
  refine ⟨?_, ?_, ?_⟩
  · intro N S hN H
    obtain ⟨h1, h2⟩ := (split N S).1 H
    obtain ⟨hz, hc⟩ := hT N S.el hN h1
    choose o ho hu using hc.2
    have hs : ∀ a, Ord S.el a → ∃ y, o y = a := by
      intro a ha
      obtain ⟨y, hy, -⟩ := hc.1 a ha
      exact ⟨y, (hu y a ⟨ha, hy⟩).symm⟩
    have hi : ∀ x y, o x = o y → x = y := by
      intro x y hxy
      refine (hc.1 (o x) (ho x).1).unique (ho x).2 ?_
      rw [hxy]
      exact (ho y).2
    have hu' : ∀ y a, Ord S.el a → Rep S.el G a y → a = o y := fun y a h3 h4 => hu y a ⟨h3, h4⟩
    exact ⟨arith h2 hz ho hu' hs hi, h1, o, ho, hs, lt_iff h2 ho hu'⟩
  · intro M E hM hE
    obtain ⟨S, -, h1, -, -, h2, h3⟩ := ordm M E hM hE
    exact ⟨S, h1, h2, h3⟩
  · intro φ
    constructor
    · exact fun H N S hN hS e => (sat_tr S φ e).2 (H N S.el hN ((split N S).1 hS).1 e)
    · intro H M E hM hE e
      obtain ⟨S, g, h1, h2, h3, -, -⟩ := ordm M E hM hE
      obtain ⟨m⟩ := hM
      obtain ⟨a, -⟩ := h2.2 m
      choose e' he' using fun n => h2.2 (e n)
      have h4 := (sat_tr S φ e').1 (H _ S ⟨a⟩ h1 e')
      rw [h3, sat_iso E g h2.1 h2.2] at h4
      have h5 : g ∘ e' = e := funext he'
      rwa [h5] at h4
