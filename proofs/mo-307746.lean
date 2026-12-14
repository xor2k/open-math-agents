import OMAStatements.S_mo_307746
open FirstOrder Language OMA.S_mo_307746
namespace Arithmetic
open BoundedFormula
variable {M : Type} [arithLang.Structure M] {n : ℕ}
abbrev F (n : ℕ) := arithLang.BoundedFormula Empty n
abbrev T (n : ℕ) := arithLang.Term (Empty ⊕ Fin n)
abbrev R (p : F n) (v : Fin n → M) := p.Realize Empty.elim v
abbrev E (t : T n) (v : Fin n → M) := t.realize (Sum.elim Empty.elim v)

abbrev z (M : Type) [arithLang.Structure M] : M :=
  Structure.funMap (L := arithLang) (n := 0) false Fin.elim0
abbrev u (M : Type) [arithLang.Structure M] : M :=
  Structure.funMap (L := arithLang) (n := 0) true Fin.elim0
abbrev A (x y : M) : M := Structure.funMap (L := arithLang) (n := 2) false ![x,y]
abbrev B (x y : M) : M := Structure.funMap (L := arithLang) (n := 2) true ![x,y]
abbrev L (x y : M) : Prop := Structure.RelMap (L := arithLang) (n := 2) () ![x,y]

lemma pair {X : Type} (v : Fin 2 → X) : v = ![v 0,v 1] := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i <;> rfl

lemma rz {X : Type} (v : X → M) : zeroTerm.realize v = z M := by
  exact congrArg (Structure.funMap (L := arithLang) (n := 0) false)
    (show (fun i : Fin 0 => Term.realize v (Fin.elim0 i : arithLang.Term X)) = Fin.elim0 from
      Subsingleton.elim _ _)
lemma ru {X : Type} (v : X → M) : oneTerm.realize v = u M := by
  exact congrArg (Structure.funMap (L := arithLang) (n := 0) true)
    (show (fun i : Fin 0 => Term.realize v (Fin.elim0 i : arithLang.Term X)) = Fin.elim0 from
      Subsingleton.elim _ _)
lemma ra {X : Type} (v : X → M) (s t : arithLang.Term X) :
    (addTerm s t).realize v = A (s.realize v) (t.realize v) := by
  exact congrArg (Structure.funMap (L := arithLang) (n := 2) false)
    (pair (fun i => Term.realize v (![s,t] i)))
lemma rb {X : Type} (v : X → M) (s t : arithLang.Term X) :
    (mulTerm s t).realize v = B (s.realize v) (t.realize v) := by
  exact congrArg (Structure.funMap (L := arithLang) (n := 2) true)
    (pair (fun i => Term.realize v (![s,t] i)))
lemma rl {X : Type} (v : X → M) (w : Fin n → M) (s t : arithLang.Term (X ⊕ Fin n)) :
    (ltFormula s t).Realize v w ↔ L (s.realize (Sum.elim v w)) (t.realize (Sum.elim v w)) := by
  apply Iff.of_eq
  exact congrArg (Structure.RelMap (L := arithLang) (n := 2) ())
    (pair (fun i => Term.realize (Sum.elim v w) (![s,t] i)))

lemma req {X : Type} (v : X → M) (w : Fin n → M) (s t : arithLang.Term (X ⊕ Fin n)) :
    (equal s t).Realize v w ↔ s.realize (Sum.elim v w) = t.realize (Sum.elim v w) := Iff.rfl

structure Laws (M : Type) [arithLang.Structure M] : Prop where
  unit : A (z M) (u M) = u M
  az : ∀ x : M, A x (z M) = x
  asu : ∀ x y : M, A x (A y (u M)) = A (A x y) (u M)
  bz : ∀ x : M, B x (z M) = z M
  bsu : ∀ x y : M, B x (A y (u M)) = A (B x y) x
  lz : ∀ x : M, ¬ L x (z M)
  ls : ∀ x y : M, L x (A y (u M)) ↔ L x y ∨ x = y
  irr : ∀ x : M, ¬ L x x

lemma laws (h : M ⊨ PA) : Laws M := by
  have hi := Theory.realize_sentence_of_mem PA (M := M)
    (show inductionAxiom (n := 0) (equal (addTerm zeroTerm (Term.var (.inr 0))) (Term.var (.inr 0))) ∈ PA from
      Or.inr ⟨_,_,rfl⟩)
  simp only [Sentence.Realize, inductionAxiom, realize_alls, realize_imp, realize_all, realize_inf,
    req, ra, ru, rz, Term.realize_var, Sum.elim_inr, realize_liftAt (Nat.le_succ 0)] at hi
  simp only [Theory.model_iff, PA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_imp, forall_and, forall_eq, Sentence.Realize, Formula.Realize,
    realize_all, realize_iff, realize_sup, realize_not, req, rl, ra, rb, rz, ru,
    Term.realize_var, Sum.elim_inr] at h
  obtain ⟨⟨a,b,c,d,e,f,g⟩,_⟩ := h
  refine ⟨hi default ⟨fun x hx => hx ▸ a (z M), ?_⟩ (u M),a,b,c,d,e,f,g⟩
  intro x ih y hy
  change y = A x (u M) at hy
  subst y
  change A (z M) (A x (u M)) = A x (u M)
  change ∀ x y, A x (A y (u M)) = A (A x y) (u M) at b
  rw [b, show A (z M) x = x from ih]

lemma standard : ℕ ⊨ PA := by
  simp only [Theory.model_iff, PA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_imp, forall_and, forall_eq, Sentence.Realize, Formula.Realize,
    realize_all, realize_iff, realize_sup, realize_not, req, rl, ra, rb, rz, ru,
    Term.realize_var, Sum.elim_inr]
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun x => Nat.not_lt_zero x, fun x y => Nat.lt_succ_iff.trans Nat.le_iff_lt_or_eq,
    fun x => Nat.lt_irrefl x⟩, ?_⟩
  rintro _ ⟨n,p,rfl⟩
  change Formula.Realize _ _
  rw [inductionAxiom, realize_alls]
  simp only [realize_imp, realize_inf, realize_all, req, ra, ru, rz, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  rintro xs ⟨base,step⟩ a
  induction a with
  | zero => exact base _ rfl
  | succ a ih =>
    have h := (realize_liftAt (Nat.le_succ n)).mp (step a ih (a+1) rfl)
    convert h using 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [j.isLt, show Fin.castAdd 1 j.castSucc = j.castSucc.castSucc from rfl]

def num (M : Type) [arithLang.Structure M] : ℕ → M
  | 0 => z M
  | i+1 => A (num M i) (u M)

variable (h : Laws M)
include h
lemma plus (i j : ℕ) : A (num M i) (num M j) = num M (i+j) := by
  induction j with
  | zero => exact h.az _
  | succ j ih => rw [num, h.asu, ih, Nat.add_succ, num]

lemma times (i j : ℕ) : B (num M i) (num M j) = num M (i*j) := by
  induction j with
  | zero => exact h.bz _
  | succ j ih => rw [num, h.bsu, ih, plus h, Nat.mul_succ]

lemma below (x : M) (i : ℕ) : L x (num M i) ↔ ∃ j < i, x = num M j := by
  induction i with
  | zero => simp [num, h.lz]
  | succ i ih =>
    rw [num, h.ls, ih]
    constructor
    · rintro (⟨j,hj,rfl⟩|rfl)
      · exact ⟨j,Nat.lt_succ_of_lt hj,rfl⟩
      · exact ⟨i,Nat.lt_succ_self _,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hj) with hj|rfl
      · exact .inl ⟨_,hj,rfl⟩
      · exact .inr rfl

lemma inj : Function.Injective (num M) := by
  intro i j e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact (h.irr _ ((below h _ j).mpr ⟨i,l,e.symm⟩)).elim
  · exact l
  · exact (h.irr _ ((below h _ i).mpr ⟨j,l,e⟩)).elim

lemma term {X : Type} (t : arithLang.Term X) (v : X → ℕ) :
    t.realize (num M ∘ v) = num M (t.realize v) := by
  induction t with
  | var => rfl
  | @func k f ts ih =>
    rw [Term.realize_func, Term.realize_func]
    cases k with
    | zero =>
      have e : (fun i => (ts i).realize (num M ∘ v)) = Fin.elim0 := Subsingleton.elim _ _
      rw [e]
      change Bool at f
      cases f
      · rfl
      · exact h.unit.symm
    | succ k =>
      cases k with
      | zero => exact Empty.elim f
      | succ k =>
        cases k with
        | succ => exact Empty.elim f
        | zero =>
          rw [pair (fun i => (ts i).realize (num M ∘ v)), ih, ih]
          change Bool at f
          cases f
          · exact plus h _ _
          · exact times h _ _

lemma ev (t : T n) (v : Fin n → ℕ) : E t (num M ∘ v) = num M (E t v) := by
  have e : Sum.elim (Empty.elim : Empty → M) (num M ∘ v) =
      num M ∘ Sum.elim Empty.elim v := by
    funext a
    cases a with
    | inl x => cases x
    | inr => rfl
  unfold E
  rw [e, term h]

omit h in
lemma lift (t : T n) (v : Fin n → M) (x : M) :
    E (t.liftAt 1 n) (Fin.snoc v x) = E t v := by
  unfold E
  rw [Term.realize_liftAt]
  congr 1
  funext a
  cases a with
  | inl y => cases y
  | inr i => simp [show Fin.castAdd 1 i = i.castSucc from rfl]

omit h in
lemma sn (v : Fin n → ℕ) (i : ℕ) :
    Fin.snoc (num M ∘ v) (num M i) = num M ∘ Fin.snoc v i := by
  funext j
  refine Fin.lastCases ?_ (fun a => ?_) j <;> simp

lemma ball (t : T n) (p : F (n+1)) (v : Fin n → ℕ) :
    R (bdAll t p) (num M ∘ v) ↔
      ∀ i < E t v, R p (num M ∘ Fin.snoc v i) := by
  unfold R bdAll
  simp only [realize_all, realize_imp, rl, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  simp only [lift, ev h t, below h, forall_exists_index, and_imp, forall_comm (α := M),
    forall_eq, sn]

lemma bex (t : T n) (p : F (n+1)) (v : Fin n → ℕ) :
    R (bdEx t p) (num M ∘ v) ↔
      ∃ i < E t v, R p (num M ∘ Fin.snoc v i) := by
  unfold R bdEx
  simp only [realize_ex, realize_inf, rl, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  simp only [lift, ev h t, below h]
  constructor
  · rintro ⟨_,⟨j,l,rfl⟩,hp⟩
    exact ⟨j,l,by rwa [sn] at hp⟩
  · rintro ⟨j,l,hp⟩
    exact ⟨_,⟨j,l,rfl⟩,by rwa [sn]⟩

omit h in
lemma std (v : Fin n → ℕ) : num ℕ ∘ v = v := by
  funext i
  change num ℕ (v i) = v i
  induction v i with
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih

omit h in
lemma na (t : T n) (p : F (n+1)) (v : Fin n → ℕ) :
    R (bdAll t p) v ↔ ∀ i < E t v, R p (Fin.snoc v i) := by
  simpa only [std] using ball (laws standard) t p v

omit h in
lemma ne (t : T n) (p : F (n+1)) (v : Fin n → ℕ) :
    R (bdEx t p) v ↔ ∃ i < E t v, R p (Fin.snoc v i) := by
  simpa only [std] using bex (laws standard) t p v

lemma delta {p : F n} (d : IsDelta0 p) (v : Fin n → ℕ) :
    R p (num M ∘ v) ↔ R p v := by
  induction d with
  | falsum => exact Iff.rfl
  | equal s t =>
    unfold R
    simp only [req, ev h, (inj h).eq_iff]
  | lt s t =>
    unfold R
    simp only [rl, ev h, below h]
    simp only [(inj h).eq_iff]
    exact ⟨by rintro ⟨_,l,rfl⟩; exact l, fun l => ⟨_,l,rfl⟩⟩
  | imp _ _ i j => exact imp_congr (i v) (j v)
  | bdAll t _ i => simp only [ball h, na, i]
  | bdEx t _ i => simp only [bex h, ne, i]

omit h
lemma raisePi {k : ℕ} {p : F n} (d : IsPiN k p) : IsPiN (k+1) p := by
  apply IsPiN.rec (motive_1 := fun k {_} p _ => IsSigmaN (k+1) p)
    (motive_2 := fun k {_} p _ => IsPiN (k+1) p) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d
  · exact fun a => .of_pi_pred (.of_delta0 a)
  · exact fun _ a => .of_pi_pred a
  · exact fun _ _ a b => .inf a b
  · exact fun _ _ a b => .sup a b
  · exact fun _ a => .not_pi a
  · exact fun _ _ a b => .imp a b
  · exact fun {_ _} t {_} _ a => .bdAll t a
  · exact fun {_ _} t {_} _ a => .bdEx t a
  · exact fun _ a => .ex a
  · exact fun a => .of_sigma_pred (.of_delta0 a)
  · exact fun _ a => .of_sigma_pred a
  · exact fun _ _ a b => .inf a b
  · exact fun _ _ a b => .sup a b
  · exact fun _ a => .not_sigma a
  · exact fun _ _ a b => .imp a b
  · exact fun {_ _} t {_} _ a => .bdAll t a
  · exact fun {_ _} t {_} _ a => .bdEx t a
  · exact fun _ a => .all a

lemma monoPi {k m : ℕ} {p : F n} (d : IsPiN k p) (e : k ≤ m) : IsPiN m p := by
  induction e with
  | refl => exact d
  | step _ ih => exact raisePi ih

def numeral {n : ℕ} : ℕ → T n
  | 0 => zeroTerm
  | i+1 => addTerm (numeral i) oneTerm

lemma rn (v : Fin n → M) (i : ℕ) : E (numeral i) v = num M i := by
  unfold E
  induction i with
  | zero => exact rz _
  | succ i ih => rw [numeral, ra, ih, ru, num]

def pin (i : ℕ) (p : F (n+1)) : F n :=
  all (imp (equal (Term.var (.inr (Fin.last n))) (numeral i)) p)

lemma rp (i : ℕ) (p : F (n+1)) (v : Fin n → M) :
    R (pin i p) v ↔ R p (Fin.snoc v (num M i)) := by
  simp only [R, pin, realize_all, realize_imp, req, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, rn, forall_eq]

lemma sent (p : F 0) (v : Fin 0 → M) : R p v ↔ M ⊨ (p : arithLang.Sentence) := by
  have e : v = default := Subsingleton.elim _ _
  unfold R
  rw [e, show (Empty.elim : Empty → M) = default from Subsingleton.elim _ _]
  rfl

lemma close {k : ℕ} (hm : M ⊨ approxTheory (k+1)) {p : F n}
    (d : IsPiN k p) (v : Fin n → ℕ) : R p v → R p (num M ∘ v) := by
  cases k with
  | zero =>
    cases d with
    | of_delta0 a =>
      exact (delta (laws ⟨fun s hs => Theory.realize_sentence_of_mem (approxTheory 1)
        (M := M) (Or.inl hs)⟩) a v).mpr
  | succ k =>
    induction n with
    | zero =>
      intro hp
      exact (sent p _).mpr (Theory.realize_sentence_of_mem (approxTheory (k+1+1))
        (Or.inr ⟨d,(sent p v).mp hp⟩))
    | succ n ih =>
      let i := v (Fin.last n)
      let w := fun j : Fin n => v j.castSucc
      have e : v = Fin.snoc w i := by
        funext j
        refine Fin.lastCases ?_ (fun a => ?_) j <;> simp [w,i]
      rw [e, ← sn, ← rp]
      have dp : IsPiN (k+1) (pin i p) :=
        .all (.imp (.of_pi_pred (monoPi (.of_delta0 (.equal _ _)) (Nat.zero_le k))) d)
      intro hp
      apply ih w dp
      apply (rp i p w).mpr
      have ei : num ℕ i = i := congrFun (std (fun _ : Fin 1 => i)) 0
      rw [ei]
      exact hp

lemma basePA {k : ℕ} (hm : M ⊨ approxTheory k) : M ⊨ PA :=
  ⟨fun _ hs => Theory.realize_sentence_of_mem (approxTheory k) (Or.inl hs)⟩

lemma reverseClose {k : ℕ} (hm : M ⊨ approxTheory (k+1)) {p : F n}
    (d : IsSigmaN k p) (v : Fin n → ℕ) : R p (num M ∘ v) → R p v := by
  cases k with
  | zero =>
    cases d with
    | of_delta0 a => exact (delta (laws (basePA hm)) a v).mp
  | succ k =>
    intro hp
    by_contra hn
    exact (realize_not.mp (close hm (.not_sigma d) v (realize_not.mpr hn))) hp

lemma transfer {k : ℕ} (hm : M ⊨ approxTheory (k+1)) {p : F n}
    (d : IsSigmaN (k+1) p) : ∀ v : Fin n → ℕ, R p v → R p (num M ∘ v) := by
  have H := laws (basePA hm)
  suffices q : k+1 = k+1 → ∀ v : Fin n → ℕ, R p v → R p (num M ∘ v) from q rfl
  apply IsSigmaN.rec
    (motive_1 := fun j {n} p _ => j = k+1 → ∀ v : Fin n → ℕ, R p v → R p (num M ∘ v))
    (motive_2 := fun j {n} p _ => j = k+1 → ∀ v : Fin n → ℕ, R p (num M ∘ v) → R p v)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d
  · intros; contradiction
  · intro j n p a _ e
    cases e
    exact close hm a
  · intro j n p q _ _ a b e v x
    exact realize_inf.mpr (And.imp (a e v) (b e v) (realize_inf.mp x))
  · intro j n p q _ _ a b e v x
    exact realize_sup.mpr (Or.imp (a e v) (b e v) (realize_sup.mp x))
  · intro j n p _ a e v x
    exact realize_not.mpr (mt (a e v) (realize_not.mp x))
  · intro j n p q _ _ a b e v x y
    exact b e v (x (a e v y))
  · intro j n t p _ a e v x
    exact (ball H t p v).mpr fun i l => a e _ ((na t p v).mp x i l)
  · intro j n t p _ a e v x
    obtain ⟨i,l,y⟩ := (ne t p v).mp x
    exact (bex H t p v).mpr ⟨i,l,a e _ y⟩
  · intro j n p _ a e v x
    obtain ⟨i,y⟩ := realize_ex.mp x
    apply realize_ex.mpr
    exact ⟨num M i,by rw [sn]; exact a e _ y⟩
  · intros; contradiction
  · intro j n p a _ e
    cases e
    exact reverseClose hm a
  · intro j n p q _ _ a b e v x
    exact realize_inf.mpr (And.imp (a e v) (b e v) (realize_inf.mp x))
  · intro j n p q _ _ a b e v x
    exact realize_sup.mpr (Or.imp (a e v) (b e v) (realize_sup.mp x))
  · intro j n p _ a e v x
    exact realize_not.mpr (mt (a e v) (realize_not.mp x))
  · intro j n p q _ _ a b e v x y
    exact b e v (x (a e v y))
  · intro j n t p _ a e v x
    exact (na t p v).mpr fun i l => a e _ ((ball H t p v).mp x i l)
  · intro j n t p _ a e v x
    obtain ⟨i,l,y⟩ := (bex H t p v).mp x
    exact (ne t p v).mpr ⟨i,l,a e _ y⟩
  · intro j n p _ a e v x
    apply realize_all.mpr
    intro i
    apply a e _
    rw [← sn]
    exact realize_all.mp x _

variable {U V : arithLang.Theory} {s : arithLang.Sentence}

lemma useModel [Nonempty M] (hm : M ⊨ U) (x : s ∈ conseqSet U) : M ⊨ s :=
  Theory.models_sentence_iff.mp x (Theory.ModelType.of U M)

lemma extend (a : U ⊆ conseqSet V) :
    conseqSet U ⊆ conseqSet V ∧ irrefSet V ⊆ irrefSet U := by
  have b : conseqSet U ⊆ conseqSet V := by
    intro p hp
    apply Theory.models_sentence_iff.mpr
    intro N
    exact useModel (M := N) (U := U)
      ⟨fun _ h => useModel (M := N) (U := V) inferInstance (a h)⟩ hp
  exact ⟨b,fun p hp x => hp (b (show p.not ∈ conseqSet U from x))⟩

lemma inc (a : U ⊆ V) :
    conseqSet U ⊆ conseqSet V ∧ irrefSet V ⊆ irrefSet U :=
  extend fun _ h => Theory.models_sentence_of_mem (a h)

lemma sound (k : ℕ) : ℕ ⊨ approxTheory k := by
  have := standard
  constructor
  rintro p (hp|hp)
  · exact Theory.realize_sentence_of_mem PA hp
  · exact hp.2

lemma sandwich (k : ℕ) : conseqSet (approxTheory k) ⊆ truthSet ∧
    truthSet ⊆ irrefSet (approxTheory k) := by
  refine ⟨fun _ h => useModel (sound k) h, ?_⟩
  intro p hp x
  have h : ℕ ⊨ (p.not : arithLang.Sentence) := useModel (sound k) x
  exact (realize_not.mp h) hp

lemma complete {k : ℕ} (d : IsSigmaN (k+1) s) (x : s ∈ truthSet) :
    s ∈ conseqSet (approxTheory (k+1)) := by
  apply Theory.models_sentence_iff.mpr
  intro N
  exact (sent s _).mp (transfer (M := N) inferInstance d default ((sent s default).mpr x))

lemma first : conseqSet (approxTheory 1) = conseqSet PA ∧
    irrefSet (approxTheory 1) = irrefSet PA := by
  have a := inc (show PA ⊆ approxTheory 1 from fun _ h => Or.inl h)
  have b : approxTheory 1 ⊆ conseqSet PA := by
    rintro p (hp|⟨d,x⟩)
    · exact Theory.models_sentence_of_mem hp
    change IsPiN 0 p at d
    cases d with
    | of_delta0 d =>
      apply Theory.models_sentence_iff.mpr
      intro N
      exact (sent p _).mp ((delta (laws (M := N) inferInstance) d default).mpr
        ((sent p default).mpr x))
  exact ⟨Set.Subset.antisymm (extend b).1 a.1, Set.Subset.antisymm a.2 (extend b).2⟩

end Arithmetic
open Arithmetic

theorem OMA.solution : type_of% @OMA.S_mo_307746.main := by
  refine ⟨fun k _ => ⟨sound k,sandwich k⟩, first, ?_, ?_, ?_⟩
  · rintro (_|k) hk
    · contradiction
    refine ⟨fun p d => ⟨fun h => (sandwich _).1 h, complete d⟩, fun p d =>
      ⟨?_,fun h => (sandwich _).2 h⟩⟩
    intro x
    by_contra hn
    apply x
    apply complete (.not_pi d)
    exact BoundedFormula.realize_not.mpr hn
  · rintro (_|k) hk U _ sub cap
    · contradiction
    apply extend
    rintro p (hp|⟨d,x⟩)
    · exact Theory.models_sentence_of_mem (sub hp)
    · exact cap ⟨.of_pi_pred d,x⟩
  · intro k m _ le
    apply inc
    rintro p (hp|⟨d,x⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨monoPi d (Nat.sub_le_sub_right le 1),x⟩
