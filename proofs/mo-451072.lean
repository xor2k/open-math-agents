import OMAStatements.S_mo_451072
import Mathlib.Data.List.Nodup

open OMA.S_mo_451072

namespace OMA.Mo451072

private def Good (h : Nat) (g : ArithForm) : Prop :=
  IsFlatAtom g ∧ ∀ u v, AcrossEdge g u v → u = h ∨ v = h

private theorem goodAnd {h f g} (hf : Good h f) (hg : Good h g) :
    Good h (.and f g) :=
  ⟨⟨hf.1, hg.1⟩, fun u v e => e.elim (hf.2 u v) (hg.2 u v)⟩

private theorem goodEx {h x f} (hf : Good h f) : Good h (.ex x f) := hf

private theorem goodEq (h : Nat) (t : ArithTerm) (ht : IsFlatTerm t) :
    Good h (.eq t (.var h)) := by
  refine ⟨⟨ht, Or.inr ⟨h, rfl⟩⟩, ?_⟩
  intro u v e
  rcases e.2 with he | he
  · exact Or.inr he.2.symm
  · exact Or.inl he.1.symm

private theorem goodLt (h : Nat) (t : ArithTerm) (ht : IsFlatTerm t) :
    Good h (.lt t (.var h)) := by
  refine ⟨⟨ht, ⟨h, rfl⟩⟩, ?_⟩
  intro u v e
  rcases e.2 with he | he
  · exact Or.inr he.2.symm
  · exact Or.inl he.1.symm

private theorem acyclic {h g} (hg : Good h g) : IsAcyclic g := by
  intro c hc
  rcases hc with ⟨hlen, hn, he, hl⟩
  have p0 : 0 < c.length := by omega
  have p1 : 0 + 1 < c.length := by omega
  have p2 : 1 + 1 < c.length := by omega
  have pl : c.length - 1 < c.length := by omega
  have e01 : c[0] = h ∨ c[1] = h := hg.2 _ _ (he 0 p1)
  have e12 : c[1] = h ∨ c[2] = h := hg.2 _ _ (he 1 p2)
  have el0 : c[c.length - 1] = h ∨ c[0] = h := hg.2 _ _ (hl p0 pl)
  rcases e01 with e0 | e1
  · rcases e12 with e1 | e2
    · have := hn.getElem_inj_iff.mp (e0.trans e1.symm)
      omega
    · have := hn.getElem_inj_iff.mp (e0.trans e2.symm)
      omega
  · rcases el0 with el | e0
    · have := hn.getElem_inj_iff.mp (e1.trans el.symm)
      omega
    · have := hn.getElem_inj_iff.mp (e0.trans e1.symm)
      omega

private theorem eval_agree (M : ArithStruct) (t : ArithTerm) (ρ σ : Nat → M.Dom)
    (he : ∀ v, TermHasVar t v → ρ v = σ v) :
    evalTerm M ρ t = evalTerm M σ t := by
  induction t with
  | zero => rfl
  | var x => exact he x rfl
  | succ t ih => exact congrArg M.succ (ih he)
  | add s t ihs iht =>
      exact congrArg₂ M.add (ihs fun v hv => he v (Or.inl hv))
        (iht fun v hv => he v (Or.inr hv))
  | mul s t ihs iht =>
      exact congrArg₂ M.mul (ihs fun v hv => he v (Or.inl hv))
        (iht fun v hv => he v (Or.inr hv))

private theorem eval_update (M : ArithStruct) (t : ArithTerm) (ρ : Nat → M.Dom)
    {x : Nat} (hx : ¬ TermHasVar t x) (d : M.Dom) :
    evalTerm M (updateEnv ρ x d) t = evalTerm M ρ t := by
  apply eval_agree
  intro v hv
  have hvx : v ≠ x := fun e => hx (e ▸ hv)
  simp [updateEnv, hvx]

private def Rel (b : Bool) (M : ArithStruct) (s t : M.Dom) : Prop :=
  if b then M.lt s t else s = t

-- Each link binds the same hub locally, so its value can vary between atoms.
private def link (b : Bool) (h : Nat) (t : ArithTerm) (x : Nat) : ArithForm :=
  .ex h (.and (.eq (.var x) (.var h))
    (if b then .lt t (.var h) else .eq t (.var h)))

private theorem link_good (b) {h t x} (ht : IsFlatTerm t) : Good h (link b h t x) := by
  cases b
  · exact goodEx (goodAnd (goodEq h (.var x) trivial) (goodEq h t ht))
  · exact goodEx (goodAnd (goodEq h (.var x) trivial) (goodLt h t ht))

private theorem link_free (b) {h t x v} (hx : x ≠ h) (ht : ¬ TermHasVar t h) :
    FormHasFreeVar (link b h t x) v ↔ v = x ∨ TermHasVar t v := by
  cases b <;> simp only [link, Bool.false_eq_true, ↓reduceIte,
    FormHasFreeVar, TermHasVar] <;> grind

private theorem link_sat (b) (M : ArithStruct) (ρ : Nat → M.Dom) {h t x}
    (hx : x ≠ h) (ht : ¬ TermHasVar t h) :
    Sat M ρ (link b h t x) ↔ Rel b M (evalTerm M ρ t) (ρ x) := by
  cases b <;> simp [link, Rel, Sat, evalTerm, updateEnv, hx, eval_update M t ρ ht]

private def termCap : ArithTerm → Nat
  | .zero => 0
  | .var x => x + 1
  | .succ t => termCap t
  | .add s t | .mul s t => max (termCap s) (termCap t)

private theorem term_lt {t v} (hv : TermHasVar t v) : v < termCap t := by
  induction t with
  | zero => exact hv.elim
  | var x =>
      change x = v at hv
      simp [termCap, hv]
  | succ t ih => exact ih hv
  | add s t ihs iht | mul s t ihs iht =>
      change TermHasVar s v ∨ TermHasVar t v at hv
      change v < max (termCap s) (termCap t)
      exact hv.elim (fun hs => Nat.lt_of_lt_of_le (ihs hs) (Nat.le_max_left ..))
        (fun ht => Nat.lt_of_lt_of_le (iht ht) (Nat.le_max_right ..))

private theorem term_absent {t h} (ht : termCap t ≤ h) : ¬ TermHasVar t h :=
  fun hv => (Nat.not_lt_of_ge ht) (term_lt hv)

private theorem term_absent_of_le {t h n} (ht : termCap t ≤ h) (hn : h ≤ n) :
    ¬ TermHasVar t n :=
  term_absent (Nat.le_trans ht hn)

private def bindOne (n : Nat) (f k : ArithForm) : ArithForm :=
  .ex n (.and f k)

private def bindTwo (n : Nat) (f g k : ArithForm) : ArithForm :=
  .ex n (.ex (n + 1) (.and f (.and g k)))

private theorem one_sat (M : ArithStruct) (ρ : Nat → M.Dom) {n f k s}
    (hs : ¬ TermHasVar s n) {P : M.Dom → Prop}
    (hf : ∀ σ, Sat M σ f ↔ σ n = evalTerm M σ s)
    (hk : ∀ a, Sat M (updateEnv ρ n a) k ↔ P a) :
    Sat M ρ (bindOne n f k) ↔ P (evalTerm M ρ s) := by
  simp [bindOne, Sat, hf, hk, eval_update M s _ hs, updateEnv]

private theorem two_sat (M : ArithStruct) (ρ : Nat → M.Dom) {n f g k s t}
    (hs : ¬ TermHasVar s n) (hs' : ¬ TermHasVar s (n + 1))
    (ht : ¬ TermHasVar t n) (ht' : ¬ TermHasVar t (n + 1))
    {P : M.Dom → M.Dom → Prop}
    (hf : ∀ σ, Sat M σ f ↔ σ n = evalTerm M σ s)
    (hg : ∀ σ, Sat M σ g ↔ σ (n + 1) = evalTerm M σ t)
    (hk : ∀ a b, Sat M (updateEnv (updateEnv ρ n a) (n + 1) b) k ↔ P a b) :
    Sat M ρ (bindTwo n f g k) ↔ P (evalTerm M ρ s) (evalTerm M ρ t) := by
  simp only [bindTwo, Sat, hf, hg, hk, eval_update M s _ hs, eval_update M s _ hs',
    eval_update M t _ ht, eval_update M t _ ht']
  simp [updateEnv]

private def ValueSpec (h x : Nat) (t : ArithTerm) (f : ArithForm) : Prop :=
  Good h f ∧ (∀ v, FormHasFreeVar f v ↔ v = x ∨ TermHasVar t v) ∧
    ∀ (M : ArithStruct) (ρ : Nat → M.Dom), Sat M ρ f ↔ ρ x = evalTerm M ρ t

private theorem value_link {h t x} (hx : x ≠ h)
    (ht : termCap t ≤ h) (hf : IsFlatTerm t) : ValueSpec h x t (link false h t x) :=
  ⟨link_good false hf, fun _ => link_free false hx (term_absent ht),
    fun M ρ => (link_sat false M ρ hx (term_absent ht)).trans eq_comm⟩

private def binTerm (b : Bool) (s t : ArithTerm) : ArithTerm :=
  if b then .mul s t else .add s t

private theorem bin_eval (b : Bool) (M : ArithStruct) (ρ : Nat → M.Dom)
    (s t : ArithTerm) :
    evalTerm M ρ (binTerm b s t) =
      if b then M.mul (evalTerm M ρ s) (evalTerm M ρ t)
      else M.add (evalTerm M ρ s) (evalTerm M ρ t) := by
  cases b <;> rfl

private theorem bin_flat (b : Bool) (n : Nat) :
    IsFlatTerm (binTerm b (.var n) (.var (n + 1))) := by
  cases b <;> trivial

private theorem bin_vars (b : Bool) (s t : ArithTerm) (v : Nat) :
    TermHasVar (binTerm b s t) v ↔ TermHasVar s v ∨ TermHasVar t v := by
  cases b <;> rfl

private theorem value_succ {h n x t f} (hn : h < n) (hxn : x < n) (hx : x ≠ h)
    (ht : termCap t ≤ h) (hf : ValueSpec h n t f) :
    ValueSpec h x (.succ t) (bindOne n f (link false h (.succ (.var n)) x)) := by
  have hh : ¬ TermHasVar (.succ (.var n)) h := by
    change n ≠ h
    omega
  refine ⟨goodEx (goodAnd hf.1 (link_good false trivial)), ?_, ?_⟩
  · intro v
    have hv (he : TermHasVar t v) : v < n := by
      have := term_lt he
      omega
    simp only [bindOne, FormHasFreeVar, hf.2.1, link_free false hx hh, TermHasVar]
    grind
  · intro M ρ
    apply one_sat M ρ (P := fun a => ρ x = M.succ a) (term_absent_of_le ht (Nat.le_of_lt hn)) (hf.2.2 M)
    intro a
    rw [link_sat false _ _ hx hh]
    simp [Rel, evalTerm, updateEnv, show x ≠ n by omega, eq_comm]

private theorem value_bin (b : Bool) {h n x s t f g}
    (hn : h < n) (hxn : x < n) (hx : x ≠ h)
    (hs : termCap s ≤ h) (ht : termCap t ≤ h)
    (hf : ValueSpec h n s f) (hg : ValueSpec h (n + 1) t g) :
    ValueSpec h x (binTerm b s t)
      (bindTwo n f g (link false h (binTerm b (.var n) (.var (n + 1))) x)) := by
  have hh : ¬ TermHasVar (binTerm b (.var n) (.var (n + 1))) h := by
    rw [bin_vars]
    change ¬ (n = h ∨ n + 1 = h)
    omega
  refine ⟨goodEx (goodEx (goodAnd hf.1 (goodAnd hg.1 (link_good false (bin_flat b n))))),
    ?_, ?_⟩
  · intro v
    have hvs (he : TermHasVar s v) : v < n := by
      have := term_lt he
      omega
    have hvt (he : TermHasVar t v) : v < n := by
      have := term_lt he
      omega
    simp only [bindTwo, FormHasFreeVar, hf.2.1, hg.2.1, link_free false hx hh,
      bin_vars, TermHasVar]
    grind
  · intro M ρ
    rw [bin_eval]
    apply two_sat M ρ (P := fun a d => ρ x = if b then M.mul a d else M.add a d)
      (term_absent_of_le hs (by omega)) (term_absent_of_le hs (by omega))
      (term_absent_of_le ht (by omega)) (term_absent_of_le ht (by omega)) (hf.2.2 M) (hg.2.2 M)
    intro a d
    rw [link_sat false _ _ hx hh]
    cases b <;> simp [Rel, binTerm, evalTerm, updateEnv, show x ≠ n by omega,
      show x ≠ n + 1 by omega, eq_comm]

private def valueCode (h : Nat) : ArithTerm → Nat → Nat → ArithForm
  | .zero, _, x => link false h .zero x
  | .var y, _, x => link false h (.var y) x
  | .succ t, n, x =>
      bindOne n (valueCode h t (n + 1) n) (link false h (.succ (.var n)) x)
  | .add s t, n, x =>
      bindTwo n (valueCode h s (n + 2) n) (valueCode h t (n + 2) (n + 1))
        (link false h (binTerm false (.var n) (.var (n + 1))) x)
  | .mul s t, n, x =>
      bindTwo n (valueCode h s (n + 2) n) (valueCode h t (n + 2) (n + 1))
        (link false h (binTerm true (.var n) (.var (n + 1))) x)

private theorem value_spec {h t n x} (ht : termCap t ≤ h) (hn : h < n)
    (hxn : x < n) (hx : x ≠ h) : ValueSpec h x t (valueCode h t n x) := by
  induction t generalizing n x with
  | zero => exact value_link hx ht trivial
  | var y => exact value_link hx ht trivial
  | succ t ih =>
      exact value_succ hn hxn hx ht (ih ht (by omega) (by omega) (by omega))
  | add s t ihs iht | mul s t ihs iht =>
      have hm : max (termCap s) (termCap t) ≤ h := ht
      have hs := Nat.le_trans (Nat.le_max_left (termCap s) (termCap t)) hm
      have ht' := Nat.le_trans (Nat.le_max_right (termCap s) (termCap t)) hm
      first
      | exact value_bin false hn hxn hx hs ht' (ihs hs (by omega) (by omega) (by omega))
          (iht ht' (by omega) (by omega) (by omega))
      | exact value_bin true hn hxn hx hs ht' (ihs hs (by omega) (by omega) (by omega))
          (iht ht' (by omega) (by omega) (by omega))

private def FormSpec (h : Nat) (f g : ArithForm) : Prop :=
  Good h g ∧ (∀ v, FormHasFreeVar g v ↔ FormHasFreeVar f v) ∧
    ∀ (M : ArithStruct) (ρ : Nat → M.Dom), Sat M ρ g ↔ Sat M ρ f

private def atomCode (b : Bool) (h : Nat) (s t : ArithTerm) : ArithForm :=
  bindTwo (h + 1) (valueCode h s (h + 3) (h + 1)) (valueCode h t (h + 3) (h + 2))
    (link b h (.var (h + 1)) (h + 2))

private theorem atom_spec (b : Bool) {h s t} (hs : termCap s ≤ h) (ht : termCap t ≤ h) :
    FormSpec h (if b then .lt s t else .eq s t) (atomCode b h s t) := by
  have hf : ValueSpec h (h + 1) s (valueCode h s (h + 3) (h + 1)) :=
    value_spec hs (by omega) (by omega) (by omega)
  have hg : ValueSpec h (h + 2) t (valueCode h t (h + 3) (h + 2)) :=
    value_spec ht (by omega) (by omega) (by omega)
  have hx : h + 2 ≠ h := by omega
  have hh : ¬ TermHasVar (.var (h + 1)) h := by
    change h + 1 ≠ h
    omega
  refine ⟨goodEx (goodEx (goodAnd hf.1 (goodAnd hg.1 (link_good b trivial)))), ?_, ?_⟩
  · intro v
    have hvs (he : TermHasVar s v) : v < h + 1 := by
      have := term_lt he
      omega
    have hvt (he : TermHasVar t v) : v < h + 1 := by
      have := term_lt he
      omega
    cases b <;>
      simp only [atomCode, bindTwo, FormHasFreeVar, hf.2.1, hg.2.1, link_free _ hx hh,
        TermHasVar, Bool.false_eq_true, ↓reduceIte] <;> grind
  · intro M ρ
    have hr : Sat M ρ (if b then .lt s t else .eq s t) ↔
        Rel b M (evalTerm M ρ s) (evalTerm M ρ t) := by
      cases b <;> rfl
    rw [hr]
    apply two_sat M ρ (P := Rel b M)
      (term_absent_of_le hs (by omega)) (term_absent_of_le hs (by omega))
      (term_absent_of_le ht (by omega)) (term_absent_of_le ht (by omega)) (hf.2.2 M) (hg.2.2 M)
    intro a d
    rw [link_sat b _ _ hx hh]
    simp [evalTerm, updateEnv]

private def formCap : ArithForm → Nat
  | .eq s t | .lt s t => max (termCap s) (termCap t)
  | .bot => 0
  | .and f g | .or f g | .imp f g => max (formCap f) (formCap g)
  | .all x f | .ex x f => max (x + 1) (formCap f)

private def formCode (h : Nat) : ArithForm → ArithForm
  | .eq s t => atomCode false h s t
  | .lt s t => atomCode true h s t
  | .bot => .bot
  | .and f g => .and (formCode h f) (formCode h g)
  | .or f g => .or (formCode h f) (formCode h g)
  | .imp f g => .imp (formCode h f) (formCode h g)
  | .all x f => .all x (formCode h f)
  | .ex x f => .ex x (formCode h f)

private theorem form_spec {h f} (hf : formCap f ≤ h) : FormSpec h f (formCode h f) := by
  induction f with
  | eq s t =>
      exact atom_spec false (Nat.le_trans (Nat.le_max_left ..) hf)
        (Nat.le_trans (Nat.le_max_right ..) hf)
  | lt s t =>
      exact atom_spec true (Nat.le_trans (Nat.le_max_left ..) hf)
        (Nat.le_trans (Nat.le_max_right ..) hf)
  | bot => exact ⟨⟨trivial, fun _ _ e => e.elim⟩, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
      have sf := ihf (Nat.le_trans (Nat.le_max_left ..) hf)
      have sg := ihg (Nat.le_trans (Nat.le_max_right ..) hf)
      refine ⟨?_, ?_, ?_⟩
      · exact goodAnd sf.1 sg.1
      · intro v
        simp only [formCode, FormHasFreeVar, sf.2.1, sg.2.1]
      · intro M ρ
        simp only [formCode, Sat, sf.2.2, sg.2.2]
  | all x f ih | ex x f ih =>
      have sf := ih (Nat.le_trans (Nat.le_max_right ..) hf)
      refine ⟨?_, ?_, ?_⟩
      · exact sf.1
      · intro v
        simp only [formCode, FormHasFreeVar, sf.2.1]
      · intro M ρ
        simp only [formCode, Sat, sf.2.2]

private theorem reduction (f : ArithForm) :
    ∃ g : ArithForm, IsFlatAtom g ∧ IsStarGraph g ∧ IsAcyclic g ∧
      (∀ v, FormHasFreeVar g v ↔ FormHasFreeVar f v) ∧
      (∀ (M : ArithStruct) (ρ : Nat → M.Dom), Sat M ρ g ↔ Sat M ρ f) := by
  let h := formCap f
  have hs : FormSpec h f (formCode h f) := form_spec (Nat.le_refl h)
  exact ⟨formCode h f, hs.1.1, ⟨h, hs.1.2⟩, acyclic hs.1, hs.2.1, hs.2.2⟩

private theorem q_model (M : ArithStruct)
    (h₁ : ∀ a, M.succ a ≠ M.zero)
    (h₂ : ∀ a b, M.succ a = M.succ b → a = b)
    (h₃ : ∀ a, a = M.zero ∨ ∃ b, a = M.succ b)
    (h₄ : ∀ a, M.add a M.zero = a)
    (h₅ : ∀ a b, M.add a (M.succ b) = M.succ (M.add a b))
    (h₆ : ∀ a, M.mul a M.zero = M.zero)
    (h₇ : ∀ a b, M.mul a (M.succ b) = M.add (M.mul a b) a)
    (h₈ : ∀ a, ¬ M.lt a M.zero)
    (h₉ : ∀ a b, M.lt a (M.succ b) ↔ M.lt a b ∨ a = b) :
    ModelsTheory M robinsonQ := by
  intro f hf ρ
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [Sat, negForm, evalTerm, updateEnv] using h₁
  · simpa [Sat, evalTerm, updateEnv] using h₂
  · simpa [Sat, evalTerm, updateEnv] using h₃
  · simpa [Sat, evalTerm, updateEnv] using h₄
  · simpa [Sat, evalTerm, updateEnv] using h₅
  · simpa [Sat, evalTerm, updateEnv] using h₆
  · simpa [Sat, evalTerm, updateEnv] using h₇
  · simpa [Sat, negForm, evalTerm, updateEnv] using h₈
  · simpa [Sat, evalTerm, updateEnv] using fun a b => ⟨(h₉ a b).mp, (h₉ a b).mpr⟩

private def standard : ArithStruct :=
  ⟨Nat, 0, Nat.succ, Nat.add, Nat.mul, Nat.lt⟩

private theorem standard_q : ModelsTheory standard robinsonQ := by
  apply q_model standard
  · exact Nat.succ_ne_zero
  · exact fun _ _ => Nat.succ.inj
  · intro a
    cases a with
    | zero => exact Or.inl rfl
    | succ b => exact Or.inr ⟨b, rfl⟩
  · exact Nat.add_zero
  · exact Nat.add_succ
  · exact Nat.mul_zero
  · exact Nat.mul_succ
  · exact Nat.not_lt_zero
  · intro a b
    change Nat at a b
    change a < b + 1 ↔ a < b ∨ a = b
    omega

private def optAdd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

private def optMul : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a * b)
  | some a, none => if a = 0 then some 0 else none
  | none, some b => if b = 0 then some 0 else none
  | none, none => none

private def optLt : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a < b

private def extended : ArithStruct :=
  ⟨Option Nat, some 0, Option.map Nat.succ, optAdd, optMul, optLt⟩

private theorem extended_q : ModelsTheory extended robinsonQ := by
  apply q_model extended
  · intro a
    cases a <;> simp [extended]
  · intro a b
    cases a <;> cases b <;> simp [extended]
  · intro a
    cases a with
    | none => exact Or.inr ⟨none, rfl⟩
    | some a =>
        cases a with
        | zero => exact Or.inl rfl
        | succ b => exact Or.inr ⟨some b, rfl⟩
  · intro a
    cases a <;> simp [extended, optAdd]
  · intro a b
    cases a <;> cases b <;> simp [extended, optAdd, Nat.add_assoc]
  · intro a
    cases a <;> simp [extended, optMul]
  · intro a b
    change optMul a (Option.map Nat.succ b) = optAdd (optMul a b) a
    cases a with
    | none => cases b <;> simp [optMul, optAdd]
    | some a =>
        cases b with
        | none =>
            cases a <;> simp [optMul, optAdd]
        | some b => simp [optMul, optAdd, Nat.mul_succ]
  · intro a
    cases a <;> simp [extended, optLt]
  · intro a b
    cases a <;> cases b <;> simp [extended, optLt]
    omega

private def witness : ArithForm := .ex 0 (.eq (.succ (.var 0)) (.var 0))

private theorem witness_sentence : IsSentence witness := by
  intro v
  simp [witness, FormHasFreeVar, TermHasVar, eq_comm]

private theorem witness_good : Good 0 witness := by
  refine ⟨⟨trivial, Or.inr ⟨0, rfl⟩⟩, ?_⟩
  intro u v e
  rcases e.2 with he | he
  · exact Or.inl he.1.symm
  · exact Or.inl he.1.symm

private theorem witness_rectified : IsRectified witness := ⟨trivial, fun h => h⟩

private theorem extended_witness : ModelsSentence extended witness :=
  fun _ => ⟨none, rfl⟩

private theorem standard_neg : ModelsSentence standard (negForm witness) := by
  intro ρ
  change (∃ d : Nat, Nat.succ d = d) → False
  rintro ⟨d, hd⟩
  omega

private theorem completeness (T : ArithForm → Prop) :
    IsComplete T ↔ IsAcyclicallyComplete T := by
  constructor
  · intro H f hf _ _
    exact H f hf
  · intro H f hf
    obtain ⟨g, hg, _, ha, hv, hs⟩ := reduction f
    have sg : IsSentence g := fun v h => hf v ((hv v).mp h)
    rcases H g sg hg ha with ep | en
    · exact Or.inl (fun M hm ρ => (hs M ρ).mp (ep M hm ρ))
    · exact Or.inr (fun M hm ρ h => en M hm ρ ((hs M ρ).mpr h))

private theorem refutations {T : ArithForm → Prop} {M₁ M₂ : ArithStruct} {g : ArithForm}
    (m₁ : ModelsTheory M₁ T) (m₂ : ModelsTheory M₂ T)
    (sg : IsSentence g) (fg : IsFlatAtom g) (ag : IsAcyclic g)
    (p₁ : ModelsSentence M₁ g) (p₂ : ModelsSentence M₂ (negForm g)) :
    ¬ Entails T g ∧ ¬ Entails T (negForm g) ∧ ¬ IsAcyclicallyComplete T := by
  let ρ₁ : Nat → M₁.Dom := fun _ => M₁.zero
  let ρ₂ : Nat → M₂.Dom := fun _ => M₂.zero
  have ep : ¬ Entails T g := fun he => p₂ ρ₂ (he M₂ m₂ ρ₂)
  have en : ¬ Entails T (negForm g) := fun he => he M₁ m₁ ρ₁ (p₁ ρ₁)
  exact ⟨ep, en, fun H => (H g sg fg ag).elim ep en⟩

end OMA.Mo451072

open OMA.Mo451072 in
theorem OMA.solution : type_of% @OMA.S_mo_451072.main := by
  refine ⟨reduction, completeness, ?_, ?_⟩
  · intro T M₁ M₂ f m₁ m₂ sf p₁ p₂
    obtain ⟨g, fg, _, ag, hv, hs⟩ := reduction f
    have sg : IsSentence g := fun v h => sf v ((hv v).mp h)
    have q₁ : ModelsSentence M₁ g := fun ρ => (hs M₁ ρ).mpr (p₁ ρ)
    have q₂ : ModelsSentence M₂ (negForm g) := fun ρ hg => p₂ ρ ((hs M₂ ρ).mp hg)
    exact ⟨g, sg, fg, ag, q₁, q₂, refutations m₁ m₂ sg fg ag q₁ q₂⟩
  · have ag := acyclic witness_good
    have fg := witness_good.1
    exact ⟨extended, standard, witness, extended_q, standard_q, witness_sentence, fg, ag,
      witness_rectified, extended_witness, standard_neg,
      (refutations extended_q standard_q witness_sentence fg ag extended_witness standard_neg).2.2⟩
