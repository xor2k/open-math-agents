import OMAStatements.S_mo_475517
open OMA.S_mo_475517
open FirstOrder Language
namespace Diag475517

abbrev Bits := ℕ → Bool
abbrev Graph := ℕ → ℕ → Prop

def Good (r l : Graph) (x : Bits) (v : ℕ → Prop) : Prop :=
  ∀ a, v a ↔ (∀ b, r b a → ¬ v b) ∧ (∀ b, l b a → x b ≠ true)

lemma Good.unique {r l : Graph} {x : Bits} {v w : ℕ → Prop}
    (hw : WellFounded r) (hv : Good r l x v) (hu : Good r l x w) (a : ℕ) :
    v a ↔ w a := by
  induction a using hw.induction with
  | h a ih =>
    rw [hv a, hu a]
    exact and_congr (forall_congr' fun b => imp_congr_right fun h => not_congr (ih b h)) Iff.rfl

lemma good_exists (r l : Graph) (x : Bits) (hw : WellFounded r) :
    ∃ v, Good r l x v := by
  let F (a : ℕ) (g : ∀ b, r b a → Prop) : Prop :=
    (∀ b (h : r b a), ¬ g b h) ∧ (∀ b, l b a → x b ≠ true)
  refine ⟨hw.fix F, fun a => ?_⟩
  rw [WellFounded.fix_eq hw F a]

lemma acc_no_path {r : Graph} {a : ℕ} (h : Acc r a) :
    ∀ f : ℕ → ℕ, f 0 = a → ¬ (∀ n, r (f (n + 1)) (f n)) := by
  induction h with
  | intro a _ ih =>
    intro f h0 hf
    exact ih (f 1) (h0 ▸ hf 0) (fun n => f (n + 1)) rfl (fun n => hf (n + 1))

lemma path_of_not_wf (r : Graph) (h : ¬ WellFounded r) :
    ∃ f : ℕ → ℕ, ∀ n, r (f (n + 1)) (f n) := by
  classical
  have ha : ∃ a, ¬ Acc r a := by
    by_contra hn
    push Not at hn
    exact h ⟨hn⟩
  have step (a : ℕ) (ha : ¬ Acc r a) : ∃ b, r b a ∧ ¬ Acc r b := by
    by_contra hn
    push Not at hn
    exact ha (Acc.intro a hn)
  let next (a : {a // ¬ Acc r a}) : {a // ¬ Acc r a} :=
    ⟨(step a a.2).choose, (step a a.2).choose_spec.2⟩
  let seq : ℕ → {a // ¬ Acc r a} := fun n => Nat.rec ⟨ha.choose, ha.choose_spec⟩
    (fun _ a => next a) n
  exact ⟨fun n => (seq n).1, fun n => (step _ (seq n).2).choose_spec.1⟩

def Rep (s : Set Bits) : Prop :=
  ∃ r l : Graph, WellFounded r ∧ ∀ x, ∃ v, Good r l x v ∧ (v 0 ↔ x ∈ s)

def joinR (r : ℕ → Graph) : Graph
  | 0, _ => False
  | b + 1, 0 => (Nat.unpair b).2 = 0
  | b + 1, a + 1 => (Nat.unpair b).1 = (Nat.unpair a).1 ∧
      r (Nat.unpair a).1 (Nat.unpair b).2 (Nat.unpair a).2

def joinL (l : ℕ → Graph) (b : ℕ) : ℕ → Prop
  | 0 => False
  | a + 1 => l (Nat.unpair a).1 b (Nat.unpair a).2

def joinV (v : ℕ → ℕ → Prop) : ℕ → Prop
  | 0 => ∀ i, ¬ v i 0
  | a + 1 => v (Nat.unpair a).1 (Nat.unpair a).2

lemma all_nodes (p : ℕ → Prop) :
    (∀ a, p a) ↔ p 0 ∧ ∀ i a, p (Nat.pair i a + 1) := by
  refine ⟨fun h => ⟨h 0, fun i a => h _⟩, ?_⟩
  rintro ⟨h0, hs⟩ (a | a)
  · exact h0
  · simpa only [Nat.pair_unpair] using hs (Nat.unpair a).1 (Nat.unpair a).2

lemma join_wf (r : ℕ → Graph) (hw : ∀ i, WellFounded (r i)) :
    WellFounded (joinR r) := by
  have hs (i a : ℕ) : Acc (joinR r) (Nat.pair i a + 1) := by
    induction a using (hw i).induction with
    | h a ih =>
      apply Acc.intro
      rw [all_nodes]
      constructor
      · simp [joinR]
      · intro j b hb
        simp [joinR] at hb
        obtain ⟨rfl, hb⟩ := hb
        exact ih b hb
  refine ⟨(all_nodes _).2 ⟨?_, hs⟩⟩
  apply Acc.intro
  rw [all_nodes]
  exact ⟨by simp [joinR], fun i a _ => hs i a⟩

lemma join_good {r l : ℕ → Graph} {v : ℕ → ℕ → Prop} {x : Bits}
    (h : ∀ i, Good (r i) (l i) x (v i)) :
    Good (joinR r) (joinL l) x (joinV v) := by
  unfold Good
  rw [all_nodes]
  constructor
  · rw [all_nodes (fun b => joinR r b 0 → ¬ joinV v b)]
    simp [joinV, joinR, joinL]
  · intro j a
    rw [all_nodes (fun b => joinR r b (Nat.pair j a + 1) → ¬ joinV v b)]
    simp only [joinV, joinR, joinL, Nat.unpair_pair,
      false_implies, true_and]
    rw [h j a]
    constructor
    · rintro ⟨hr, hl⟩
      exact ⟨fun i b ⟨e, hb⟩ => e.symm ▸ hr b hb, hl⟩
    · rintro ⟨hr, hl⟩
      exact ⟨fun b hb => hr j b ⟨rfl, hb⟩, hl⟩

lemma rep_nor (s : ℕ → Set Bits) (h : ∀ i, Rep (s i)) :
    Rep {x | ∀ i, x ∉ s i} := by
  classical
  choose r l hw he using h
  refine ⟨joinR r, joinL l, join_wf r hw, fun x => ?_⟩
  choose v hv hs using fun i => he i x
  exact ⟨joinV v, join_good hv, forall_congr' fun i => not_congr (hs i)⟩

lemma rep_compl {s : Set Bits} (h : Rep s) : Rep sᶜ := by
  convert rep_nor (fun _ => s) (fun _ => h) using 1
  ext x
  simp

lemma rep_union (s : ℕ → Set Bits) (h : ∀ i, Rep (s i)) :
    Rep (⋃ i, s i) := by
  have hc := rep_compl (rep_nor s h)
  convert hc using 1
  ext x
  simp

lemma rep_off (i : ℕ) : Rep {x | x i ≠ true} := by
  let l : Graph := fun b a => a = 0 ∧ b = i
  refine ⟨fun _ _ => False, l, ⟨fun a => Acc.intro a (fun _ h => h.elim)⟩, fun x => ?_⟩
  refine ⟨fun a => ∀ b, l b a → x b ≠ true, ?_, ?_⟩
  · intro a
    simp
  · simp [l]

lemma rep_on (i : ℕ) : Rep {x | x i = true} := by
  convert rep_compl (rep_off i) using 1
  ext x
  cases h : x i <;> simp [h]

lemma rep_empty : Rep (∅ : Set Bits) := by
  have hu : Rep (Set.univ : Set Bits) := by
    exact ⟨fun _ _ => False, fun _ _ => False,
      ⟨fun a => Acc.intro a (fun _ h => h.elim)⟩, fun _ => ⟨fun _ => True, by intro a; simp, by simp⟩⟩
  simpa using rep_compl hu

abbrev repSpace : MeasurableSpace Bits where
  MeasurableSet' := Rep
  measurableSet_empty := rep_empty
  measurableSet_compl := fun _ => rep_compl
  measurableSet_iUnion := rep_union

lemma rep_measurable {s : Set Bits} (hs : MeasurableSet s) : Rep s := by
  have h : @Measurable Bits Bits repSpace inferInstance id := by
    apply @measurable_pi_lambda Bits ℕ (fun _ => Bool) repSpace _ id
    intro i u hu
    change Rep {x | x i ∈ u}
    by_cases ht : true ∈ u <;> by_cases hf : false ∈ u
    · convert rep_compl rep_empty using 1
      ext x
      cases h : x i <;> simp [h, ht, hf]
    · convert rep_on i using 1
      ext x
      cases h : x i <;> simp [h, ht, hf]
    · convert rep_off i using 1
      ext x
      cases h : x i <;> simp [h, ht, hf]
    · convert rep_empty using 1
      ext x
      cases h : x i <;> simp [h, ht, hf]
  exact h hs
def sp (a b : ℕ) : ℕ := (a + b) * (a + b) + a

lemma sp_inj {a b c d : ℕ} (h : sp a b = sp c d) : (a, b) = (c, d) := by
  have bound (m n k : ℕ) (hm : m < n) (hk : k ≤ m) :
      m * m + k < n * n := by
    calc
      _ < (m + 1) * (m + 1) := by nlinarith
      _ ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  unfold sp at h
  have hs : a + b = c + d := by
    rcases lt_trichotomy (a + b) (c + d) with hl | he | hg
    · have hh := bound (a + b) (c + d) a hl (by omega)
      omega
    · exact he
    · have hh := bound (c + d) (a + b) c hg (by omega)
      omega
  rw [hs] at h
  congr <;> omega

def readR (x : Bits) : Graph := fun b a => x (sp b a + sp b a) = true

def readL (x : Bits) : Graph := fun b a => x (sp b a + sp b a + 1) = true

lemma exists_code (r l : Graph) : ∃ x, readR x = r ∧ readL x = l := by
  classical
  let x : Bits := fun n => decide
    ((∃ a b, n = sp a b + sp a b ∧ r a b) ∨
     (∃ a b, n = sp a b + sp a b + 1 ∧ l a b))
  refine ⟨x, ?_, ?_⟩
  · funext a b
    apply propext
    simp only [readR, x, decide_eq_true_eq]
    constructor
    · rintro (⟨c, d, h, hr⟩ | ⟨c, d, h, _⟩)
      · have he : (a, b) = (c, d) := sp_inj (by omega)
        cases he
        exact hr
      · omega
    · exact fun h => Or.inl ⟨a, b, rfl, h⟩
  · funext a b
    apply propext
    simp only [readL, x, decide_eq_true_eq]
    constructor
    · rintro (⟨c, d, h, _⟩ | ⟨c, d, h, hl⟩)
      · omega
      · have he : (a, b) = (c, d) := sp_inj (by omega)
        cases he
        exact hl
    · exact fun h => Or.inr ⟨a, b, rfl, h⟩

def Path (x y : Bits) : Prop :=
  (∀ n, ∃ a, y (sp n a + 1) = true) ∧
  ∀ n a b, y (sp n a + 1) = true → y (sp (n + 1) b + 1) = true → readR x b a

def Satisfies (x y : Bits) : Prop :=
  Path x y ∨
    ((y 0 = true ↔ y 1 ≠ true) ∧ Good (readR x) (readL x) x (fun a => y (a + 1) = true))

lemma path_impossible {x y : Bits} (hw : WellFounded (readR x)) (h : Path x y) : False := by
  classical
  choose f hf using h.1
  exact acc_no_path (hw.apply (f 0)) f rfl (fun n => h.2 n _ _ (hf n) (hf (n + 1)))

lemma satisfies_total (x : Bits) : ∃ y, Satisfies x y := by
  classical
  by_cases hw : WellFounded (readR x)
  · obtain ⟨v, hv⟩ := good_exists _ _ x hw
    let y : Bits
      | 0 => decide (¬ v 0)
      | n + 1 => decide (v n)
    refine ⟨y, Or.inr ⟨by simp [y], ?_⟩⟩
    simpa [y, Good] using hv
  · obtain ⟨f, hf⟩ := path_of_not_wf _ hw
    let y : Bits := fun k => decide (∃ n, k = sp n (f n) + 1)
    have hy (n a : ℕ) : y (sp n a + 1) = true ↔ a = f n := by
      simp only [y, decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm⟩
        have h : (n, a) = (m, f m) := sp_inj (by omega)
        cases h
        rfl
      · rintro rfl
        exact ⟨n, rfl⟩
    refine ⟨y, Or.inl ⟨fun n => ⟨f n, (hy _ _).2 rfl⟩, ?_⟩⟩
    intro n a b ha hb
    rw [(hy _ _).1 ha, (hy _ _).1 hb]
    exact hf n

lemma no_measurable_selector (z : Bits → Bits) (hz : Measurable z)
    (hs : ∀ x, Satisfies x (z x)) : False := by
  let s : Set Bits := {x | z x 0 = true}
  have hm : MeasurableSet s := (measurable_pi_apply 0).comp hz (measurableSet_singleton true)
  obtain ⟨r, l, hw, hr⟩ := rep_measurable hm
  obtain ⟨x, er, el⟩ := exists_code r l
  obtain ⟨v, hv, hvr⟩ := hr x
  rcases hs x with hp | ⟨hh, hg⟩
  · exact path_impossible (er.symm ▸ hw) hp
  · rw [er, el] at hg
    have hu := Good.unique hw hv hg 0
    change (v 0 ↔ z x 0 = true) at hvr
    change (v 0 ↔ z x 1 = true) at hu
    tauto
abbrev TT (n : ℕ) := arithmeticLanguage.Term (Empty ⊕ Fin n)
abbrev FF (n : ℕ) := arithmeticLanguage.BoundedFormula Empty n

def tv {n : ℕ} (a : Fin n) : TT n := .var (.inr a)

def tc {n : ℕ} (b : Bool) : TT n := .func (.inl ⟨b, rfl⟩) Fin.elim0

def top2 {n : ℕ} (b : Bool) (s t : TT n) : TT n :=
  .func (.inr ⟨b, rfl⟩) (fun i => if i = 0 then s else t)

def tp {n : ℕ} (s t : TT n) : TT n :=
  let u := top2 false s t
  top2 false (top2 true u u) s

def ts {n : ℕ} (s : TT n) : TT n := top2 false s (tc true)

def tr {n : ℕ} (b : Bool) (s : TT n) : FF n :=
  .rel ⟨b, rfl⟩ (fun _ => s)

def te {n : ℕ} (b : Bool) (s t : TT n) : FF n :=
  let u := tp s t
  tr false (if b then ts (top2 false u u) else top2 false u u)

def tq {n : ℕ} (s t : TT n) : FF n := tr true (ts (tp s t))

def ppath : FF 0 :=
  (.all (.ex (tq (tv (Fin.last 0).castSucc) (tv (Fin.last 1))))) ⊓
  (.all (.all (.all (
      let n := tv (Fin.last 0).castSucc.castSucc
      let a := tv (Fin.last 1).castSucc
      let b := tv (Fin.last 2)
      (tq n a).imp ((tq (ts n) b).imp (te false b a))))))

def pgood : FF 0 :=
  (BoundedFormula.iff (tr true (tc false)) (tr true (tc true)).not) ⊓
  (.all (
    let a := tv (Fin.last 0)
    let a' := tv (Fin.last 0).castSucc
    let b := tv (Fin.last 1)
    BoundedFormula.iff (tr true (ts a))
      ((.all ((te false b a').imp (tr true (ts b)).not)) ⊓
       (.all ((te true b a').imp (tr false b).not)))))

def sentence : arithmeticLanguage.Sentence := ppath ⊔ pgood

def rt (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (s : TT n) : ℕ :=
  @Term.realize _ ℕ (arithmeticStructure x y) _ (Sum.elim (fun e : Empty => e.elim) v) s

def rf (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (p : FF n) : Prop :=
  @BoundedFormula.Realize _ ℕ (arithmeticStructure x y) _ _ p (fun e : Empty => e.elim) v

@[simp] lemma rt_v (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    rt x y v (tv i) = v i := rfl

@[simp] lemma rt_c0 (x y : Bits) {n : ℕ} (v : Fin n → ℕ) :
    rt x y v (tc false) = 0 := rfl

@[simp] lemma rt_c1 (x y : Bits) {n : ℕ} (v : Fin n → ℕ) :
    rt x y v (tc true) = 1 := rfl

@[simp] lemma rt_add (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (s t : TT n) :
    rt x y v (top2 false s t) = rt x y v s + rt x y v t := rfl

@[simp] lemma rt_mul (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (s t : TT n) :
    rt x y v (top2 true s t) = rt x y v s * rt x y v t := rfl

@[simp] lemma rt_p (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (s t : TT n) :
    rt x y v (tp s t) = sp (rt x y v s) (rt x y v t) := rfl

@[simp] lemma rt_s (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (s : TT n) :
    rt x y v (ts s) = rt x y v s + 1 := rfl

@[simp] lemma rf_x (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (s : TT n) :
    rf x y v (tr false s) ↔ x (rt x y v s) = true := Iff.rfl

@[simp] lemma rf_y (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (s : TT n) :
    rf x y v (tr true s) ↔ y (rt x y v s) = true := Iff.rfl

@[simp] lemma rf_all (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (p : FF (n + 1)) :
    rf x y v p.all ↔ ∀ a, rf x y (Fin.snoc v a) p := by
  let _ : arithmeticLanguage.Structure ℕ := arithmeticStructure x y
  exact BoundedFormula.realize_all

@[simp] lemma rf_ex (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (p : FF (n + 1)) :
    rf x y v p.ex ↔ ∃ a, rf x y (Fin.snoc v a) p := by
  let _ : arithmeticLanguage.Structure ℕ := arithmeticStructure x y
  exact BoundedFormula.realize_ex

@[simp] lemma rf_imp (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (p q : FF n) :
    rf x y v (p.imp q) ↔ (rf x y v p → rf x y v q) := by
  let _ : arithmeticLanguage.Structure ℕ := arithmeticStructure x y
  exact BoundedFormula.realize_imp

@[simp] lemma rf_not (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (p : FF n) :
    rf x y v p.not ↔ ¬ rf x y v p := by
  let _ : arithmeticLanguage.Structure ℕ := arithmeticStructure x y
  exact BoundedFormula.realize_not

@[simp] lemma rf_iff (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (p q : FF n) :
    rf x y v (BoundedFormula.iff p q) ↔ (rf x y v p ↔ rf x y v q) := by
  let _ : arithmeticLanguage.Structure ℕ := arithmeticStructure x y
  exact BoundedFormula.realize_iff

@[simp] lemma rf_inf (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (p q : FF n) :
    rf x y v (p ⊓ q) ↔ (rf x y v p ∧ rf x y v q) := by
  let _ : arithmeticLanguage.Structure ℕ := arithmeticStructure x y
  exact BoundedFormula.realize_inf

@[simp] lemma rf_sup (x y : Bits) {n : ℕ} (v : Fin n → ℕ) (p q : FF n) :
    rf x y v (p ⊔ q) ↔ (rf x y v p ∨ rf x y v q) := by
  let _ : arithmeticLanguage.Structure ℕ := arithmeticStructure x y
  exact BoundedFormula.realize_sup

lemma realization (x y : Bits) : holds sentence x y ↔ Satisfies x y := by
  change rf x y _ sentence ↔ Satisfies x y
  simp only [sentence, ppath, pgood, tq, te, Satisfies, Good, Path, readR, readL,
    rf_sup, rf_inf, rf_all, rf_ex, rf_imp, rf_not, rf_iff, rf_x, rf_y,
    rt_v, rt_c0, rt_c1, rt_add, rt_s, rt_p, Fin.snoc_last, Fin.snoc_castSucc,
    Bool.false_eq_true, if_false, if_true]
end Diag475517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475517.main) := by
  open Diag475517 in
  intro h
  have ht (x : Bits) : ∃ y, holds sentence x y := by
    obtain ⟨y, hy⟩ := satisfies_total x
    exact ⟨y, (realization x y).2 hy⟩
  obtain ⟨z, hz, hs⟩ := h sentence ht
  exact no_measurable_selector z hz (fun x => (realization x (z x)).1 (hs x))
