import OMAStatements.S_mo_304435

/-!
# Two-cardinal functions of sentences and the continuum function

Source: https://mathoverflow.net/questions/304435
Credit: @Kay0k1
-/

namespace Mo304435

open FirstOrder Cardinal OMA.S_mo_304435 FirstOrder.Language

/-- Unary symbols. -/
inductive Un
  | P | Q | U (i : ℕ)

/-- Relation symbols: unary ones, one binary and one ternary. -/
def Re : ℕ → Type
  | 1 => Un
  | 2 => Unit
  | 3 => Unit
  | _ => Empty

/-- The language. -/
def LL : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Re⟩

def u1 (r : Un) : LL.Relations 1 := r
def e2 : LL.Relations 2 := ()
def g3 : LL.Relations 3 := ()

/-- A structure from its relations. -/
def mkS {A : Type} (U : Un → A → Prop) (E : A → A → Prop) (G : A → A → A → Prop) :
    LL.Structure A where
  funMap f := f.elim
  RelMap {n} r t := match n, r, t with
    | 1, r, t => U r (t 0)
    | 2, _, t => E (t 0) (t 1)
    | 3, _, t => G (t 0) (t 1) (t 2)
    | 0, r, _ => r.elim
    | (_ + 4), r, _ => r.elim

section rels
variable {A : Type} [LL.Structure A]
def rU (r : Un) (a : A) : Prop := Structure.RelMap (u1 r) ![a]
def rE (a b : A) : Prop := Structure.RelMap e2 ![a, b]
def rG (a b c : A) : Prop := Structure.RelMap g3 ![a, b, c]
end rels

/-- Two unary predicates agree. -/
def same (r s : Un) : LL.Sentence :=
  ∀' (((u1 r).boundedFormula₁ (&0)).iff ((u1 s).boundedFormula₁ (&0)))

/-- Extensionality of `U (i+1)` over `U i`. -/
def extS (i : ℕ) : LL.Sentence :=
  ∀' ∀' ((u1 (.U (i + 1))).boundedFormula₁ (&0) ⟹ (u1 (.U (i + 1))).boundedFormula₁ (&1) ⟹
    (∀' ((u1 (.U i)).boundedFormula₁ (&2) ⟹
      ((e2.boundedFormula₂ (&0) (&2)).iff (e2.boundedFormula₂ (&1) (&2))))) ⟹
    ((&0) =' (&1)))

/-- Any two elements of `U (i+1)` are comparable. -/
def cmpS (i : ℕ) : LL.Sentence :=
  ∀' ∀' ((u1 (.U (i + 1))).boundedFormula₁ (&0) ⟹ (u1 (.U (i + 1))).boundedFormula₁ (&1) ⟹
    (((&0) =' (&1)) ⊔
      ((∃' ((u1 (.U i)).boundedFormula₁ (&2) ⊓ g3.boundedFormula ![&0, &1, &2])) ⊔
       (∃' ((u1 (.U i)).boundedFormula₁ (&2) ⊓ g3.boundedFormula ![&1, &0, &2])))))

/-- The codes of the elements below a given one are distinct. -/
def injS (i : ℕ) : LL.Sentence :=
  ∀' ∀' ∀' ∀' ((u1 (.U i)).boundedFormula₁ (&3) ⟹ g3.boundedFormula ![&0, &1, &3] ⟹
    g3.boundedFormula ![&0, &2, &3] ⟹ ((&1) =' (&2)))

section realize
variable {A : Type} [LL.Structure A]

lemma vec1 {n : ℕ} (f : Fin 1 → A) : f = ![f 0] := by
  funext i; fin_cases i; rfl

lemma realize_same (r s : Un) : A ⊨ same r s ↔ ∀ a : A, rU r a ↔ rU s a := by
  simp [same, Sentence.Realize, Formula.Realize, rU, Fin.snoc]

lemma realize_ext (i : ℕ) : A ⊨ extS i ↔ ∀ a b : A, rU (.U (i + 1)) a → rU (.U (i + 1)) b →
    (∀ q, rU (.U i) q → (rE a q ↔ rE b q)) → a = b := by
  simp [extS, Sentence.Realize, Formula.Realize, rU, rE, Fin.snoc]

lemma rG_iff (v : Fin 3 → A) (a b c : A) (h0 : v 0 = a) (h1 : v 1 = b) (h2 : v 2 = c) :
    Structure.RelMap g3 v ↔ rG a b c := by
  have : v = ![a, b, c] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rw [this]
  rfl

lemma realize_cmp (i : ℕ) : A ⊨ cmpS i ↔ ∀ a b : A, rU (.U (i + 1)) a → rU (.U (i + 1)) b →
    a = b ∨ (∃ q, rU (.U i) q ∧ rG a b q) ∨ (∃ q, rU (.U i) q ∧ rG b a q) := by
  simp only [cmpS, Sentence.Realize, Formula.Realize, rU, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_rel₁, BoundedFormula.realize_rel,
    BoundedFormula.realize_bdEqual]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  refine imp_congr Iff.rfl (imp_congr Iff.rfl (or_congr Iff.rfl (or_congr
    (exists_congr fun q => and_congr Iff.rfl ?_) (exists_congr fun q => and_congr Iff.rfl ?_))))
  · exact rG_iff _ _ _ _ rfl rfl rfl
  · exact rG_iff _ _ _ _ rfl rfl rfl

lemma realize_inj (i : ℕ) : A ⊨ injS i ↔ ∀ a b c q : A, rU (.U i) q → rG a b q → rG a c q →
    b = c := by
  simp only [injS, Sentence.Realize, Formula.Realize, rU, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, BoundedFormula.realize_rel,
    BoundedFormula.realize_bdEqual]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun q => ?_
  exact imp_congr Iff.rfl (imp_congr (rG_iff _ _ _ _ rfl rfl rfl)
    (imp_congr (rG_iff _ _ _ _ rfl rfl rfl) Iff.rfl))

end realize

/-- A chain of conditions. -/
def chain (θ : ℕ → LL.Sentence) : ℕ → LL.Sentence
  | 0 => same .Q (.U 0)
  | n + 1 => chain θ n ⊓ θ n

lemma realize_chain {A : Type} [LL.Structure A] (θ : ℕ → LL.Sentence) (n : ℕ) :
    A ⊨ chain θ n ↔ (∀ a : A, rU .Q a ↔ rU (.U 0) a) ∧ ∀ i < n, A ⊨ θ i := by
  induction n with
  | zero => simp [chain, realize_same]
  | succ n ih =>
    have : A ⊨ chain θ (n + 1) ↔ A ⊨ chain θ n ∧ A ⊨ θ n := by
      simp [chain, Sentence.Realize, Formula.Realize]
    rw [this, ih, Nat.forall_lt_succ_right, and_assoc]

/-- The final sentences. -/
def sen (θ : ℕ → LL.Sentence) (n : ℕ) : LL.Sentence := chain θ n ⊓ same .P (.U n)

lemma realize_sen {A : Type} [LL.Structure A] (θ : ℕ → LL.Sentence) (n : ℕ) :
    A ⊨ sen θ n ↔ ((∀ a : A, rU .Q a ↔ rU (.U 0) a) ∧ ∀ i < n, A ⊨ θ i) ∧
      ∀ a : A, rU .P a ↔ rU (.U n) a := by
  rw [← realize_chain, ← realize_same]
  simp [sen, Sentence.Realize, Formula.Realize]

/-- Transfer of a one step bound along the chain, and models that attain it. -/
lemma greatest (θ : ℕ → LL.Sentence) (g : Cardinal.{0} → Cardinal.{0})
    (step : ∀ (A : Type) [LL.Structure A] (i : ℕ) (μ : Cardinal.{0}), ℵ₀ ≤ μ → A ⊨ θ i →
      #{a : A // rU (.U i) a} ≤ μ → #{a : A // rU (.U (i + 1)) a} ≤ g μ)
    (hg : ∀ μ, ℵ₀ ≤ μ → ℵ₀ ≤ g μ)
    (model : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → ∃ (C : ℕ → Type) (E : (Σ i, C i) → (Σ i, C i) → Prop)
      (G : (Σ i, C i) → (Σ i, C i) → (Σ i, C i) → Prop), (∀ i, #(C i) = g^[i] κ) ∧
      ∀ U : Un → (Σ i, C i) → Prop, (∀ i x, U (.U i) x ↔ x.1 = i) →
        ∀ i, @Sentence.Realize LL (Σ i, C i) (mkS U E G) (θ i))
    (n : ℕ) (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    IsGreatest (Sizes (u1 .P) (u1 .Q) (sen θ n) κ) (g^[n] κ) := by
  constructor
  · obtain ⟨C, E, G, hC, hM⟩ := model κ hκ
    let U : Un → (Σ i, C i) → Prop := fun r x => match r with
      | .P => x.1 = n
      | .Q => x.1 = 0
      | .U i => x.1 = i
    letI := mkS U E G
    have hf : ∀ i, #{x : Σ i, C i // x.1 = i} = g^[i] κ := by
      intro i
      rw [← hC i]
      exact Cardinal.mk_congr (_root_.Equiv.sigmaSubtype i)
    refine ⟨Σ i, C i, inferInstance, ?_, hf 0, hf n⟩
    rw [realize_sen]
    exact ⟨⟨fun a => Iff.rfl, fun i _ => hM U (fun _ _ => Iff.rfl) i⟩, fun a => Iff.rfl⟩
  · rintro μ ⟨A, _, hA, hQ, rfl⟩
    rw [realize_sen] at hA
    obtain ⟨⟨h0, hi⟩, hn⟩ := hA
    have key : ∀ i ≤ n, ℵ₀ ≤ g^[i] κ ∧ #{a : A // rU (.U i) a} ≤ g^[i] κ := by
      intro i
      induction i with
      | zero =>
        intro _
        refine ⟨hκ, ?_⟩
        rw [← Cardinal.mk_congr (Equiv.subtypeEquivRight h0)]
        exact hQ.le
      | succ i ih =>
        intro hi'
        obtain ⟨h1, h2⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        exact ⟨hg _ h1, step A i _ h1 (hi i (by omega)) h2⟩
    have := (key n le_rfl).2
    rw [← Cardinal.mk_congr (Equiv.subtypeEquivRight hn)] at this
    exact this

/-! ### The continuum function -/

lemma beth_step (A : Type) [LL.Structure A] (i : ℕ) (μ : Cardinal.{0}) (_ : ℵ₀ ≤ μ)
    (h : A ⊨ extS i) (hμ : #{a : A // rU (.U i) a} ≤ μ) :
    #{a : A // rU (.U (i + 1)) a} ≤ 2 ^ μ := by
  rw [realize_ext] at h
  have h1 : #{a : A // rU (.U (i + 1)) a} ≤ #(Set {a : A // rU (.U i) a}) := by
    refine Cardinal.mk_le_of_injective
      (f := fun a : {a : A // rU (.U (i + 1)) a} => {q | rE a.1 q.1}) fun a b hab => ?_
    refine Subtype.ext (h _ _ a.2 b.2 fun q hq => ?_)
    exact Set.ext_iff.1 hab ⟨q, hq⟩
  rw [Cardinal.mk_set] at h1
  exact h1.trans (Cardinal.power_le_power_left two_ne_zero hμ)

/-- Iterated power sets. -/
def Pw (B : Type) : ℕ → Type
  | 0 => B
  | n + 1 => Set (Pw B n)

lemma beth_model (κ : Cardinal.{0}) : ∃ (C : ℕ → Type) (E : (Σ i, C i) → (Σ i, C i) → Prop)
      (G : (Σ i, C i) → (Σ i, C i) → (Σ i, C i) → Prop),
      (∀ i, #(C i) = (fun μ : Cardinal.{0} => 2 ^ μ)^[i] κ) ∧
      ∀ U : Un → (Σ i, C i) → Prop, (∀ i x, U (.U i) x ↔ x.1 = i) →
        ∀ i, @Sentence.Realize LL (Σ i, C i) (mkS U E G) (extS i) := by
  refine ⟨Pw κ.out, fun x y => ∃ (i : ℕ) (s : Set (Pw κ.out i)) (q : Pw κ.out i),
    x = ⟨i + 1, s⟩ ∧ y = ⟨i, q⟩ ∧ q ∈ s, fun _ _ _ => False, ?_, ?_⟩
  · intro i
    induction i with
    | zero => exact Cardinal.mk_out κ
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact Cardinal.mk_set
  · intro U hU i
    letI := mkS U (fun x y => ∃ (i : ℕ) (s : Set (Pw κ.out i)) (q : Pw κ.out i),
      x = ⟨i + 1, s⟩ ∧ y = ⟨i, q⟩ ∧ q ∈ s) (fun _ _ _ => False)
    refine (realize_ext i).2 ?_
    intro a b ha hb h
    have ha' : a.1 = i + 1 := (hU _ _).1 ha
    have hb' : b.1 = i + 1 := (hU _ _).1 hb
    obtain ⟨ia, a⟩ := a
    obtain ⟨ib, b⟩ := b
    simp only at ha' hb'
    subst ha' hb'
    have key : ∀ (s : Set (Pw κ.out i)) (q : Pw κ.out i),
        rE (A := Σ i, Pw κ.out i) ⟨i + 1, s⟩ ⟨i, q⟩ ↔ q ∈ s := by
      intro s q
      constructor
      · rintro ⟨j, t, p, h1, h2, h3⟩
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h2
        rw [eq_of_heq h2]
        obtain ⟨-, h1⟩ := Sigma.mk.inj_iff.1 h1
        rw [eq_of_heq h1]
        exact h3
      · intro h
        exact ⟨i, s, q, rfl, rfl, h⟩
    have : (a : Set (Pw κ.out i)) = b := by
      refine Set.ext fun q => ?_
      exact (key a q).symm.trans ((h ⟨i, q⟩ ((hU _ _).2 rfl)).trans (key b q))
    rw [this]

/-! ### The successor function -/

lemma succ_bound {A : Type} (R : A → A → Prop) (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hR : ∀ a, #{b | R a b} ≤ μ) (hc : ∀ a b, a = b ∨ R a b ∨ R b a) :
    #A ≤ Order.succ μ := by
  by_contra hn
  rw [not_le] at hn
  obtain ⟨S, hS⟩ := Cardinal.le_mk_iff_exists_set.1 hn.le
  have hs : ℵ₀ ≤ Order.succ μ := hμ.trans (Order.le_succ μ)
  have h1 : #(⋃ a ∈ S, {b | R a b} : Set A) ≤ Order.succ μ := by
    refine (Cardinal.mk_biUnion_le _ S).trans ?_
    rw [hS]
    refine (mul_le_mul' le_rfl (ciSup_le' fun a : S => hR a.1)).trans ?_
    exact Cardinal.mul_le_of_le hs le_rfl (Order.le_succ μ)
  have h2 : #(S ∪ ⋃ a ∈ S, {b | R a b} : Set A) ≤ Order.succ μ :=
    (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hs hS.le h1)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ (S ∪ ⋃ a ∈ S, {b | R a b} : Set A) := by
    by_contra h
    push_neg at h
    have h3 : (S ∪ ⋃ a ∈ S, {b | R a b} : Set A) = Set.univ := Set.eq_univ_iff_forall.2 h
    rw [h3, Cardinal.mk_univ] at h2
    exact absurd hn (not_lt.2 h2)
  have h4 : S ⊆ {b | R y b} := by
    intro a ha
    rcases hc y a with rfl | h | h
    · exact absurd (Or.inl ha) hy
    · exact h
    · exact absurd (Or.inr (Set.mem_iUnion₂.2 ⟨a, ha, h⟩)) hy
  have h5 := (Cardinal.mk_le_mk_of_subset h4).trans (hR y)
  rw [hS] at h5
  exact absurd (Order.lt_succ μ) (not_lt.2 h5)

/-- The two conditions together. -/
def sucS (i : ℕ) : LL.Sentence := cmpS i ⊓ injS i

lemma realize_suc {A : Type} [LL.Structure A] (i : ℕ) :
    A ⊨ sucS i ↔ A ⊨ cmpS i ∧ A ⊨ injS i := by
  simp [sucS, Sentence.Realize, Formula.Realize]

lemma succ_step (A : Type) [LL.Structure A] (i : ℕ) (μ : Cardinal.{0}) (h0 : ℵ₀ ≤ μ)
    (h : A ⊨ sucS i) (hμ : #{a : A // rU (.U i) a} ≤ μ) :
    #{a : A // rU (.U (i + 1)) a} ≤ Order.succ μ := by
  rw [realize_suc, realize_cmp, realize_inj] at h
  obtain ⟨h1, h2⟩ := h
  refine succ_bound (fun a b : {a : A // rU (.U (i + 1)) a} => ∃ q, rU (.U i) q ∧ rG a.1 b.1 q) μ h0 (fun a => ?_) fun a b => ?_
  · refine le_trans ?_ hμ
    let f : {b : {a : A // rU (.U (i + 1)) a} | ∃ q, rU (.U i) q ∧ rG a.1 b.1 q} →
        {a : A // rU (.U i) a} := fun b => ⟨b.2.choose, b.2.choose_spec.1⟩
    refine Cardinal.mk_le_of_injective (f := f) fun b c hbc => ?_
    have h3 : b.2.choose = c.2.choose := congrArg Subtype.val hbc
    have h4 := c.2.choose_spec
    rw [← h3] at h4
    exact Subtype.ext (Subtype.ext (h2 _ _ _ _ h4.1 b.2.choose_spec.2 h4.2))
  · rcases h1 a.1 b.1 a.2 b.2 with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

lemma succ_model (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    ∃ (C : ℕ → Type) (E : (Σ i, C i) → (Σ i, C i) → Prop)
      (G : (Σ i, C i) → (Σ i, C i) → (Σ i, C i) → Prop),
      (∀ i, #(C i) = (Order.succ : Cardinal.{0} → Cardinal.{0})^[i] κ) ∧
      ∀ U : Un → (Σ i, C i) → Prop, (∀ i x, U (.U i) x ↔ x.1 = i) →
        ∀ i, @Sentence.Realize LL (Σ i, C i) (mkS U E G) (sucS i) := by
  let c : ℕ → Cardinal.{0} := fun i => Order.succ^[i] κ
  let C : ℕ → Type := fun i => (c i).ord.ToType
  have hC : ∀ i, #(C i) = c i := fun i => by simp [C]
  have hinj : ∀ (i : ℕ) (b : C (i + 1)), ∃ f : Set.Iio b → C i, Function.Injective f := by
    intro i b
    have h1 : #(Set.Iio b) < c (i + 1) := Cardinal.mk_Iio_ord_toType b
    have h2 : c (i + 1) = Order.succ (c i) := Function.iterate_succ_apply' _ _ _
    have h3 : #(Set.Iio b) ≤ #(C i) := by
      rw [hC i]
      exact Order.lt_succ_iff.1 (lt_of_lt_of_eq h1 h2)
    obtain ⟨f⟩ := h3
    exact ⟨f, f.injective⟩
  choose f hf using hinj
  let G : (Σ i, C i) → (Σ i, C i) → (Σ i, C i) → Prop := fun x y z =>
    ∃ (i : ℕ) (b : C (i + 1)) (a : Set.Iio b), x = ⟨i + 1, b⟩ ∧ y = ⟨i + 1, a.1⟩ ∧
      z = ⟨i, f i b a⟩
  refine ⟨C, fun _ _ => False, G, hC, ?_⟩
  intro U hU i
  letI := mkS U (fun _ _ => False) G
  refine (realize_suc i).2 ⟨(realize_cmp i).2 ?_, (realize_inj i).2 ?_⟩
  · intro a b ha hb
    have ha' : a.1 = i + 1 := (hU _ _).1 ha
    have hb' : b.1 = i + 1 := (hU _ _).1 hb
    obtain ⟨ia, a⟩ := a
    obtain ⟨ib, b⟩ := b
    simp only at ha' hb'
    subst ha' hb'
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inr (Or.inr ⟨⟨i, f i b ⟨a, h⟩⟩, (hU _ _).2 rfl, i, b, ⟨a, h⟩, rfl, rfl, rfl⟩)
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl ⟨⟨i, f i a ⟨b, h⟩⟩, (hU _ _).2 rfl, i, a, ⟨b, h⟩, rfl, rfl, rfl⟩)
  · rintro a b c q - ⟨j, d, x, rfl, rfl, rfl⟩ ⟨k, d', y, h1, rfl, h3⟩
    obtain ⟨h4, h5⟩ := Sigma.mk.inj_iff.1 h1
    have h4' : j = k := by omega
    subst h4'
    have h5' := eq_of_heq h5
    subst h5'
    have h6 := eq_of_heq (Sigma.mk.inj_iff.1 h3).2
    rw [hf _ _ h6]

/-! ### Comparison -/

lemma strict_iter (g : Cardinal.{0} → Cardinal.{0}) (hg : ∀ μ, μ < g μ) (κ : Cardinal.{0}) :
    StrictMono fun n : ℕ => g^[n] κ := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [Function.iterate_succ_apply']
  exact hg _

lemma succ_le_two (μ : Cardinal.{0}) : Order.succ μ ≤ 2 ^ μ :=
  Order.succ_le_of_lt (Cardinal.cantor μ)

lemma iter_le (n : ℕ) (κ μ : Cardinal.{0}) (h : κ ≤ μ) :
    Order.succ^[n] κ ≤ (fun μ : Cardinal.{0} => 2 ^ μ)^[n] μ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Order.succ_mono ih).trans (succ_le_two _)

end Mo304435

open OMA.S_mo_304435 Mo304435 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_304435.main := by
  have A : ∀ n κ, ℵ₀ ≤ κ → IsGreatest (Sizes (u1 .P) (u1 .Q) (sen sucS n) κ)
      (Order.succ^[n] κ) := fun n κ h =>
    greatest sucS Order.succ succ_step (fun μ h => h.trans (Order.le_succ μ)) succ_model n κ h
  have B : ∀ n κ, ℵ₀ ≤ κ → IsGreatest (Sizes (u1 .P) (u1 .Q) (sen extS n) κ)
      ((fun μ => 2 ^ μ)^[n] κ) := fun n κ h =>
    greatest extS (fun μ => 2 ^ μ) beth_step (fun μ h => h.trans (Cardinal.cantor μ).le)
      (fun κ _ => beth_model κ) n κ h
  have A' : ∀ n κ, ℵ₀ ≤ κ → twoCard (u1 .P) (u1 .Q) (sen sucS n) κ = Order.succ^[n] κ :=
    fun n κ h => (A n κ h).csSup_eq
  have B' : ∀ n κ, ℵ₀ ≤ κ → twoCard (u1 .P) (u1 .Q) (sen extS n) κ = (fun μ => 2 ^ μ)^[n] κ :=
    fun n κ h => (B n κ h).csSup_eq
  refine ⟨LL, u1 .P, u1 .Q, sen sucS, sen extS, A, B, fun m n => ⟨fun h => ?_, ?_⟩,
    fun m n => ⟨fun h => ?_, ?_⟩, fun n hn => ⟨fun h κ hκ => ?_, fun h κ hκ => ?_⟩⟩
  · have h1 := h ℵ₀ le_rfl
    rw [A' _ _ le_rfl, A' _ _ le_rfl] at h1
    exact (strict_iter _ Order.lt_succ ℵ₀).injective h1
  · rintro rfl κ _
    rfl
  · have h1 := h ℵ₀ le_rfl
    rw [B' _ _ le_rfl, B' _ _ le_rfl] at h1
    exact (strict_iter _ Cardinal.cantor ℵ₀).injective h1
  · rintro rfl κ _
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := h κ hκ
    rw [A' _ _ hκ, B' _ _ hκ] at h1
    by_contra hne
    have h2 : Order.succ (Order.succ κ) ≤ 2 ^ κ :=
      Order.succ_le_of_lt (lt_of_le_of_ne (succ_le_two κ) (Ne.symm hne))
    have h3 := iter_le m _ _ h2
    have h4 : Order.succ^[m] (Order.succ (Order.succ κ)) = Order.succ^[m + 2] κ := rfl
    have h5 : (fun μ : Cardinal.{0} => 2 ^ μ)^[m] (2 ^ κ)
        = (fun μ : Cardinal.{0} => 2 ^ μ)^[m + 1] κ := rfl
    rw [h4, h5, ← h1] at h3
    exact absurd h3 (not_le.2 (strict_iter _ Order.lt_succ κ (Nat.lt_succ_self (m + 1))))
  · rw [A' _ _ hκ, B' _ _ hκ]
    have key : ∀ k, ℵ₀ ≤ Order.succ^[k] κ ∧
        Order.succ^[k] κ = (fun μ : Cardinal.{0} => 2 ^ μ)^[k] κ := by
      intro k
      induction k with
      | zero => exact ⟨hκ, rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
        exact ⟨ih.1.trans (Order.le_succ _), (h _ ih.1).symm⟩
    exact (key n).2
