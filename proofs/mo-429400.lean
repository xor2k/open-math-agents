import OMAStatements.S_mo_429400

open OMA.S_mo_429400 Cardinal

universe u

section comb

variable {κ : Cardinal.{u}}

theorem above_aux (hκ : ℵ₀ < κ) (H : Set κ.ord.ToType) (hH : #H = κ) (s : Finset κ.ord.ToType) (n : ℕ) :
    ∃ w : Finset κ.ord.ToType, ↑w ⊆ H ∧ w.card = n ∧ ∀ x ∈ s, ∀ y ∈ w, x < y := by
  classical
  have hB : #{y : κ.ord.ToType | ∃ x ∈ s, y ≤ x} < κ := by
    induction s using Finset.induction_on with
    | empty =>
      have : {y : κ.ord.ToType | ∃ x ∈ (∅ : Finset κ.ord.ToType), y ≤ x} = ∅ := by ext; simp
      rw [this, Cardinal.mk_eq_zero]
      exact Cardinal.aleph0_pos.trans hκ
    | insert a s _ ih =>
      have : {y : κ.ord.ToType | ∃ x ∈ insert a s, y ≤ x} = Set.Iic a ∪ {y | ∃ x ∈ s, y ≤ x} := by
        ext; simp
      rw [this]
      refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.le ?_ ih)
      have := Cardinal.mk_Iic_lt a (by simp) (by simpa using hκ.le)
      simpa using this
  have hinf : {y | y ∈ H ∧ ∀ x ∈ s, x < y}.Infinite := by
    intro hfin
    have h1 : H ⊆ {y | y ∈ H ∧ ∀ x ∈ s, x < y} ∪ {y | ∃ x ∈ s, y ≤ x} := by
      intro y hy
      by_cases h : ∃ x ∈ s, y ≤ x
      · exact Or.inr h
      · push Not at h
        exact Or.inl ⟨hy, h⟩
    have h2 : #H < κ := (Cardinal.mk_le_mk_of_subset h1).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.le (hfin.lt_aleph0.trans hκ) hB))
    exact absurd hH h2.ne
  obtain ⟨w, h1, h2⟩ := hinf.exists_subset_card_eq n
  exact ⟨w, fun y hy => (h1 hy).1, h2, fun x hx y hy => (h1 hy).2 x hx⟩

theorem blocks_aux (hκ : ℵ₀ < κ) (hr : κ.IsRegular) (H : Set κ.ord.ToType) (hH : #H = κ) (n : ℕ) :
    ∃ B : κ.ord.ToType → Finset κ.ord.ToType, (∀ a, ↑(B a) ⊆ H ∧ (B a).card = n) ∧
      ∀ a b, a < b → ∀ x ∈ B a, ∀ y ∈ B b, x < y := by
  classical
  have wf : WellFounded (fun a b : κ.ord.ToType => a < b) := wellFounded_lt
  let Q := {w : Finset κ.ord.ToType // ↑w ⊆ H ∧ w.card = n}
  have key : ∀ (b : κ.ord.ToType) (g : ∀ a, a < b → Q), ∃ w : Q, ∀ a (h : a < b), ∀ x ∈ (g a h).1,
      ∀ y ∈ w.1, x < y := by
    intro b g
    have h1 : #(⋃ a : Set.Iio b, (↑(g a.1 a.2).1 : Set κ.ord.ToType)) < κ := by
      refine (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hr ?_).2 fun a => ?_
      · exact Cardinal.mk_Iio_toType_ord_lt b
      · exact (Finset.finite_toSet _).lt_aleph0.trans hκ
    have h2 : ¬ IsCofinal (⋃ a : Set.Iio b, (↑(g a.1 a.2).1 : Set κ.ord.ToType)) := by
      intro hc
      have := Order.cof_le hc
      rw [Ordinal.cof_toType, hr.cof_ord] at this
      exact absurd h1 (not_lt.2 this)
    unfold IsCofinal at h2
    push Not at h2
    obtain ⟨m, hm⟩ := h2
    obtain ⟨w, h3, h4, h5⟩ := above_aux hκ H hH {m} n
    refine ⟨⟨w, h3, h4⟩, fun a h x hx y hy => ?_⟩
    exact (hm x (Set.mem_iUnion.2 ⟨⟨a, h⟩, hx⟩)).trans (h5 m (Finset.mem_singleton_self m) y hy)
  let f : κ.ord.ToType → Q := wf.fix (fun b g => (key b g).choose)
  have hf : ∀ b, f b = (key b (fun a _ => f a)).choose := fun b => wf.fix_eq _ b
  refine ⟨fun a => (f a).1, fun a => (f a).2, fun a b hab x hx y hy => ?_⟩
  have := (key b (fun a _ => f a)).choose_spec a hab x hx y
  rw [← hf b] at this
  exact this hy

theorem split_unique {T : Type u} [LinearOrder T] {a b c d : Finset T} (h : a ∪ b = c ∪ d)
    (h1 : a.card = b.card) (h2 : c.card = d.card) (h3 : ∀ x ∈ a, ∀ y ∈ b, x < y)
    (h4 : ∀ x ∈ c, ∀ y ∈ d, x < y) : a = c ∧ b = d := by
  have d1 : Disjoint a b := Finset.disjoint_left.2 fun x hx hy => lt_irrefl _ (h3 x hx x hy)
  have d2 : Disjoint c d := Finset.disjoint_left.2 fun x hx hy => lt_irrefl _ (h4 x hx x hy)
  have e := congrArg Finset.card h
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2] at e
  have hac : a = c := by
    by_cases hs : a ⊆ c
    · exact Finset.eq_of_subset_of_card_le hs (by omega)
    by_cases ht : c ⊆ a
    · exact (Finset.eq_of_subset_of_card_le ht (by omega)).symm
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hs
    obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 ht
    have hx2 : x ∈ d := (Finset.mem_union.1 (h ▸ Finset.mem_union_left b hx)).resolve_left hx'
    have hy2 : y ∈ b := (Finset.mem_union.1 (h.symm ▸ Finset.mem_union_left d hy)).resolve_left hy'
    exact absurd (h3 x hx y hy2) (not_lt.2 (h4 y hy x hx2).le)
  refine ⟨hac, ?_⟩
  subst hac
  rw [← Finset.union_sdiff_cancel_left d1, h, Finset.union_sdiff_cancel_left d2]

theorem strong_ramsey (hκ : ℵ₀ < κ) (hr : κ.IsRegular) (hR : Ramsey κ) (C : Type u) (hC : #C < κ)
    (f : Finset κ.ord.ToType → C) : ∃ H : Set κ.ord.ToType, #H = κ ∧
      ∀ s t : Finset κ.ord.ToType, ↑s ⊆ H → ↑t ⊆ H → s.card = t.card → f s = f t := by
  classical
  let P : Finset κ.ord.ToType → Prop := fun s => ∃ a b : Finset κ.ord.ToType, a ∪ b = s ∧
    a.card = b.card ∧ (∀ x ∈ a, ∀ y ∈ b, x < y) ∧ f a = f b
  obtain ⟨H, hH, hom⟩ := hR fun s => decide (P s)
  have hom' : ∀ s t : Finset κ.ord.ToType, ↑s ⊆ H → ↑t ⊆ H → s.card = t.card → (P s ↔ P t) :=
    fun s t h1 h2 h3 => decide_eq_decide.1 (hom s t h1 h2 h3)
  have hPu : ∀ a b : Finset κ.ord.ToType, a.card = b.card → (∀ x ∈ a, ∀ y ∈ b, x < y) → P (a ∪ b) →
      f a = f b := by
    rintro a b h1 h2 ⟨c, d, h3, h4, h5, h6⟩
    obtain ⟨rfl, rfl⟩ := split_unique h3 h4 h1 h5 h2
    exact h6
  have hdis : ∀ a b : Finset κ.ord.ToType, (∀ x ∈ a, ∀ y ∈ b, x < y) → (a ∪ b).card = a.card + b.card :=
    fun a b h => Finset.card_union_of_disjoint
      (Finset.disjoint_left.2 fun x hx hy => lt_irrefl _ (h x hx x hy))
  have hsub : ∀ a b : Finset κ.ord.ToType, ↑a ⊆ H → ↑b ⊆ H → (↑(a ∪ b) : Set κ.ord.ToType) ⊆ H :=
    fun a b h1 h2 => by rw [Finset.coe_union]; exact Set.union_subset h1 h2
  refine ⟨H, hH, fun s t hs ht hst => ?_⟩
  by_cases hyes : ∃ v : Finset κ.ord.ToType, ↑v ⊆ H ∧ v.card = s.card + s.card ∧ P v
  · obtain ⟨v, hv, hvc, hPv⟩ := hyes
    obtain ⟨w, hw, hwc, hlt⟩ := above_aux hκ H hH (s ∪ t) s.card
    have l1 : ∀ x ∈ s, ∀ y ∈ w, x < y := fun x hx => hlt x (Finset.mem_union_left _ hx)
    have l2 : ∀ x ∈ t, ∀ y ∈ w, x < y := fun x hx => hlt x (Finset.mem_union_right _ hx)
    have e1 : f s = f w := hPu s w hwc.symm l1 ((hom' v _ hv (hsub _ _ hs hw) (by
      rw [hdis _ _ l1, hvc, hwc])).1 hPv)
    have e2 : f t = f w := hPu t w (by omega) l2 ((hom' v _ hv (hsub _ _ ht hw) (by
      rw [hdis _ _ l2, hvc, hwc, hst])).1 hPv)
    rw [e1, e2]
  · exfalso
    obtain ⟨B, hB, hBlt⟩ := blocks_aux hκ hr H hH s.card
    have hne : ∀ a b, a < b → f (B a) ≠ f (B b) := by
      intro a b hab e
      refine hyes ⟨B a ∪ B b, hsub _ _ (hB a).1 (hB b).1, ?_, B a, B b, rfl, ?_, hBlt a b hab, e⟩
      · rw [hdis _ _ (hBlt a b hab), (hB a).2, (hB b).2]
      · rw [(hB a).2, (hB b).2]
    have hinj : Function.Injective fun a => f (B a) := by
      intro a b e
      rcases lt_trichotomy a b with h | h | h
      · exact absurd e (hne a b h)
      · exact h
      · exact absurd e.symm (hne b a h)
    have := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_ord_toType] at this
    exact absurd hC (not_lt.2 this)

end comb

/-- One function symbol of each arity. -/
def LL : FirstOrder.Language.{0, 0} := ⟨fun _ => Unit, fun _ => Empty⟩

open FirstOrder.Language

/-- Evaluation of terms, all function symbols being read as F. -/
def ev {V : Type u} {A : Type*} (F : List V → V) (v : A → V) : LL.Term A → V
  | Term.var a => v a
  | Term.func _ ts => F (List.ofFn fun i => ev F v (ts i))

theorem ev_relabel {V : Type u} {A B : Type*} (F : List V → V) (v : B → V) (g : A → B) (t : LL.Term A) :
    ev F v (t.relabel g) = ev F (v ∘ g) t := by
  induction t with
  | var a => rfl
  | func f ts ih => simp only [Term.relabel, ev, ih]

/-- The closure of S under F. -/
inductive Hull {V : Type u} (F : List V → V) (S : Set V) : V → Prop
  | base (x : V) : x ∈ S → Hull F S x
  | app (l : List V) : (∀ x ∈ l, Hull F S x) → Hull F S (F l)

theorem term_card (A : Type u) : #(LL.Term A) ≤ max ℵ₀ #A := by
  have hS : Countable (Σ i, LL.Functions i) := inferInstanceAs (Countable (Σ _ : ℕ, Unit))
  refine Term.card_le.trans (max_le (le_max_left _ _) ?_)
  rw [Cardinal.mk_sum]
  refine Cardinal.add_le_of_le (le_max_left _ _) ?_ ?_
  · rw [Cardinal.lift_uzero]; exact le_max_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    rw [Cardinal.lift_le_aleph0]
    exact Cardinal.mk_le_aleph0

section hull

variable {V T : Type u} [LinearOrder T]

/-- The values of k along s, in increasing order. -/
noncomputable def vs (k : T → V) (u0 : V) (s : Finset T) (i : ℕ) : V :=
  if h : i < s.card then k (s.orderEmbOfFin rfl ⟨i, h⟩) else u0

theorem vs_sub (k : T → V) (u0 : V) (s s' : Finset T) (h : s ⊆ s') (j : ℕ) :
    ∃ j', vs k u0 s' j' = vs k u0 s j := by
  by_cases hj : j < s.card
  · have h1 : s.orderEmbOfFin rfl ⟨j, hj⟩ ∈ s' := h (Finset.orderEmbOfFin_mem _ _ _)
    have h2 : s.orderEmbOfFin rfl ⟨j, hj⟩ ∈ Set.range (s'.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact h1
    obtain ⟨i, hi⟩ := h2
    refine ⟨i.1, ?_⟩
    rw [vs, vs, dif_pos i.2, dif_pos hj, ← hi]
  · exact ⟨s'.card, by rw [vs, vs, dif_neg (lt_irrefl _), dif_neg hj]⟩

theorem hull_term (F : List V → V) (k : T → V) (u0 : V) (X0 : Set V) (hu : u0 ∈ X0) (H : Set T) (x : V)
    (hx : Hull F (X0 ∪ k '' H) x) : ∃ (t : LL.Term (ℕ ⊕ ℕ)) (p : ℕ → V) (s : Finset T),
      (∀ j, p j ∈ X0) ∧ ↑s ⊆ H ∧ ev F (Sum.elim p (vs k u0 s)) t = x := by
  classical
  induction hx with
  | base x hx =>
    rcases hx with hx | ⟨h, hh, rfl⟩
    · exact ⟨Term.var (Sum.inl 0), fun _ => x, ∅, fun _ => hx, by simp, rfl⟩
    · refine ⟨Term.var (Sum.inr 0), fun _ => u0, {h}, fun _ => hu, by simpa using hh, ?_⟩
      have h1 := Finset.orderEmbOfFin_mem ({h} : Finset T) rfl ⟨0, by simp⟩
      have h2 : ev F (Sum.elim (fun _ => u0) (vs k u0 {h})) (Term.var (Sum.inr 0) : LL.Term (ℕ ⊕ ℕ)) =
          vs k u0 {h} 0 := rfl
      rw [h2, vs, dif_pos (by simp), Finset.mem_singleton.1 h1]
  | app l _ ih =>
    choose t p s h1 h2 h3 using fun i : Fin l.length => ih (l.get i) (List.get_mem _ _)
    let s' : Finset T := Finset.univ.biUnion s
    choose ren hren using fun i => vs_sub k u0 (s i) s' (Finset.subset_biUnion_of_mem s (Finset.mem_univ i))
    let p' : ℕ → V := fun j => if h : (Nat.unpair j).1 < l.length then p ⟨_, h⟩ (Nat.unpair j).2 else u0
    refine ⟨Term.func (l := l.length) () fun i => (t i).relabel (Sum.map (fun j => Nat.pair i j) (ren i)),
      p', s', ?_, ?_, ?_⟩
    · intro j
      by_cases h : (Nat.unpair j).1 < l.length
      · simp only [p', h, dif_pos]; exact h1 _ _
      · simp only [p', h, dif_neg, not_false_eq_true]; exact hu
    · intro y hy
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
      exact h2 i hi
    · show F (List.ofFn fun i => ev F (Sum.elim p' (vs k u0 s'))
        ((t i).relabel (Sum.map (fun j => Nat.pair i j) (ren i)))) = F l
      congr 1
      conv_rhs => rw [← List.ofFn_get l]
      congr 1
      funext i
      rw [ev_relabel, ← h3 i]
      congr 1
      funext j
      rcases j with j | j
      · simp [p']
      · simp only [Function.comp, Sum.map_inr, Sum.elim_inr]
        exact hren i j

theorem support_aux {U : Type u} (t : LL.Term (ℕ ⊕ ℕ)) : ∃ N : ℕ, ∀ p p' : ℕ → U,
    (∀ j < N, p j = p' j) → t.relabel (Sum.map p id) = t.relabel (Sum.map p' (id : ℕ → ℕ)) := by
  induction t with
  | var a =>
    rcases a with j | j
    · exact ⟨j + 1, fun p p' h => by simp [Term.relabel, h j (Nat.lt_succ_self j)]⟩
    · exact ⟨0, fun p p' _ => by simp [Term.relabel]⟩
  | func f ts ih =>
    choose N hN using ih
    refine ⟨Finset.univ.sup N, fun p p' h => ?_⟩
    simp only [Term.relabel]
    congr 1
    funext i
    exact hN i p p' fun j hj => h j (hj.trans_le (Finset.le_sup (Finset.mem_univ i)))

end hull

theorem skolem_aux {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hr : κ.IsRegular) (hs : κ.IsStrongLimit)
    (hR : Ramsey κ) {V : Type u} (k : κ.ord.ToType → V) (U : Set V) (hU : #U < κ) (u0 : V) (hu0 : u0 ∈ U)
    (a : Set (Set V))
    (ha : ∀ F : List V → V, (∀ l, (∀ x ∈ l, x ∈ U) → F l ∈ U) →
      ∃ X ∈ a, X ⊆ U ∧ ∀ l, (∀ x ∈ l, x ∈ X) → F l ∈ X) (F : List V → V) :
    ∃ (X : Set V) (H : Set κ.ord.ToType), X ∩ U ∈ a ∧ #H = κ ∧ k '' H ⊆ X ∧
      ∀ l, (∀ x ∈ l, x ∈ X) → F l ∈ X := by
  classical
  let val : Finset κ.ord.ToType → LL.Term (U ⊕ ℕ) → Option U := fun s t =>
    if h : ev F (Sum.elim (fun x : U => x.1) (vs k u0 s)) t ∈ U then some ⟨_, h⟩ else none
  have hC : #(LL.Term (U ⊕ ℕ) → Option U) < κ := by
    let m : Cardinal.{u} := max ℵ₀ #U
    have hm0 : ℵ₀ ≤ m := le_max_left _ _
    have hm : m < κ := max_lt hκ hU
    have h1 : #(LL.Term (U ⊕ ℕ)) ≤ m := by
      refine (term_card _).trans (max_le hm0 ?_)
      rw [Cardinal.mk_sum]
      refine Cardinal.add_le_of_le hm0 ?_ ?_
      · rw [Cardinal.lift_uzero]; exact le_max_right _ _
      · simpa using hm0
    have h2 : #(Option U) ≤ 2 ^ m := by
      rw [Cardinal.mk_option]
      exact (Cardinal.add_le_of_le hm0 (le_max_right _ _) (Cardinal.one_le_aleph0.trans hm0)).trans
        (Cardinal.cantor m).le
    rw [← Cardinal.power_def]
    calc #(Option U) ^ #(LL.Term (U ⊕ ℕ)) ≤ (2 ^ m) ^ m :=
          (Cardinal.power_le_power_right h2).trans
            (Cardinal.power_le_power_left (Cardinal.power_ne_zero _ two_ne_zero) h1)
      _ = 2 ^ m := by rw [← Cardinal.power_mul, Cardinal.mul_eq_self hm0]
      _ < κ := hs.isStrongPrelimit hm
  obtain ⟨H, hH, hom⟩ := strong_ramsey hκ hr hR _ hC val
  have hrn : ∀ n : ℕ, ∃ r : LL.Term (U ⊕ ℕ) → Option U, ∀ s : Finset κ.ord.ToType, ↑s ⊆ H → s.card = n →
      val s = r := by
    intro n
    by_cases h : ∃ s : Finset κ.ord.ToType, ↑s ⊆ H ∧ s.card = n
    · obtain ⟨s, h1, h2⟩ := h
      exact ⟨val s, fun s' h3 h4 => hom s' s h3 h1 (h4.trans h2.symm)⟩
    · exact ⟨fun _ => none, fun s h1 h2 => absurd ⟨s, h1, h2⟩ h⟩
  choose r hrs using hrn
  let g : LL.Term (ℕ ⊕ ℕ) → ℕ → (ℕ → U) → U := fun t n p =>
    (r n (t.relabel (Sum.map p id))).getD ⟨u0, hu0⟩
  have hg : ∀ (t : LL.Term (ℕ ⊕ ℕ)) (p : ℕ → U) (s : Finset κ.ord.ToType), ↑s ⊆ H →
      ev F (Sum.elim (fun j => (p j).1) (vs k u0 s)) t ∈ U →
      ev F (Sum.elim (fun j => (p j).1) (vs k u0 s)) t = (g t s.card p).1 := by
    intro t p s hsH hx
    have e : ev F (Sum.elim (fun x : U => x.1) (vs k u0 s)) (t.relabel (Sum.map p id)) =
        ev F (Sum.elim (fun j => (p j).1) (vs k u0 s)) t := by
      rw [ev_relabel]
      congr 1
      funext j
      rcases j with j | j <;> rfl
    simp only [g]
    rw [← hrs s.card s hsH rfl]
    simp only [val]
    rw [dif_pos (by rw [e]; exact hx)]
    exact e.symm
  have hcount : Countable (LL.Term (ℕ ⊕ ℕ)) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (term_card _).trans (max_le le_rfl Cardinal.mk_le_aleph0)
  have hne : Nonempty (LL.Term (ℕ ⊕ ℕ) × ℕ) := ⟨(Term.var (Sum.inl 0), 0)⟩
  obtain ⟨dec, hdec⟩ := exists_surjective_nat (LL.Term (ℕ ⊕ ℕ) × ℕ)
  let par : List V → ℕ → U := fun l j => if h : l.getD j u0 ∈ U then ⟨_, h⟩ else ⟨u0, hu0⟩
  let F0 : List V → V := fun l => if l = [] then u0 else
    (g (dec (Nat.unpair l.length).1).1 (dec (Nat.unpair l.length).1).2 (par l)).1
  obtain ⟨X0, hX0a, hX0U, hX0⟩ := ha F0 fun l _ => by
    simp only [F0]
    split
    · exact hu0
    · exact Subtype.property _
  have hgX : ∀ t n (p : ℕ → U), (∀ j, (p j).1 ∈ X0) → (g t n p).1 ∈ X0 := by
    intro t n p hp
    obtain ⟨c, hc⟩ := hdec (t, n)
    obtain ⟨N, hN⟩ := support_aux (U := U) t
    have h1 := hX0 ((List.range (Nat.pair c (N + 1))).map fun j => (p j).1) (by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
      exact hp j)
    have hpos : N < Nat.pair c (N + 1) := Nat.right_le_pair c (N + 1)
    have hnil : ((List.range (Nat.pair c (N + 1))).map fun j => (p j).1) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_map, List.length_range, List.length_nil] at this
      omega
    have h2 : F0 ((List.range (Nat.pair c (N + 1))).map fun j => (p j).1) = (g t n p).1 := by
      simp only [F0, hnil, if_false, List.length_map, List.length_range, Nat.unpair_pair, hc, g]
      rw [hN _ p]
      intro j hj
      have hj' : j < Nat.pair c (N + 1) := hj.trans hpos
      simp [par, List.getD, hj']
    rwa [h2] at h1
  have hu : u0 ∈ X0 := hX0 [] (by simp)
  refine ⟨{x | Hull F (X0 ∪ k '' H) x}, H, ?_, hH, fun x hx => Hull.base x (Or.inr hx),
    fun l hl => Hull.app l hl⟩
  have e : {x | Hull F (X0 ∪ k '' H) x} ∩ U = X0 := by
    ext x
    constructor
    · rintro ⟨hx, hxU⟩
      obtain ⟨t, p, s, h1, h2, h3⟩ := hull_term F k u0 X0 hu H x hx
      have h4 := hg t (fun j => ⟨p j, hX0U (h1 j)⟩) s h2 (by
        show ev F (Sum.elim p (vs k u0 s)) t ∈ U
        rw [h3]; exact hxU)
      have h5 : x = (g t s.card fun j => ⟨p j, hX0U (h1 j)⟩).1 := by rw [← h4]; exact h3.symm
      rw [h5]
      exact hgX _ _ _ h1
    · exact fun hx => ⟨Hull.base x (Or.inl hx), hX0U hx⟩
  rw [e]; exact hX0a

open ZFSet

theorem beth_lt {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) (o : Ordinal.{u}) (ho : o < κ.ord) :
    preBeth o < κ := by
  rw [← hκ.preBeth_ord]
  exact preBeth_strictMono ho

theorem card_lt_of_mem {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) (x : ZFSet.{u}) (hx : x ∈ V_ κ.ord) :
    x.card < κ := by
  have h1 := card_mono (subset_vonNeumann_self x)
  rw [card_vonNeumann] at h1
  exact h1.trans_lt (beth_lt hκ _ (mem_vonNeumann.1 hx))

theorem pack_aux (W : ZFSet.{u}) (w : ZFSet.{u}) (hw : w ∈ W) : ∃ (V : Type u) (i : V → ZFSet.{u})
    (j : ZFSet.{u} → V), (∀ v, i v ∈ W) ∧ (∀ x ∈ W, i (j x) = x) ∧ ∀ v, j (i v) = v := by
  classical
  let e := equivShrink.{u} {x // x ∈ W}
  refine ⟨Shrink.{u} {x // x ∈ W}, fun v => (e.symm v).1, fun x => if h : x ∈ W then e ⟨x, h⟩ else e ⟨w, hw⟩,
    fun v => (e.symm v).2, fun x hx => by simp [hx], fun v => ?_⟩
  have h := (e.symm v).2
  simp only [h, dif_pos, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- The ordinal coded by an element of kappa, as a set. -/
noncomputable def Zo {κ : Cardinal.{u}} (t : κ.ord.ToType) : ZFSet.{u} :=
  (Ordinal.ToType.toOrd t).1.toZFSet

theorem Zo_inj {κ : Cardinal.{u}} : Function.Injective (Zo (κ := κ)) := by
  intro s t h
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext (Ordinal.toZFSet_injective h))

theorem Zo_mem {κ : Cardinal.{u}} (t : κ.ord.ToType) : Zo t ∈ κ.ord.toZFSet :=
  Ordinal.mem_toZFSet_iff.2 ⟨_, (Ordinal.ToType.toOrd t).2, rfl⟩

theorem Zo_surj {κ : Cardinal.{u}} (x : ZFSet.{u}) (hx : x ∈ κ.ord.toZFSet) :
    ∃ t : κ.ord.ToType, Zo t = x := by
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
  exact ⟨Ordinal.ToType.mk ⟨a, ha⟩, by simp [Zo]⟩

theorem ramsey_cj {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) (hR : Ramsey κ) : CompletelyJonsson κ := by
  classical
  intro a ha hne hst F hF
  have hUW : ZFSet.sUnion a ∈ V_ κ.ord := by
    rw [mem_vonNeumann] at *
    exact (rank_sUnion_le a).trans_lt ha
  have hsubW : ZFSet.sUnion a ⊆ V_ κ.ord := (isTransitive_vonNeumann _).subset_of_mem hUW
  obtain ⟨w, hw⟩ := hne
  obtain ⟨V, i, j, h1, h2, h3⟩ := pack_aux (V_ κ.ord) w (hsubW hw)
  have hinj : Function.Injective i := fun u v h => by rw [← h3 u, ← h3 v, h]
  let toZ : Set V → ZFSet.{u} := fun Y => ZFSet.range fun v : Y => i v.1
  have hZ : ∀ Y x, x ∈ toZ Y ↔ ∃ v ∈ Y, i v = x := fun Y x => by simp [toZ, mem_range]
  let U : Set V := {v | i v ∈ ZFSet.sUnion a}
  have hU : #U < κ := by
    refine lt_of_le_of_lt ?_ (card_lt_of_mem hκ _ hUW)
    refine Cardinal.mk_le_of_injective (f := fun v : U => equivShrink {x // x ∈ ZFSet.sUnion a} ⟨i v.1, v.2⟩) ?_
    intro u v h
    exact Subtype.ext (hinj (congrArg Subtype.val ((equivShrink _).injective h)))
  have hstU : ∀ G : List V → V, (∀ l, (∀ x ∈ l, x ∈ U) → G l ∈ U) →
      ∃ X ∈ {Y | toZ Y ∈ a}, X ⊆ U ∧ ∀ l, (∀ x ∈ l, x ∈ X) → G l ∈ X := by
    intro G hG
    obtain ⟨X, hXa, hXU, hXc⟩ := hst (fun l => i (G (l.map j))) (by
      intro l hl
      refine hG _ fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      show i (j y) ∈ ZFSet.sUnion a
      rw [h2 y (hsubW (hl y hy))]
      exact hl y hy)
    refine ⟨{v | i v ∈ X}, ?_, fun v hv => hXU hv, fun l hl => ?_⟩
    · have e : toZ {v | i v ∈ X} = X := by
        ext x
        rw [hZ]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hx
          have := h2 x (hsubW (hXU hx))
          exact ⟨j x, by show i (j x) ∈ X; rw [this]; exact hx, this⟩
      show toZ {v | i v ∈ X} ∈ a
      rw [e]; exact hXa
    · have := hXc (l.map i) (by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
        exact hl v hv)
      have e : (l.map i).map j = l := by
        rw [List.map_map]
        exact (List.map_congr_left fun v _ => h3 v).trans (List.map_id _)
      rw [e] at this
      exact this
  obtain ⟨X, H, hXa, hH, hHX, hXc⟩ := skolem_aux hκ.1 hκ.isRegular hκ.isStrongLimit hR
    (fun t => j (Zo t)) U hU (j w) (by show i (j w) ∈ ZFSet.sUnion a; rw [h2 w (hsubW hw)]; exact hw) _ hstU
    (fun l => j (F (l.map i)))
  have hZoW : ∀ t : κ.ord.ToType, Zo t ∈ V_ κ.ord := fun t =>
    Ordinal.toZFSet_subset_vonNeumann _ (Zo_mem t)
  refine ⟨toZ X, ⟨?_, ?_⟩, ?_, ?_⟩
  · have e : toZ X ∩ ZFSet.sUnion a = toZ (X ∩ U) := by
      ext x
      rw [mem_inter, hZ, hZ]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hx⟩; exact ⟨v, ⟨hv, hx⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hx⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, hx⟩
    rw [e]; exact hXa
  · refine le_antisymm ?_ ?_
    · refine (card_mono fun x hx => (mem_inter.1 hx).2).trans ?_
      rw [Ordinal.card_toZFSet, Cardinal.card_ord]
    · have hm : ∀ h : H, Zo h.1 ∈ toZ X ∩ κ.ord.toZFSet := fun h =>
        mem_inter.2 ⟨(hZ _ _).2 ⟨j (Zo h.1), hHX ⟨h.1, h.2, rfl⟩, h2 _ (hZoW _)⟩, Zo_mem _⟩
      calc κ = #H := hH.symm
        _ ≤ _ := Cardinal.mk_le_of_injective
          (f := fun h : H => equivShrink {x // x ∈ toZ X ∩ κ.ord.toZFSet} ⟨Zo h.1, hm h⟩) (by
            intro u v h
            exact Subtype.ext (Zo_inj (congrArg Subtype.val ((equivShrink _).injective h))))
  · intro x hx
    obtain ⟨v, _, rfl⟩ := (hZ _ _).1 hx
    exact h1 v
  · intro l hl
    have hlW : ∀ x ∈ l, i (j x) = x := fun x hx => by
      obtain ⟨v, _, rfl⟩ := (hZ _ _).1 (hl x hx)
      rw [h3]
    have h4 := hXc (l.map j) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := (hZ _ _).1 (hl y hy)
      rw [h3]; exact hv)
    have e : (l.map j).map i = l := by
      rw [List.map_map]
      exact (List.map_congr_left hlW).trans (List.map_id _)
    rw [e] at h4
    refine (hZ _ _).2 ⟨_, h4, h2 _ (hF l fun x hx => ?_)⟩
    rw [← hlW x hx]; exact h1 _

theorem hull_countable {V : Type u} (F : List V → V) (v : V) : {x | Hull F {v} x}.Countable := by
  have hcount : Countable (LL.Term ℕ) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (term_card _).trans (max_le le_rfl Cardinal.mk_le_aleph0)
  refine (Set.countable_range fun t : LL.Term ℕ => ev F (fun _ => v) t).mono ?_
  intro x hx
  induction hx with
  | base x hx => exact ⟨Term.var 0, by rw [Set.mem_singleton_iff.1 hx]; rfl⟩
  | app l _ ih =>
    choose t ht using fun i : Fin l.length => ih (l.get i) (List.get_mem _ _)
    refine ⟨Term.func (l := l.length) () t, ?_⟩
    show F (List.ofFn fun i => ev F (fun _ => v) (t i)) = F l
    congr 1
    conv_rhs => rw [← List.ofFn_get l]
    congr 1
    funext i
    exact ht i

theorem cj_jonsson {κ : Cardinal.{u}} (hκ : ℵ₁ < κ) (hJ : CompletelyJonsson κ) : Jonsson κ := by
  classical
  intro f
  let O : ZFSet.{u} := (ℵ₁ : Cardinal.{u}).ord.toZFSet
  let a : ZFSet.{u} := ZFSet.sep (fun X => X.Nonempty ∧ X.card ≤ ℵ₀) (powerset O)
  have hma : ∀ X, X ∈ a ↔ X ⊆ O ∧ X.Nonempty ∧ X.card ≤ ℵ₀ := fun X => by
    simp only [a, mem_sep, mem_powerset]
  have hUa : ZFSet.sUnion a = O := by
    ext x
    rw [mem_sUnion]
    constructor
    · rintro ⟨X, hX, hx⟩; exact ((hma X).1 hX).1 hx
    · intro hx
      refine ⟨{x}, (hma _).2 ⟨?_, ⟨x, mem_singleton.2 rfl⟩, ?_⟩, mem_singleton.2 rfl⟩
      · intro y hy; rw [mem_singleton.1 hy]; exact hx
      · rw [card_singleton]; exact Cardinal.one_le_aleph0
  have h0 : (∅ : ZFSet.{u}) ∈ O := by
    refine Ordinal.mem_toZFSet_iff.2 ⟨0, ?_, Ordinal.toZFSet_zero⟩
    rw [Cardinal.lt_ord, Ordinal.card_zero]
    exact Cardinal.aleph_pos 1
  have hκ0 : ℵ₀ ≤ κ := (Cardinal.aleph0_le_aleph 1).trans hκ.le
  have haW : a ∈ V_ κ.ord := by
    refine mem_vonNeumann_of_subset (y := powerset O) (fun x hx => (mem_sep.1 hx).1) ?_
    rw [mem_vonNeumann, rank_powerset, Ordinal.rank_toZFSet]
    exact (Cardinal.isSuccLimit_ord hκ0).succ_lt (Cardinal.ord_lt_ord.2 hκ)
  have hst : Stat (ZFSet.sUnion a) {X | X ∈ a} := by
    rw [hUa]
    intro F hF
    have hsub : ∀ x, Hull F {∅} x → x ∈ O := by
      intro x hx
      induction hx with
      | base x hx => rw [Set.mem_singleton_iff.1 hx]; exact h0
      | app l _ ih => exact hF l ih
    refine ⟨ZFSet.sep (Hull F {∅}) O, (hma _).2 ⟨fun x hx => (mem_sep.1 hx).1,
      ⟨∅, mem_sep.2 ⟨h0, Hull.base _ rfl⟩⟩, ?_⟩, fun x hx => (mem_sep.1 hx).1, fun l hl => ?_⟩
    · rw [← Cardinal.lift_le_aleph0.{u, u + 1}, ← cardinalMk_coe_sort]
      refine Cardinal.le_aleph0_iff_set_countable.2 ((hull_countable F ∅).mono ?_)
      intro x hx
      exact (mem_sep.1 hx).2
    · have h5 := Hull.app l fun x hx => (mem_sep.1 (hl x hx)).2
      exact mem_sep.2 ⟨hsub _ h5, h5⟩
  have hZoW : ∀ t : κ.ord.ToType, Zo t ∈ V_ κ.ord := fun t =>
    Ordinal.toZFSet_subset_vonNeumann _ (Zo_mem t)
  let toT : ZFSet.{u} → κ.ord.ToType := fun x => if h : ∃ t : κ.ord.ToType, Zo t = x then h.choose else f []
  have hT : ∀ t, toT (Zo t) = t := fun t => by
    have h : ∃ s : κ.ord.ToType, Zo s = Zo t := ⟨t, rfl⟩
    simp only [toT, h, dif_pos]
    exact Zo_inj h.choose_spec
  obtain ⟨X, ⟨hX1, hX2⟩, _, hX3⟩ := hJ a haW (by rw [hUa]; exact ⟨_, h0⟩) hst
    (fun l => Zo (f (l.map toT))) fun l _ => hZoW _
  refine ⟨{t | Zo t ∈ X}, le_antisymm ?_ ?_, ?_, ?_⟩
  · refine (Cardinal.mk_set_le _).trans ?_
    rw [Cardinal.mk_ord_toType]
  · have hs : ∀ y : {x // x ∈ X ∩ κ.ord.toZFSet}, ∃ t : κ.ord.ToType, Zo t = y.1 := fun y =>
      Zo_surj y.1 (mem_inter.1 y.2).2
    choose s hs using hs
    have hsX : ∀ y, s y ∈ {t | Zo t ∈ X} := fun y => by
      show Zo (s y) ∈ X
      rw [hs]; exact (mem_inter.1 y.2).1
    calc κ = _ := hX2.symm
      _ ≤ _ := Cardinal.mk_le_of_injective
        (f := fun y : Shrink.{u} {x // x ∈ X ∩ κ.ord.toZFSet} =>
          (⟨s ((equivShrink _).symm y), hsX _⟩ : {t | Zo t ∈ X})) (by
          intro y z h
          have h6 := congrArg Zo (congrArg Subtype.val h)
          simp only [hs] at h6
          exact (equivShrink _).symm.injective (Subtype.ext h6))
  · intro huniv
    have hOX : X ∩ ZFSet.sUnion a = O := by
      rw [hUa]
      ext x
      rw [mem_inter]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨t, rfl⟩ := Zo_surj (κ := κ) x
        (Ordinal.toZFSet_subset_toZFSet_iff.2 (Cardinal.ord_le_ord.2 hκ.le) h)
      have : t ∈ {t | Zo t ∈ X} := by rw [huniv]; trivial
      exact this
    have h7 := ((hma _).1 hX1).2.2
    rw [hOX, Ordinal.card_toZFSet, Cardinal.card_ord] at h7
    exact absurd Cardinal.aleph0_lt_aleph_one (not_lt.2 h7)
  · intro l hl
    have h8 := hX3 (l.map Zo) (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hl t ht)
    have e : (l.map Zo).map toT = l := by
      rw [List.map_map]
      exact (List.map_congr_left fun t _ => hT t).trans (List.map_id _)
    simp only [e] at h8
    exact h8

theorem OMA.solution : type_of% @OMA.S_mo_429400.main :=
  ⟨fun _ h1 h2 => ramsey_cj h1 h2, fun _ h1 h2 => cj_jonsson h1 h2⟩
