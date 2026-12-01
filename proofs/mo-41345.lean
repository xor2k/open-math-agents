import OMAStatements.S_mo_41345
import Mathlib

open scoped BigOperators
open Function Finset
open OMA.S_mo_41345


namespace OMA.LatinFour

private abbrev Fiber {A B : Type*} (f : A → B) (b : B) := {a // f a = b}

private theorem sum_fibers {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M]
    (f : A → B) (w : B → M) [DecidableEq B] :
    (∑ a, w (f a)) = ∑ b, Fintype.card (Fiber f b) • w b := by
  classical
  rw [← (Equiv.sigmaFiberEquiv f).sum_comp (fun a => w (f a)), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ x : Fiber f b, w (f x)) = _
  rw [← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun (x : Fiber f b) _ => congrArg w x.property

private theorem card_fibers {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) [DecidableEq B] :
    Fintype.card A = ∑ b, Fintype.card (Fiber f b) := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]

private theorem card_pred {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    Fintype.card {a // P a} = (univ.filter P).card := by
  rw [Fintype.card_subtype]

/-! Column partitions and their signed weights. -/

private def patternEquiv : Pattern ≃ Unit ⊕ (Fin 6 ⊕ (Fin 3 ⊕ (Fin 4 ⊕ Unit))) where
  toFun
    | .discrete => .inl ()
    | .pair i => .inr (.inl i)
    | .matching i => .inr (.inr (.inl i))
    | .triple i => .inr (.inr (.inr (.inl i)))
    | .all => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl _ => .discrete
    | .inr (.inl i) => .pair i
    | .inr (.inr (.inl i)) => .matching i
    | .inr (.inr (.inr (.inl i))) => .triple i
    | .inr (.inr (.inr (.inr _))) => .all
  left_inv := by intro t; cases t <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

private theorem prod_patterns {M : Type*} [CommMonoid M] (w : Pattern → M) :
    (∏ t, w t) = w .discrete * (∏ i, w (.pair i)) *
      (∏ i, w (.matching i)) * (∏ i, w (.triple i)) * w .all := by
  rw [← patternEquiv.symm.prod_comp w]
  simp [Fintype.prod_sum_type, patternEquiv, mul_assoc]

private def pairs : Fin 6 → Finset (Fin 4) :=
  ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]

private def leftIndex (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩
private def rightIndex (i : Fin 3) : Fin 6 := ⟨5-i.val, by omega⟩

private abbrev NonKind := Unit ⊕ (Fin 3 × Bool)
private abbrev Kind := Fin 4 ⊕ NonKind

private def pairKind (i : Fin 6) : NonKind :=
  if h : i.val < 3 then .inr (⟨i.val, h⟩, false)
  else .inr (⟨5-i.val, by omega⟩, true)

private def key : Pattern → Fin 4 → Kind
  | .discrete => .inl
  | .pair i => fun r => if r ∈ pairs i then .inr (pairKind i) else .inl r
  | .matching i => fun r =>
    .inr (.inr (i, !(decide (r ∈ pairs (leftIndex i)))))
  | .triple i => fun r => if r = i then .inl r else .inr (.inl ())
  | .all => fun _ => .inr (.inl ())

private def weight : Pattern → ℤ
  | .discrete => 1
  | .pair _ => -1
  | .matching _ => 1
  | .triple _ => 2
  | .all => -6

private def respects {A : Type*} (a : Fin 4 → A) (t : Pattern) : Prop :=
  ∀ r s, key t r = key t s → a r = a s

private instance {A : Type*} [DecidableEq A] (a : Fin 4 → A) (t : Pattern) :
    Decidable (respects a t) :=
  inferInstanceAs (Decidable (∀ r s, key t r = key t s → a r = a s))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem column_sieve_fin :
    ∀ a : Fin 4 → Fin 4, (∑ t, if respects a t then weight t else 0) =
      if Injective a then 1 else 0 := by decide +kernel

private theorem column_sieve {A : Type*} [DecidableEq A] (a : Fin 4 → A) :
    (∑ t, if respects a t then weight t else 0) = if Injective a then 1 else 0 := by
  let a' : Fin 4 → Fin 4 := fun r => (univ.filter fun s => a s = a r).min'
    ⟨r, by simp⟩
  have he (r s : Fin 4) : a' r = a' s ↔ a r = a s := by
    constructor
    · intro h
      have ha (u : Fin 4) : a (a' u) = a u := by
        have := Finset.min'_mem (univ.filter fun s => a s = a u) ⟨u, by simp⟩
        exact (Finset.mem_filter.mp this).2
      rw [← ha r, ← ha s, h]
    · intro h
      simp only [a', h]
  have hi : Injective a' ↔ Injective a := by
    simp only [Injective, he]
  have hr (t : Pattern) : respects a' t ↔ respects a t := by simp [respects, he]
  simpa only [hr, hi] using column_sieve_fin a'

private theorem factorial_branches :
    (∀ n d : ℕ, d ≤ n → symbolAssignments n d * (n-d).factorial = n.factorial) ∧
    (∀ n d : ℕ, n < d → symbolAssignments n d = 0) := by
  constructor
  · intro n d h
    simpa [symbolAssignments, Nat.mul_comm] using Nat.factorial_mul_descFactorial h
  · intro n d h
    exact Nat.descFactorial_eq_zero_iff_lt.mpr h

/-! Multiplicities and permutations of columns. -/

private def counts {k : ℕ} (p : Fin k → Pattern) : Counts k :=
  fun t => ⟨(univ.filter fun j => p j = t).card, by
    have := Finset.card_filter_le (s := (univ : Finset (Fin k))) (fun j => p j = t)
    simpa using Nat.lt_succ_of_le this⟩

private theorem card_count {k : ℕ} (p : Fin k → Pattern) (t : Pattern) :
    Fintype.card (Fiber p t) = (counts p t).val := card_pred _

private theorem counts_sum {k : ℕ} (p : Fin k → Pattern) :
    (∑ t, (counts p t).val) = k := by
  simpa only [card_count, Fintype.card_fin] using (card_fibers p).symm

private def recover {B : Type*} {D : B → Type*} (x : Sigma D) {b : B}
    (h : x.1 = b) : D b := h ▸ x.2

private theorem recover_spec {B : Type*} {D : B → Type*} (x : Sigma D) {b : B}
    (h : x.1 = b) : (⟨b, recover x h⟩ : Sigma D) = x := by
  obtain ⟨u,i⟩ := x
  cases h
  rfl

private def sigmaPart {A B : Type*} {D : B → Type*} (e : A ≃ Sigma D) (b : B) :
    Fiber (fun j => (e j).1) b ≃ D b where
  toFun j := recover (e j.1) j.2
  invFun i := ⟨e.symm ⟨b,i⟩, by simp⟩
  left_inv j := Subtype.ext (e.injective (by rw [e.apply_symm_apply, recover_spec]))
  right_inv i := by
    have h := recover_spec (e (e.symm ⟨b,i⟩)) (congrArg Sigma.fst (e.apply_symm_apply ⟨b,i⟩))
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h.trans (e.apply_symm_apply ⟨b,i⟩))).2

private noncomputable def ordersEquiv {k : ℕ} (m : Counts k) :
    (Σ p : Fiber counts m, ∀ t, Fiber p.1 t ≃ Fin (m t).val) ≃
      (Fin k ≃ Σ t, Fin (m t).val) := by
  classical
  let forward := fun (x : Σ p : Fiber counts m, ∀ t, Fiber p.1 t ≃ Fin (m t).val) =>
    (Equiv.sigmaFiberEquiv x.1.1).symm.trans (Equiv.sigmaCongrRight x.2)
  let getPattern := fun (e : Fin k ≃ Σ t, Fin (m t).val) j => (e j).1
  let part := fun (e : Fin k ≃ Σ t, Fin (m t).val) => sigmaPart e
  let backward := fun (e : Fin k ≃ Σ t, Fin (m t).val) =>
    (⟨⟨getPattern e, funext fun t => Fin.ext (by
        rw [← card_count, Fintype.card_congr (part e t), Fintype.card_fin])⟩,
      part e⟩ : Σ p : Fiber counts m, ∀ t, Fiber p.1 t ≃ Fin (m t).val)
  refine ⟨forward, backward, ?_, ?_⟩
  · rintro ⟨⟨p,hp⟩, e⟩
    have H : (backward (forward ⟨⟨p,hp⟩,e⟩)).1 = ⟨p,hp⟩ := rfl
    refine Sigma.ext H (heq_of_eq ?_)
    funext t
    apply Equiv.ext
    rintro ⟨j, hj⟩
    change recover (⟨p j, e (p j) ⟨j, rfl⟩⟩ : Σ t, Fin (m t).val) hj = e t ⟨j, hj⟩
    subst t
    rfl
  · intro e
    apply Equiv.ext
    intro j
    exact recover_spec (e j) rfl

set_option maxHeartbeats 3000000 in
private theorem card_orders {k : ℕ} (m : Counts k) :
    Fintype.card (Fiber counts m) =
      if (∑ t, (m t).val) = k then columnOrders m else 0 := by
  classical
  split_ifs with h
  · have hcard : Fintype.card (Σ t, Fin (m t).val) = k := by
      simpa using h
    let e : Fin k ≃ Σ t, Fin (m t).val :=
      Fintype.equivOfCardEq (by simpa using hcard.symm)
    have hmul := Fintype.card_congr (ordersEquiv m)
    rw [Fintype.card_equiv e, Fintype.card_fin, Fintype.card_sigma] at hmul
    have hprod (p : Fiber counts m) :
        Fintype.card (∀ t, Fiber p.1 t ≃ Fin (m t).val) =
          ∏ t, (m t).val.factorial := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro t _
      have h' : Fintype.card (Fiber p.1 t) = (m t).val := by
        rw [card_count, p.2]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [h'])), h']
    simp only [hprod, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hmul
    apply Nat.eq_div_of_mul_eq_right (Finset.prod_ne_zero_iff.mpr fun t _ => Nat.factorial_ne_zero _)
    rw [Nat.mul_comm]
    convert hmul using 2; rfl
  · let : IsEmpty (Fiber counts m) := ⟨fun p => h (p.2 ▸ counts_sum p.1)⟩
    exact Fintype.card_eq_zero

private theorem column_weight {k : ℕ} (p : Fin k → Pattern) :
    ∏ j, weight (p j) = sieveWeight (counts p) := by
  rw [← (Equiv.sigmaFiberEquiv p).prod_comp (fun j => weight (p j)), Fintype.prod_sigma]
  have h (t : Pattern) : (∏ x : Fiber p t, weight (p x)) = weight t ^ (counts p t).val := by
    have he (x : Fiber p t) : weight (p x) = weight t := congrArg weight x.property
    simp [he, card_count]
  change (∏ t, ∏ x : Fiber p t, weight (p x)) = _
  calc
    (∏ t, ∏ x : Fiber p t, weight (p x)) = ∏ t, weight t ^ (counts p t).val :=
      Finset.prod_congr rfl fun t _ => h t
    _ = _ := by
      rw [prod_patterns]
      simp only [sieveWeight, weight, one_pow, one_mul]
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
      rw [show (-6 : ℤ) = (-1) * 6 by decide, mul_pow]
      ring


/-! Row completions after labeling the nonsingleton blocks. -/

private def active (t : Pattern) (b : Kind) : Prop := ∃ r, key t r = b

private instance (t : Pattern) (b : Kind) : Decidable (active t b) :=
  inferInstanceAs (Decidable (∃ r, key t r = b))

private abbrev Block {k : ℕ} (p : Fin k → Pattern) (b : Kind) := {j // active (p j) b}
private abbrev NBlock {k : ℕ} (p : Fin k → Pattern) := Σ b : NonKind, Block p (.inr b)
private abbrev SBlock {k : ℕ} (p : Fin k → Pattern) (r : Fin 4) := Block p (.inl r)

private def complementary (x y : NonKind) : Prop :=
  match x, y with
  | .inr (i, b), .inr (j, c) => i = j ∧ b ≠ c
  | _, _ => False

private instance (x y : NonKind) : Decidable (complementary x y) := by
  rcases x with (_ | ⟨i,b⟩) <;> rcases y with (_ | ⟨j,c⟩) <;>
    unfold complementary <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem common_row :
    ∀ t u : Pattern, ∀ b c : NonKind, active t (.inr b) → active u (.inr c) →
      ((∃ r, key t r = .inr b ∧ key u r = .inr c) ↔ ¬ complementary b c) := by
  decide +kernel

private theorem single_row :
    ∀ t : Pattern, ∀ r s : Fin 4, key t r = .inl s → r = s := by decide

private def rowBlock {k : ℕ} {p : Fin k → Pattern} (r : Fin 4) :=
  {x : NBlock p // key (p x.2.1) r = .inr x.1}

private instance {k : ℕ} {p : Fin k → Pattern} (r : Fin 4) : Fintype (rowBlock (p := p) r) :=
  inferInstanceAs (Fintype {x : NBlock p // key (p x.2.1) r = .inr x.1})

private def colOf {k : ℕ} {p : Fin k → Pattern} {r : Fin 4} :
    SBlock p r ⊕ rowBlock (p := p) r → Fin k
  | .inl j => j.1
  | .inr x => x.1.2.1

private theorem single_key {k : ℕ} {p : Fin k → Pattern} {r : Fin 4} (j : SBlock p r) :
    key (p j) r = .inl r := by
  obtain ⟨s, hs⟩ := j.2
  rwa [single_row _ _ _ hs] at hs

private noncomputable def rowEquiv {k : ℕ} (p : Fin k → Pattern) (r : Fin 4) :
    Fin k ≃ SBlock p r ⊕ rowBlock (p := p) r := (Equiv.ofBijective colOf (by
  constructor
  · rintro (j | ⟨⟨b,j⟩,hb⟩) (l | ⟨⟨c,l⟩,hc⟩) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · change j.1 = l.1 at he
      have hh := single_key j
      rw [he] at hh
      exact False.elim (Sum.inl_ne_inr (hh.symm.trans hc))
    · change j.1 = l.1 at he
      have hh := single_key l
      rw [← he] at hh
      exact False.elim (Sum.inl_ne_inr (hh.symm.trans hb))
    · obtain ⟨j,hj⟩ := j
      obtain ⟨l,hl⟩ := l
      change j = l at he
      subst l
      have hbc : b = c := Sum.inr.inj (hb.symm.trans hc)
      subst c
      rfl
  · intro j
    cases h : key (p j) r with
    | inl s => exact ⟨.inl ⟨j,r,h.trans (congrArg Sum.inl (single_row _ _ _ h)).symm⟩, rfl⟩
    | inr b => exact ⟨.inr ⟨⟨b,j,r,h⟩,h⟩, rfl⟩)).symm

private theorem rowEquiv_single {k : ℕ} {p : Fin k → Pattern} {r : Fin 4}
    (j : SBlock p r) : rowEquiv p r j.1 = .inl j :=
  (rowEquiv p r).apply_symm_apply (.inl j)

private theorem rowEquiv_non {k : ℕ} {p : Fin k → Pattern} {r : Fin 4}
    (x : rowBlock (p := p) r) : rowEquiv p r x.1.2.1 = .inr x :=
  (rowEquiv p r).apply_symm_apply (.inr x)

private def Valid {k : ℕ} (p : Fin k → Pattern) (n : ℕ) :=
  {a : Fin 4 → Fin k → Fin n // (∀ r, Injective (a r)) ∧ ∀ j, respects (fun r => a r j) (p j)}

private noncomputable instance {k : ℕ} (p : Fin k → Pattern) (n : ℕ) : Fintype (Valid p n) := by
  unfold Valid
  infer_instance

private def Labeling {k : ℕ} (p : Fin k → Pattern) (n : ℕ) :=
  {f : NBlock p → Fin n // ∀ x y, f x = f y → x = y ∨ complementary x.1 y.1}

private noncomputable instance {k : ℕ} (p : Fin k → Pattern) (n : ℕ) : Fintype (Labeling p n) := by
  classical
  unfold Labeling
  exact Fintype.ofFinite _

private noncomputable def blockValue {k n : ℕ} {p : Fin k → Pattern} (a : Valid p n)
    {b : Kind} (j : Block p b) : Fin n := a.1 (Classical.choose j.2) j.1

private theorem blockValue_eq {k n : ℕ} {p : Fin k → Pattern} (a : Valid p n)
    {b : Kind} (j : Block p b) {r : Fin 4} (h : key (p j) r = b) :
    blockValue a j = a.1 r j := by
  exact a.2.2 j _ _ ((Classical.choose_spec j.2).trans h.symm)

private theorem row_label_injective {k n : ℕ} {p : Fin k → Pattern} (f : Labeling p n)
    (r : Fin 4) : Injective (fun x : rowBlock (p := p) r => f.1 x.1) := by
  intro x y he
  apply Subtype.ext
  exact (f.2 x.1 y.1 he).resolve_right
    ((common_row _ _ _ _ x.1.2.2 y.1.2.2).mp ⟨r, x.2, y.2⟩)

private noncomputable def getLabels {k n : ℕ} {p : Fin k → Pattern} (a : Valid p n) :
    Labeling p n := ⟨fun x => blockValue a x.2, by
      intro x y he
      by_cases hc : complementary x.1 y.1
      · exact Or.inr hc
      · obtain ⟨r, hx, hy⟩ := (common_row _ _ _ _ x.2.2 y.2.2).mpr hc
        have hj := a.2.1 r ((blockValue_eq a x.2 hx).symm.trans (he.trans (blockValue_eq a y.2 hy)))
        apply Or.inl
        obtain ⟨b, j, hj'⟩ := x
        obtain ⟨c, l, hl'⟩ := y
        change j = l at hj
        subst l
        have hbc : b = c := Sum.inr.inj (hx.symm.trans hy)
        subst c
        rfl⟩

private abbrev rowPalette {k n : ℕ} {p : Fin k → Pattern} (f : Labeling p n) (r : Fin 4) :=
  {z : Fin n // z ∉ Set.range (fun x : rowBlock (p := p) r => f.1 x.1)}

private noncomputable instance {k n : ℕ} {p : Fin k → Pattern}
    (f : Labeling p n) (r : Fin 4) : Fintype (rowPalette f r) := by
  classical
  exact Fintype.ofFinite _

private noncomputable def getSingles {k n : ℕ} {p : Fin k → Pattern} (a : Valid p n)
    (r : Fin 4) : SBlock p r ↪ rowPalette (getLabels a) r where
  toFun j := ⟨a.1 r j, by
    rintro ⟨x, hx⟩
    have he := a.2.1 r ((blockValue_eq a x.1.2 x.2).symm.trans hx)
    exact Sum.inr_ne_inl (by simpa only [he, single_key j] using x.2.symm)⟩
  inj' := fun x y h => Subtype.ext (a.2.1 r (congrArg Subtype.val h))

private noncomputable def assemble {k n : ℕ} {p : Fin k → Pattern}
    (f : Labeling p n) (s : ∀ r, SBlock p r ↪ rowPalette f r) : Valid p n := by
  let value := fun r => Sum.elim (fun j => (s r j).1) (fun x : rowBlock (p := p) r => f.1 x.1)
  refine ⟨fun r j => value r (rowEquiv p r j), fun r => ?_, fun j r t h => ?_⟩
  · apply Injective.comp _ (rowEquiv p r).injective
    rintro (x | x) (y | y) he
    · exact congrArg Sum.inl ((s r).injective (Subtype.ext he))
    · exact False.elim ((s r x).2 ⟨y, he.symm⟩)
    · exact False.elim ((s r y).2 ⟨x, he⟩)
    · exact congrArg Sum.inr (row_label_injective f r he)
  · change key (p j) r = key (p j) t at h
    cases hr : key (p j) r with
    | inl u =>
      have rt : r = t := (single_row _ _ _ hr).trans (single_row _ _ _ (h.symm.trans hr)).symm
      subst t
      rfl
    | inr b =>
      have ht : key (p j) t = .inr b := h.symm.trans hr
      let x : NBlock p := ⟨b,j,r,hr⟩
      change value r (rowEquiv p r j) = value t (rowEquiv p t j)
      rw [rowEquiv_non (⟨x,hr⟩ : rowBlock r), rowEquiv_non (⟨x,ht⟩ : rowBlock t)]
      rfl

private theorem assemble_non {k n : ℕ} {p : Fin k → Pattern}
    (f : Labeling p n) (s : ∀ r, SBlock p r ↪ rowPalette f r)
    (x : NBlock p) {r : Fin 4} (hr : key (p x.2.1) r = .inr x.1) :
    (assemble f s).1 r x.2.1 = f.1 x := by
  simp only [assemble, rowEquiv_non (⟨x,hr⟩ : rowBlock r)]
  rfl

private theorem assemble_single {k n : ℕ} {p : Fin k → Pattern}
    (f : Labeling p n) (s : ∀ r, SBlock p r ↪ rowPalette f r)
    (r : Fin 4) (j : SBlock p r) :
    (assemble f s).1 r j.1 = (s r j).1 := by
  simp only [assemble, rowEquiv_single j, Sum.elim_inl]

private noncomputable def validEquiv {k n : ℕ} (p : Fin k → Pattern) :
    Valid p n ≃ Σ f : Labeling p n, ∀ r, SBlock p r ↪ rowPalette f r where
  toFun a := ⟨getLabels a, getSingles a⟩
  invFun s := assemble s.1 s.2
  left_inv := by
    intro a
    apply Subtype.ext
    funext r j
    cases h : key (p j) r with
    | inl u =>
      obtain rfl := single_row _ _ _ h
      exact assemble_single _ _ r ⟨j, r, h⟩
    | inr b =>
      exact (assemble_non _ _ ⟨b, j, r, h⟩ h).trans (blockValue_eq a _ h)
  right_inv := by
    rintro ⟨f,s⟩
    have hf : getLabels (assemble f s) = f := by
      apply Subtype.ext
      funext x
      obtain ⟨r, hr⟩ := x.2.2
      exact (blockValue_eq _ x.2 hr).trans (assemble_non f s x hr)
    refine Sigma.ext hf ?_
    change HEq (getSingles (assemble f s)) s
    suffices ∀ (g : Labeling p n) (t : ∀ r, SBlock p r ↪ rowPalette g r), g = f →
        (∀ r j, (t r j).1 = (s r j).1) → HEq t s from
      this _ _ hf (assemble_single f s)
    intro g t hg ht
    subst g
    apply heq_of_eq
    funext r
    exact Function.Embedding.ext fun j => Subtype.ext (ht r j)

private theorem card_palette {k n : ℕ} {p : Fin k → Pattern} (f : Labeling p n) (r : Fin 4) :
    Fintype.card (rowPalette f r) = n - (k - Fintype.card (SBlock p r)) := by
  classical
  have he := Fintype.card_congr (rowEquiv p r)
  rw [Fintype.card_fin, Fintype.card_sum] at he
  have hr : Fintype.card (rowBlock (p := p) r) = k - Fintype.card (SBlock p r) := by omega
  have hrange := Fintype.card_congr
    (Equiv.ofInjective (fun x : rowBlock (p := p) r => f.1 x.1) (row_label_injective f r))
  rw [← hr, Fintype.card_subtype_compl, Fintype.card_fin, ← hrange]

private theorem card_valid {k n : ℕ} (hkn : k ≤ n) (p : Fin k → Pattern)
    (hS : ∀ r, Fintype.card (SBlock p r) = singles (counts p) r) :
    Fintype.card (Valid p n) = Fintype.card (Labeling p n) * rowCompletions n (counts p) := by
  classical
  rw [Fintype.card_congr (validEquiv p), Fintype.card_sigma]
  have h (f : Labeling p n) :
      Fintype.card (∀ r, SBlock p r ↪ rowPalette f r) = rowCompletions n (counts p) := by
    rw [Fintype.card_pi, rowCompletions]
    apply Finset.prod_congr rfl
    intro r _
    have hs : Fintype.card (SBlock p r) ≤ k := by
      simpa using Fintype.card_le_of_injective (fun j : SBlock p r => j.1) Subtype.val_injective
    rw [Fintype.card_embedding_eq, card_palette, hS]
    congr 1
    rw [← hS]
    omega
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rfl


/-! Complementary pairs of blocks sharing a symbol. -/

private abbrev PartialMatch (A B : Type*) := Σ s : Finset A, Σ t : Finset B, (↑t : Type _) ≃ (↑s : Type _)

private noncomputable def extractMatch {A B Z : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : A → Z) (g : B → Z)
    (hf : Injective f) (hg : Injective g) : PartialMatch A B := by
  classical
  let s := univ.filter fun a => ∃ b, f a = g b
  let t := univ.filter fun b => ∃ a, f a = g b
  have ht (b : (↑t : Type _)) : ∃ a, f a = g b := (Finset.mem_filter.mp b.2).2
  have hs (a : (↑s : Type _)) : ∃ b, f a = g b := (Finset.mem_filter.mp a.2).2
  let left : (↑t : Type _) → (↑s : Type _) := fun b =>
    ⟨(ht b).choose, Finset.mem_filter.mpr ⟨mem_univ _, b, (ht b).choose_spec⟩⟩
  have hl (b : (↑t : Type _)) : f (left b) = g b := (ht b).choose_spec
  refine ⟨s,t,Equiv.ofBijective left ⟨?_, ?_⟩⟩
  · intro b c h
    apply Subtype.ext
    apply hg
    rw [← hl b, ← hl c, h]
  · intro a
    obtain ⟨b,hb⟩ := hs a
    let x : (↑t : Type _) := ⟨b, Finset.mem_filter.mpr ⟨mem_univ _, a, hb⟩⟩
    exact ⟨x, Subtype.ext (hf ((hl x).trans hb.symm))⟩

private theorem extract_left {A B Z : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {f : A → Z} {g : B → Z} (hf : Injective f) (hg : Injective g) (a : A) :
    a ∈ (extractMatch f g hf hg).1 ↔ ∃ b, f a = g b := by
  classical
  simp [extractMatch]

private theorem extract_right {A B Z : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {f : A → Z} {g : B → Z} (hf : Injective f) (hg : Injective g) (b : B) :
    b ∈ (extractMatch f g hf hg).2.1 ↔ ∃ a, f a = g b := by
  classical
  simp [extractMatch]

private theorem extract_agrees {A B Z : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {f : A → Z} {g : B → Z} (hf : Injective f) (hg : Injective g)
    (b : (↑(extractMatch f g hf hg).2.1 : Type _)) :
    f ((extractMatch f g hf hg).2.2 b) = g b := by
  classical
  exact (show ∃ a, f a = g b from (Finset.mem_filter.mp b.2).2).choose_spec

section Colorings

variable {I U : Type*} {L R : I → Type*}
private abbrev Core (U : Type*) (L R : I → Type*) := U ⊕ Σ i, L i ⊕ R i

private def Lvertex (i : I) (x : L i) : Core U L R := .inr ⟨i,.inl x⟩
private def Rvertex (i : I) (x : R i) : Core U L R := .inr ⟨i,.inr x⟩

private def Cross (x y : Core U L R) : Prop :=
  ∃ (i : I) (a : L i) (b : R i), x = Lvertex i a ∧ y = Rvertex i b

private abbrev CoreColor (U : Type*) (L R : I → Type*) (Z : Type*) :=
  {f : Core U L R → Z // ∀ x y, f x = f y → x = y ∨ Cross x y ∨ Cross y x}

variable [Fintype I] [Fintype U] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
variable [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (R i)]

private noncomputable instance (Z : Type*) [Fintype Z] : Fintype (CoreColor U L R Z) :=
  Fintype.ofFinite _

private noncomputable instance (A B : Type*) [Fintype A] [Fintype B] :
    Fintype (PartialMatch A B) := by
  classical
  infer_instance

private abbrev Matchings (L R : I → Type*) := ∀ i, PartialMatch (L i) (R i)

private abbrev Reduced (U : Type*) (M : Matchings L R) :=
  Core U L (fun i => {b : R i // b ∉ (M i).2.1})

private def kept (M : Matchings L R) : Reduced U M → Core U L R
  | .inl u => .inl u
  | .inr ⟨i,.inl a⟩ => Lvertex i a
  | .inr ⟨i,.inr b⟩ => Rvertex i b.1

private def merge (M : Matchings L R) : Core U L R → Reduced U M
  | .inl u => .inl u
  | .inr ⟨i,.inl a⟩ => Lvertex i a
  | .inr ⟨i,.inr b⟩ =>
    if h : b ∈ (M i).2.1 then Lvertex i ((M i).2.2 ⟨b,h⟩).1
    else Rvertex i ⟨b,h⟩

omit [Fintype I] [Fintype U] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)] [∀ i, DecidableEq (L i)] in
private theorem merge_kept (M : Matchings L R) (x : Reduced U M) :
    merge M (kept M x) = x := by
  rcases x with (u | ⟨i,a | ⟨b,hb⟩⟩)
  · rfl
  · rfl
  · simp [kept, Rvertex, merge, hb]

omit [Fintype I] [Fintype U] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (R i)] in
private theorem left_injective {Z : Type*} (f : CoreColor U L R Z) (i : I) :
    Injective (fun a : L i => f.1 (Lvertex i a)) := by
  intro a b h
  rcases f.2 _ _ h with h | ⟨j,l,r,_,hr⟩ | ⟨j,l,r,_,hr⟩
  · simpa [Lvertex, Sigma.mk.inj_iff] using h
  · cases hr
  · cases hr

omit [Fintype I] [Fintype U] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (R i)] in
private theorem right_injective {Z : Type*} (f : CoreColor U L R Z) (i : I) :
    Injective (fun b : R i => f.1 (Rvertex i b)) := by
  intro a b h
  rcases f.2 _ _ h with h | ⟨j,l,r,hl,_⟩ | ⟨j,l,r,hl,_⟩
  · simpa [Rvertex, Sigma.mk.inj_iff] using h
  · cases hl
  · cases hl

private noncomputable def getMatchings {Z : Type*} (f : CoreColor U L R Z) :
    Matchings L R := fun i =>
  extractMatch (fun a => f.1 (Lvertex i a)) (fun b => f.1 (Rvertex i b))
    (left_injective f i) (right_injective f i)

omit [Fintype I] [Fintype U] in
private theorem getMatchings_right {Z : Type*} (f : CoreColor U L R Z) (i : I) (b : R i) :
    b ∈ (getMatchings f i).2.1 ↔ ∃ a, f.1 (Lvertex i a) = f.1 (Rvertex i b) :=
  extract_right _ _ _

omit [Fintype I] [Fintype U] in
private theorem getMatchings_left {Z : Type*} (f : CoreColor U L R Z) (i : I) (a : L i) :
    a ∈ (getMatchings f i).1 ↔ ∃ b, f.1 (Lvertex i a) = f.1 (Rvertex i b) :=
  extract_left _ _ _

omit [Fintype I] [Fintype U] in
private theorem color_merge {Z : Type*} (f : CoreColor U L R Z) (x : Core U L R) :
    f.1 (kept (getMatchings f) (merge (getMatchings f) x)) = f.1 x := by
  rcases x with (u | ⟨i,a | b⟩)
  · rfl
  · rfl
  · simp only [merge]
    split_ifs with h
    · exact extract_agrees (left_injective f i) (right_injective f i) ⟨b,h⟩
    · rfl

private noncomputable def getReduced {Z : Type*} (f : CoreColor U L R Z) :
    Reduced U (getMatchings f) ↪ Z where
  toFun x := f.1 (kept (getMatchings f) x)
  inj' := by
    intro x y he
    change f.1 (kept (getMatchings f) x) = f.1 (kept (getMatchings f) y) at he
    rcases f.2 _ _ he with h | ⟨i,a,b,hl,hr⟩ | ⟨i,a,b,hl,hr⟩
    · simpa only [merge_kept] using congrArg (merge (getMatchings f)) h
    · exfalso
      have hb := (getMatchings_right f i b).mpr ⟨a, by rwa [hl, hr] at he⟩
      rcases y with (u | ⟨j,v | ⟨w,hw⟩⟩)
      · cases hr
      · cases hr
      have hj : j = i := congrArg Sigma.fst (Sum.inr.inj hr)
      subst j
      have hwb : w = b := by simpa [kept, Rvertex, Sigma.mk.inj_iff] using hr
      exact hw (hwb ▸ hb)
    · exfalso
      have hb := (getMatchings_right f i b).mpr ⟨a, by rw [hl, hr] at he; exact he.symm⟩
      rcases x with (u | ⟨j,v | ⟨w,hw⟩⟩)
      · cases hr
      · cases hr
      have hj : j = i := congrArg Sigma.fst (Sum.inr.inj hr)
      subst j
      have hwb : w = b := by simpa [kept, Rvertex, Sigma.mk.inj_iff] using hr
      exact hw (hwb ▸ hb)

private def restore {Z : Type*} (M : Matchings L R) (e : Reduced U M ↪ Z) :
    CoreColor U L R Z := by
  refine ⟨fun x => e (merge M x), fun x y h => ?_⟩
  have he := e.injective h
  rcases x with (u | ⟨i,a | b⟩) <;> rcases y with (v | ⟨j,c | d⟩) <;>
    simp only [merge, Lvertex, Rvertex] at he
  · exact Or.inl (congrArg (kept M) he)
  · cases he
  · split at he <;> cases he
  · cases he
  · exact Or.inl (congrArg (kept M) he)
  · split at he
    · have hji : j = i := congrArg Sigma.fst (Sum.inr.inj he.symm)
      subst j
      exact Or.inr (Or.inl ⟨i,a,d,rfl,rfl⟩)
    · cases he
  · split at he <;> cases he
  · split at he
    · have hij : i = j := congrArg Sigma.fst (Sum.inr.inj he)
      subst i
      exact Or.inr (Or.inr ⟨j,c,b,rfl,rfl⟩)
    · cases he
  · split at he <;> split at he
    · left
      rename_i hb hd
      have hij : i = j := congrArg Sigma.fst (Sum.inr.inj he)
      subst j
      have hm : (M i).2.2 ⟨b,hb⟩ = (M i).2.2 ⟨d,hd⟩ := by
        apply Subtype.ext
        simpa [Sigma.mk.inj_iff] using he
      exact congrArg (Rvertex i) (congrArg Subtype.val ((M i).2.2.injective hm))
    · cases he
    · cases he
    · exact Or.inl (congrArg (kept M) he)

omit [Fintype I] [Fintype U] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)] [∀ i, DecidableEq (L i)] in
private theorem restore_shared {Z : Type*} (M : Matchings L R) (e : Reduced U M ↪ Z)
    (i : I) (a : L i) (b : R i) :
    (restore M e).1 (Lvertex i a) = (restore M e).1 (Rvertex i b) ↔
      ∃ h : b ∈ (M i).2.1, a = ((M i).2.2 ⟨b,h⟩).1 := by
  change e (Lvertex i a) = e (merge M (Rvertex i b)) ↔ _
  rw [e.injective.eq_iff]
  simp only [merge, Rvertex]
  split_ifs with h <;> simp [h, Lvertex]

private theorem match_ext {A B : Type*} (m m' : PartialMatch A B)
    (hl : m.1 = m'.1) (hr : m.2.1 = m'.2.1)
    (he : ∀ b (h : b ∈ m.2.1) (h' : b ∈ m'.2.1), (m.2.2 ⟨b,h⟩).1 = (m'.2.2 ⟨b,h'⟩).1) :
    m = m' := by
  obtain ⟨s,t,q⟩ := m
  obtain ⟨s',t',q'⟩ := m'
  change s = s' at hl
  change t = t' at hr
  subst s'
  subst t'
  have hq : q = q' := Equiv.ext fun b => Subtype.ext (he b.1 b.2 b.2)
  rw [hq]

omit [Fintype I] [Fintype U] in
private theorem get_restore {Z : Type*} (M : Matchings L R) (e : Reduced U M ↪ Z) :
    getMatchings (restore M e) = M := by
  funext i
  have hl : (getMatchings (restore M e) i).1 = (M i).1 := by
    ext a
    rw [getMatchings_left]
    constructor
    · rintro ⟨b,h⟩
      obtain ⟨hb,rfl⟩ := (restore_shared M e i a b).mp h
      exact ((M i).2.2 ⟨b,hb⟩).2
    · intro ha
      let x : (↑(M i).1 : Type _) := ⟨a,ha⟩
      let b := (M i).2.2.symm x
      exact ⟨b, (restore_shared M e i a b).mpr ⟨b.2, by simp [b, x]⟩⟩
  have hr : (getMatchings (restore M e) i).2.1 = (M i).2.1 := by
    ext b
    rw [getMatchings_right]
    constructor
    · rintro ⟨a,h⟩
      exact ((restore_shared M e i a b).mp h).choose
    · intro hb
      exact ⟨_, (restore_shared M e i _ b).mpr ⟨hb,rfl⟩⟩
  apply match_ext _ _ hl hr
  intro b hb hb'
  have h := extract_agrees (left_injective (restore M e) i) (right_injective (restore M e) i) ⟨b,hb⟩
  exact ((restore_shared M e i _ _).mp h).choose_spec

private noncomputable def coreEquiv {Z : Type*} :
    CoreColor U L R Z ≃ Σ M : Matchings L R, Reduced U M ↪ Z where
  toFun f := ⟨getMatchings f, getReduced f⟩
  invFun x := restore x.1 x.2
  left_inv f := Subtype.ext (funext (color_merge f))
  right_inv := by
    rintro ⟨M,e⟩
    have h := get_restore M e
    refine Sigma.ext h ?_
    change HEq (getReduced (restore M e)) e
    suffices ∀ (M' : Matchings L R) (e' : Reduced U M' ↪ Z), M' = M →
        (∀ x, e' x = e (merge M (kept M' x))) → HEq e' e from
      this _ _ h (fun _ => rfl)
    intro M' e' h' he
    subst M'
    exact heq_of_eq (Function.Embedding.ext fun x => (he x).trans (congrArg e (merge_kept M x)))

end Colorings

/-! Choosing the matched subsets and labeling the blocks after merging. -/

private theorem card_sizedFinsets (A : Type*) [Fintype A] [DecidableEq A] (h : ℕ) :
    Fintype.card {s : Finset A // s.card = h} = (Fintype.card A).choose h := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_powersetCard_univ.symm)),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

private theorem match_card_eq {A B : Type*} (m : PartialMatch A B) : m.1.card = m.2.1.card := by
  classical
  simpa only [Fintype.card_coe] using Fintype.card_congr m.2.2.symm

private def sizedMatchEquiv {A B : Type*} (h : ℕ) :
    {m : PartialMatch A B // m.2.1.card = h} ≃
      Σ s : {s : Finset A // s.card = h}, Σ t : {t : Finset B // t.card = h},
        (↑t.1 : Type _) ≃ (↑s.1 : Type _) where
  toFun m := ⟨⟨m.1.1,(match_card_eq m.1).trans m.2⟩, ⟨m.1.2.1,m.2⟩, m.1.2.2⟩
  invFun x := ⟨⟨x.1.1,x.2.1.1,x.2.2⟩,x.2.1.2⟩
  left_inv := by rintro ⟨⟨s,t,e⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨s,hs⟩,⟨t,ht⟩,e⟩; rfl

private theorem card_sizedMatch {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (h : ℕ) :
    Fintype.card {m : PartialMatch A B // m.2.1.card = h} =
      partialBijections (Fintype.card A) (Fintype.card B) h := by
  classical
  rw [Fintype.card_congr (sizedMatchEquiv h), Fintype.card_sigma]
  have hc (s : {s : Finset A // s.card = h}) (t : {t : Finset B // t.card = h}) :
      Fintype.card ((↑t.1 : Type _) ≃ (↑s.1 : Type _)) = h.factorial := by
    let e : (↑t.1 : Type _) ≃ (↑s.1 : Type _) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, s.2, t.2])
    rw [Fintype.card_equiv e, Fintype.card_coe, t.2]
  trans (∑ _ : {s : Finset A // s.card = h}, (Fintype.card B).choose h * h.factorial)
  · apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.card_sigma]
    simp only [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_sizedFinsets]
    rfl
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_sizedFinsets,
      partialBijections, Nat.mul_assoc]
    rfl

section CountMatchings

variable {I U : Type*} {L R : I → Type*}
variable [Fintype I] [DecidableEq I] [Fintype U] [∀ i, Fintype (L i)] [∀ i, Fintype (R i)]
variable [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (R i)]

private def sizes {k : ℕ} (hR : ∀ i, Fintype.card (R i) ≤ k) (M : Matchings L R) :
    I → Fin (k+1) := fun i =>
  ⟨(M i).2.1.card, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (hR i))⟩

private theorem card_sizeFiber {k : ℕ} (hR : ∀ i, Fintype.card (R i) ≤ k)
    (h : I → Fin (k+1)) :
    Fintype.card (Fiber (sizes hR : Matchings L R → _) h) =
      ∏ i, partialBijections (Fintype.card (L i)) (Fintype.card (R i)) (h i).val := by
  classical
  let e : Fiber (sizes hR : Matchings L R → _) h ≃
      ∀ i, {m : PartialMatch (L i) (R i) // m.2.1.card = (h i).val} :=
    (Equiv.subtypeEquivRight (q := fun M : Matchings L R => ∀ i, (M i).2.1.card = (h i).val)
      fun M => ⟨fun hm i => congrArg Fin.val (congrFun hm i),
        fun hm => funext fun i => Fin.ext (hm i)⟩).trans
      (Equiv.subtypePiEquivPi (β := fun i => PartialMatch (L i) (R i))
        (p := fun i m => m.2.1.card = (h i).val))
  rw [Fintype.card_congr e, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact card_sizedMatch _

omit [DecidableEq I] [∀ i, DecidableEq (L i)] in
private theorem card_reduced (M : Matchings L R) :
    Fintype.card (Reduced U M) = Fintype.card (Core U L R) - ∑ i, (M i).2.1.card := by
  have hre (i : I) : Fintype.card {b : R i // b ∉ (M i).2.1} =
      Fintype.card (R i) - (M i).2.1.card := by
    rw [Fintype.card_subtype_compl]
    rw [Fintype.card_coe]
  have h : Fintype.card (Reduced U M) + (∑ i, (M i).2.1.card) = Fintype.card (Core U L R) := by
    simp only [Fintype.card_sum, Fintype.card_sigma, hre, add_assoc, ← Finset.sum_add_distrib]
    apply congrArg (Fintype.card U + ·)
    apply Finset.sum_congr rfl
    intro i _
    have hi := Finset.card_le_univ (M i).2.1
    omega
  omega

private theorem card_coreColor {k n : ℕ} (hR : ∀ i, Fintype.card (R i) ≤ k) :
    Fintype.card (CoreColor U L R (Fin n)) =
      ∑ h : I → Fin (k+1),
        (∏ i, partialBijections (Fintype.card (L i)) (Fintype.card (R i)) (h i).val) *
          symbolAssignments n (Fintype.card (Core U L R) - ∑ i, (h i).val) := by
  classical
  rw [Fintype.card_congr (coreEquiv (U := U) (L := L) (R := R)), Fintype.card_sigma]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin, card_reduced]
  change (∑ M : Matchings L R, symbolAssignments n
    (Fintype.card (Core U L R) - ∑ i, (sizes hR M i).val)) = _
  rw [sum_fibers (sizes hR : Matchings L R → _) (fun h => symbolAssignments n
      (Fintype.card (Core U L R) - ∑ i, (h i).val))]
  simp only [card_sizeFiber, nsmul_eq_mul]
  rfl

end CountMatchings

/-! Block counts in terms of column multiplicities. -/

private def singlePairs : Fin 4 → Finset (Fin 6) := ![{3,4,5}, {1,2,5}, {0,2,4}, {0,1,3}]

private def eligible : Kind → Finset Pattern
  | .inl r => {.discrete, .triple r} ∪ (singlePairs r).image Pattern.pair
  | .inr (.inl _) => (univ.image Pattern.triple) ∪ {.all}
  | .inr (.inr (i, false)) => {.pair (leftIndex i), .matching i}
  | .inr (.inr (i, true)) => {.pair (rightIndex i), .matching i}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem active_eligible :
    ∀ t : Pattern, ∀ b : Kind, active t b ↔ t ∈ eligible b := by decide +kernel

private theorem card_block {k : ℕ} (p : Fin k → Pattern) (b : Kind) :
    Fintype.card (Block p b) = ∑ t ∈ eligible b, (counts p t).val := by
  rw [card_pred, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [sum_fibers p (fun t => if active t b then (1 : ℕ) else 0)]
  rw [← Finset.filter_univ_mem (eligible b), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : active t b
  · simp [ht, (active_eligible t b).mp ht, card_count]
  · have hn : t ∉ eligible b := fun h => ht ((active_eligible t b).mpr h)
    simp [ht, hn]

private abbrev Large {k : ℕ} (p : Fin k → Pattern) := Block p (.inr (.inl ()))
private abbrev Left {k : ℕ} (p : Fin k → Pattern) (i : Fin 3) := Block p (.inr (.inr (i,false)))
private abbrev Right {k : ℕ} (p : Fin k → Pattern) (i : Fin 3) := Block p (.inr (.inr (i,true)))

private theorem card_large {k : ℕ} (p : Fin k → Pattern) :
    Fintype.card (Large p) = (∑ i, (counts p (.triple i)).val) + (counts p .all).val := by
  rw [card_block, eligible, Finset.sum_union (by simp [Finset.disjoint_left]), Finset.sum_singleton]
  rw [Finset.sum_image (fun _ _ _ _ h => Pattern.triple.inj h)]

private theorem card_left {k : ℕ} (p : Fin k → Pattern) (i : Fin 3) :
    Fintype.card (Left p i) = leftBlocks (counts p) i := by
  rw [card_block, eligible, Finset.sum_pair (by simp), leftBlocks]
  rfl

private theorem card_right {k : ℕ} (p : Fin k → Pattern) (i : Fin 3) :
    Fintype.card (Right p i) = rightBlocks (counts p) i := by
  rw [card_block, eligible, Finset.sum_pair (by simp), rightBlocks]
  rfl

private theorem card_single {k : ℕ} (p : Fin k → Pattern) (r : Fin 4) :
    Fintype.card (SBlock p r) = singles (counts p) r := by
  rw [card_block, eligible, Finset.sum_union (by simp [Finset.disjoint_left]),
    Finset.sum_pair (by simp), Finset.sum_image (fun _ _ _ _ h => Pattern.pair.inj h)]
  fin_cases r <;> norm_num [singlePairs, singles, add_assoc]
  · rw [Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5)]
  · rw [Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 5} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (2 : Fin 6) ≠ 5)]
  · rw [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({2, 4} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (2 : Fin 6) ≠ 4)]
  · rw [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 3} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (1 : Fin 6) ≠ 3)]

private def coreBlockEquiv {k : ℕ} (p : Fin k → Pattern) :
    Core (Large p) (Left p) (Right p) ≃ NBlock p where
  toFun
    | .inl j => ⟨.inl (),j⟩
    | .inr ⟨i,.inl j⟩ => ⟨.inr (i,false),j⟩
    | .inr ⟨i,.inr j⟩ => ⟨.inr (i,true),j⟩
  invFun
    | ⟨.inl (),j⟩ => .inl j
    | ⟨.inr (i,false),j⟩ => .inr ⟨i,.inl j⟩
    | ⟨.inr (i,true),j⟩ => .inr ⟨i,.inr j⟩
  left_inv := by rintro (j | ⟨i,j | j⟩) <;> rfl
  right_inv := by
    rintro ⟨(_ | ⟨i,b⟩),j⟩
    · rfl
    · cases b <;> rfl

private theorem core_cross {k : ℕ} (p : Fin k → Pattern)
    (x y : Core (Large p) (Left p) (Right p)) :
    Cross x y ↔ ∃ i, (coreBlockEquiv p x).1 = .inr (i,false) ∧
      (coreBlockEquiv p y).1 = .inr (i,true) := by
  constructor
  · rintro ⟨i,a,b,rfl,rfl⟩
    exact ⟨i,rfl,rfl⟩
  · rintro ⟨i,hx,hy⟩
    rcases x with (a | ⟨j,a | a⟩) <;> rcases y with (b | ⟨l,b | b⟩) <;>
      simp [coreBlockEquiv] at hx hy
    subst j
    subst l
    exact ⟨i,a,b,rfl,rfl⟩

private theorem core_complement {k : ℕ} (p : Fin k → Pattern)
    (x y : Core (Large p) (Left p) (Right p)) :
    (Cross x y ∨ Cross y x) ↔ complementary (coreBlockEquiv p x).1 (coreBlockEquiv p y).1 := by
  rw [core_cross, core_cross]
  rcases (coreBlockEquiv p x).1 with (_ | ⟨i,b⟩) <;>
    rcases (coreBlockEquiv p y).1 with (_ | ⟨j,c⟩)
  · simp [complementary]
  · simp [complementary]
  · simp [complementary]
  · cases b <;> cases c <;> simp [complementary, eq_comm, and_comm]

private def labelCoreEquiv {k n : ℕ} (p : Fin k → Pattern) :
    Labeling p n ≃ CoreColor (Large p) (Left p) (Right p) (Fin n) :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (coreBlockEquiv p).symm (Equiv.refl _)) (by
    intro f
    constructor
    · intro hf x y he
      rcases hf _ _ he with h | h
      · exact Or.inl ((coreBlockEquiv p).injective h)
      · exact Or.inr ((core_complement p x y).mpr h)
    · intro hf x y he
      obtain ⟨u,rfl⟩ := (coreBlockEquiv p).surjective x
      obtain ⟨v,rfl⟩ := (coreBlockEquiv p).surjective y
      rcases hf u v he with h | h
      · exact Or.inl (congrArg (coreBlockEquiv p) h)
      · exact Or.inr ((core_complement p u v).mp h))

private theorem card_core {k : ℕ} (p : Fin k → Pattern) :
    Fintype.card (Core (Large p) (Left p) (Right p)) = C (counts p) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, card_large, card_left, card_right, C,
    leftBlocks, rightBlocks]
  let a := fun i : Fin 6 => (counts p (.pair i)).val
  let b := fun i : Fin 3 => (counts p (.matching i)).val
  let t := ∑ i : Fin 4, (counts p (.triple i)).val
  let u := (counts p .all).val
  change t + u + (∑ i : Fin 3, ((a (leftIndex i) + b i) + (a (rightIndex i) + b i))) =
    (∑ i, a i) + 2 * (∑ i, b i) + t + u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change t + u + ((a 0 + b 0 + (a 5 + b 0)) +
      ((a 1 + b 1 + (a 4 + b 1)) + (a 2 + b 2 + (a 3 + b 2)))) =
    (a 0 + (a 1 + (a 2 + (a 3 + (a 4 + a 5))))) + 2 * (b 0 + (b 1 + b 2)) + t + u
  ring

private theorem card_labels {k n : ℕ} (p : Fin k → Pattern) :
    Fintype.card (Labeling p n) = matchingSum n (counts p) := by
  have h (i : Fin 3) : Fintype.card (Right p i) ≤ k := by
    simpa using Fintype.card_le_of_injective (fun j : Right p i => j.1) Subtype.val_injective
  rw [Fintype.card_congr (labelCoreEquiv p), card_coreColor h, matchingSum]
  simp only [card_left, card_right, card_core]

/-! Summing the column sieve over all arrays. -/

private theorem prod_indicator {I R : Type*} [Fintype I] [CommSemiring R]
    (P : I → Prop) [DecidablePred P] [Decidable (∀ i, P i)] (w : I → R) :
    (∏ i, if P i then w i else 0) = if ∀ i, P i then ∏ i, w i else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem sieve {k n : ℕ} :
    (latinCount k n : ℤ) = ∑ p : Fin k → Pattern,
      (∏ j, weight (p j)) * (Fintype.card (Valid p n) : ℤ) := by
  classical
  let rowGood (a : Fin 4 → Fin k → Fin n) := ∀ r, Injective (a r)
  let colGood (a : Fin 4 → Fin k → Fin n) (j : Fin k) := Injective (fun r => a r j)
  let allowed (a : Fin 4 → Fin k → Fin n) (j : Fin k) (t : Pattern) :=
    respects (fun r => a r j) t
  calc
    (latinCount k n : ℤ) =
        ∑ a, if rowGood a ∧ (∀ j, colGood a j) then (1 : ℤ) else 0 := by
      simp only [latinCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      change (↑(if rowGood a ∧ (∀ j, colGood a j) then (1 : ℕ) else 0) : ℤ) = _
      split_ifs <;> rfl
    _ = ∑ a, if rowGood a then ∏ j, (∑ t, if allowed a j t then weight t else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [allowed, column_sieve]
      rw [prod_indicator]
      by_cases h : rowGood a <;> simp [h, colGood]
    _ = ∑ a, ∑ p : Fin k → Pattern,
          if rowGood a ∧ (∀ j, allowed a j (p j)) then (∏ j, weight (p j)) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.prod_sum]
      by_cases h : rowGood a
      · simp only [h, if_true, true_and]
        apply Finset.sum_congr rfl
        intro p _
        exact prod_indicator (fun j => allowed a j (p j)) (fun j => weight (p j))
      · simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      let w := ∏ j, weight (p j)
      change (∑ a, if rowGood a ∧ (∀ j, allowed a j (p j)) then w else 0) = _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      exact (Fintype.card_of_subtype _ (fun a => by simp [rowGood, allowed])).symm

private theorem count_eq {k n : ℕ} (hkn : k ≤ n) :
    (latinCount k n : ℤ) = correctedFormula k n := by
  classical
  rw [sieve]
  have hw (p : Fin k → Pattern) :
      (∏ j, weight (p j)) * (Fintype.card (Valid p n) : ℤ) =
        sieveWeight (counts p) * (matchingSum n (counts p) : ℤ) * (rowCompletions n (counts p) : ℤ) := by
    rw [column_weight, card_valid hkn p (card_single p), card_labels, Nat.cast_mul, mul_assoc]
  simp only [hw]
  rw [sum_fibers counts (fun m => sieveWeight m * (matchingSum n m : ℤ) * (rowCompletions n m : ℤ))]
  unfold correctedFormula
  apply Finset.sum_congr rfl
  intro m _
  rw [card_orders, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

end OMA.LatinFour

theorem OMA.solution : type_of% @OMA.S_mo_41345.main := by
  exact ⟨fun _ _ h => OMA.LatinFour.count_eq h, OMA.LatinFour.factorial_branches⟩
