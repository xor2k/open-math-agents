import OMAStatements.S_mo_492009
import Mathlib

/-!
Route: a nonprincipal ultraproduct of finite models. The N-th finite model is the Ackermann
coding Fin (t (N+1)) with t 0 = 0, t (k+1) = 2 ^ t k and y ∈ x iff bit y of x is set.
It is extensional, has the n-th level P^n(∅) (= 2 ^ t n - 1) for n ≤ N with all its subsets,
and the infinite construction schema holds trivially in a finite model (a nonempty set
without maximal element for a strict order is impossible, so P is empty and x = ∅ works).
Łoś's theorem then gives every instance of all three schemata in the ultraproduct.
-/

namespace OMA.P_mo_492009

open OMA.S_mo_492009

/-- The finite construction (separation inside a level) for arbitrary predicates. -/
def SepAt {M : Type} (E : M → M → Prop) (n : ℕ) : Prop :=
  ∀ Q : M → Prop, ∃ x s, atLevel E n x ∧ ∀ y, E y s ↔ E y x ∧ Q y

/-- The infinite construction schema for arbitrary predicates. -/
def InfSchema {M : Type} (E : M → M → Prop) : Prop :=
  ∀ (P : M → Prop) (R : M → M → Prop), (∀ a, ¬ R a a) → (∀ a b c, R a b → R b c → R a c) →
    (∀ a, P a → ∃ b, P b ∧ R a b) → ∃ x, ∀ y, E y x ↔ P y ∧ y ≠ x

/-- Tower: t 0 = 0, t (k+1) = 2 ^ t k. -/
def tw : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ tw k

/-- The N-th finite model (Ackermann coding). -/
abbrev Mf (N : ℕ) := Fin (tw (N + 1))

def Ef (N : ℕ) (y x : Mf N) : Prop := Nat.testBit x.val y.val = true

lemma hfin_tw_lt (k : ℕ) : tw k < tw (k + 1) := Nat.lt_two_pow_self

lemma hfin_tw_mono : Monotone tw := (strictMono_nat_of_lt_succ hfin_tw_lt).monotone

lemma hfin_bit_high (N : ℕ) (x : Mf N) (i : ℕ) (hi : tw (N + 1) ≤ i) :
    Nat.testBit x.val i = false := by
  apply Nat.testBit_lt_two_pow
  calc x.val < tw (N + 1) := x.isLt
    _ < 2 ^ tw (N + 1) := Nat.lt_two_pow_self
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi

lemma hfin_lt_iff (N : ℕ) (y : Mf N) (k : ℕ) :
    y.val < 2 ^ k ↔ ∀ t : Mf N, Ef N t y → t.val < k := by
  constructor
  · intro h t ht
    by_contra hc
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num)
      (not_lt.mp hc)))
    unfold Ef at ht
    rw [this] at ht
    exact absurd ht (by simp)
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hN : i < tw (N + 1)
    · by_contra hc
      have := h ⟨i, hN⟩ (by simpa [Ef] using hc)
      simp at this
      omega
    · exact hfin_bit_high N y i (not_lt.mp hN)

lemma hfin_level (N n : ℕ) (hn : n ≤ N) :
    ∃ h : 2 ^ tw n - 1 < tw (N + 1), atLevel (Ef N) n ⟨2 ^ tw n - 1, h⟩ := by
  have hlt : 2 ^ tw n - 1 < tw (N + 1) := by
    have h1 : 2 ^ tw n - 1 < 2 ^ tw n := Nat.sub_lt (by positivity) (by norm_num)
    have h2 : tw (n + 1) ≤ tw (N + 1) := hfin_tw_mono (by omega)
    exact lt_of_lt_of_le h1 h2
  refine ⟨hlt, ?_⟩
  induction n with
  | zero =>
    intro y
    simp [Ef, tw]
  | succ n ih =>
    obtain hz := ih (by omega) (lt_of_le_of_lt (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by norm_num) (hfin_tw_mono (Nat.le_succ n))) 1) hlt)
    refine ⟨_, hz, fun y => ?_⟩
    have e1 : Ef N y ⟨2 ^ tw (n + 1) - 1, hlt⟩ ↔ y.val < 2 ^ tw n := by
      simp [Ef, tw]
    rw [e1, hfin_lt_iff N y (tw n)]
    apply forall_congr'
    intro t
    apply imp_congr_right
    intro _
    simp [Ef]

lemma fin_ext (N : ℕ) : ∀ x y : Mf N, (∀ z, Ef N z x ↔ Ef N z y) → x = y := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < tw (N + 1)
  · have := h ⟨i, hi⟩
    unfold Ef at this
    simp only at this
    cases hx : Nat.testBit x.val i <;> cases hy : Nat.testBit y.val i <;> simp_all
  · rw [hfin_bit_high N x i (not_lt.mp hi), hfin_bit_high N y i (not_lt.mp hi)]

lemma fin_sep (N n : ℕ) (hn : n ≤ N) : SepAt (Ef N) n := by
  classical
  intro Q
  obtain ⟨hlt, hlev⟩ := hfin_level N n hn
  let f : Fin (tw n) → Bool := fun i => decide (∃ h : i.val < tw (N + 1), Q ⟨i.val, h⟩)
  have hs : Nat.ofBits f < tw (N + 1) :=
    lt_of_lt_of_le (Nat.ofBits_lt_two_pow f) (hfin_tw_mono (Nat.succ_le_succ hn))
  refine ⟨_, ⟨Nat.ofBits f, hs⟩, hlev, fun y => ?_⟩
  simp only [Ef, Nat.testBit_ofBits, Nat.testBit_two_pow_sub_one, f]
  by_cases hy : y.val < tw n
  · simp [hy, y.isLt]
  · simp [hy]

lemma fin_empty (N : ℕ) : ∃ x : Mf N, ∀ y, ¬ Ef N y x := by
  refine ⟨⟨0, ?_⟩, fun y => ?_⟩
  · show 0 < 2 ^ tw N
    positivity
  · simp [Ef]

lemma fin_inf (N : ℕ) : InfSchema (Ef N) := by
  intro P R hirr htr hmax
  have hP : ∀ a, ¬ P a := by
    intro a ha
    have i1 : IsTrans (Mf N) (fun x y : Mf N => R y x) := ⟨fun a b c h1 h2 => htr _ _ _ h2 h1⟩
    have i2 : Std.Irrefl (fun x y : Mf N => R y x) := ⟨fun a => hirr a⟩
    have wf : WellFounded (fun x y : Mf N => R y x) :=
      Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨m, hm, hmin⟩ := wf.has_min {x | P x} ⟨a, ha⟩
    obtain ⟨b, hb, hab⟩ := hmax m hm
    exact hmin b hb hab
  obtain ⟨x, hx⟩ := fin_empty N
  exact ⟨x, fun y => ⟨fun h => absurd h (hx y), fun h => absurd h.1 (hP y)⟩⟩

lemma fin_nonempty (N : ℕ) : Nonempty (Mf N) := by
  refine ⟨⟨0, ?_⟩⟩
  show 0 < 2 ^ tw N
  positivity

section htrall
open FirstOrder FirstOrder.Language

section htr

variable {N : Type} [lang.Structure N]

def htr_memRel : lang.Relations 2 := MemRel.mem

def htr_R (a b : N) : Prop := Structure.RelMap htr_memRel ![a, b]

noncomputable def htr_all {β : Type} (χ : lang.Formula (β ⊕ Unit)) : lang.Formula β :=
  χ.iAlls Unit

noncomputable def htr_ex {β : Type} (χ : lang.Formula (β ⊕ Unit)) : lang.Formula β :=
  χ.iExs Unit

def htr_mem {β : Type} (a b : β) : lang.Formula β :=
  Relations.formula₂ htr_memRel (Term.var a) (Term.var b)

lemma htr_all_realize {β : Type} (χ : lang.Formula (β ⊕ Unit)) (v : β → N) :
    (htr_all χ).Realize v ↔ ∀ m : N, χ.Realize (Sum.elim v (fun _ => m)) := by
  unfold htr_all
  rw [Formula.realize_iAlls]
  exact ⟨fun h m => h _, fun h i => h (i ())⟩

lemma htr_ex_realize {β : Type} (χ : lang.Formula (β ⊕ Unit)) (v : β → N) :
    (htr_ex χ).Realize v ↔ ∃ m : N, χ.Realize (Sum.elim v (fun _ => m)) := by
  unfold htr_ex
  rw [Formula.realize_iExs]
  exact ⟨fun ⟨i, h⟩ => ⟨i (), h⟩, fun ⟨m, h⟩ => ⟨_, h⟩⟩

lemma htr_mem_realize {β : Type} (a b : β) (v : β → N) :
    (htr_mem a b).Realize v ↔ htr_R (v a) (v b) := by
  unfold htr_mem
  exact Formula.realize_rel₂

noncomputable def htr_lev : ℕ → lang.Formula (Fin 1)
  | 0 => htr_all (htr_mem (Sum.inr ()) (Sum.inl 0)).not
  | n + 1 => htr_ex (((htr_lev n).relabel (fun _ => Sum.inr ())) ⊓
      htr_all ((htr_mem (Sum.inr ()) (Sum.inl (Sum.inl 0))).iff
        (htr_all ((htr_mem (Sum.inr ()) (Sum.inl (Sum.inr ()))).imp
          (htr_mem (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))))))

lemma htr_lev_realize (n : ℕ) : ∀ w : Fin 1 → N,
    (htr_lev n).Realize w ↔ atLevel htr_R n (w 0) := by
  induction n with
  | zero =>
    intro w
    simp only [htr_lev, Formula.realize_not, htr_all_realize, htr_mem_realize, Sum.elim_inl,
      Sum.elim_inr, atLevel]
  | succ n ih =>
    intro w
    simp only [htr_lev, htr_ex_realize, Formula.realize_inf, Formula.realize_relabel, ih,
      htr_all_realize, Formula.realize_iff, Formula.realize_imp, htr_mem_realize, Sum.elim_inl,
      Sum.elim_inr, atLevel, Function.comp_apply]

noncomputable def htr_extF : lang.Formula (Fin 2) :=
  (htr_all ((htr_mem (Sum.inr ()) (Sum.inl 0)).iff (htr_mem (Sum.inr ()) (Sum.inl 1)))).imp
    ((Term.var 0).equal (Term.var 1))

lemma htr_extF_realize (w : Fin 2 → N) :
    htr_extF.Realize w ↔ ((∀ z, htr_R z (w 0) ↔ htr_R z (w 1)) → w 0 = w 1) := by
  simp only [htr_extF, Formula.realize_imp, htr_all_realize, Formula.realize_iff, htr_mem_realize,
    Sum.elim_inl, Sum.elim_inr, Formula.realize_equal, Term.realize_var]

omit [lang.Structure N] in
lemma htr_comp_args {β : Type} (W : β → N) (a b : β) (p : ℕ → β) :
    W ∘ args a b p = args (W a) (W b) (W ∘ p) := by
  funext k
  rcases k with _ | _ | k <;> rfl

noncomputable def htr_sepF (n : ℕ) (φ : lang.Formula ℕ) : lang.Formula ℕ :=
  htr_ex (htr_ex (((htr_lev n).relabel (fun _ => Sum.inl (Sum.inr ()))) ⊓
    htr_all ((htr_mem (Sum.inr ()) (Sum.inl (Sum.inr ()))).iff
      ((htr_mem (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ())))) ⊓
        φ.relabel (args (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ())))
          (fun k => Sum.inl (Sum.inl (Sum.inl k))))))))

lemma htr_sepF_realize (n : ℕ) (φ : lang.Formula ℕ) (v : ℕ → N) :
    (htr_sepF n φ).Realize v ↔ ∃ x s, atLevel htr_R n x ∧
      (∀ y, htr_R y s ↔ htr_R y x ∧ φ.Realize (args y x v)) := by
  simp only [htr_sepF, htr_ex_realize, Formula.realize_inf, Formula.realize_relabel,
    htr_lev_realize, htr_all_realize, Formula.realize_iff, htr_mem_realize, htr_comp_args,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  rfl

noncomputable def htr_infA (ψ : lang.Formula ℕ) : lang.Formula ℕ :=
  htr_all (ψ.relabel (args (Sum.inr ()) (Sum.inr ()) Sum.inl)).not

noncomputable def htr_infB (ψ : lang.Formula ℕ) : lang.Formula ℕ :=
  htr_all (htr_all (htr_all
    ((ψ.relabel (args (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))
      (fun k => Sum.inl (Sum.inl (Sum.inl k))))).imp
    ((ψ.relabel (args (Sum.inl (Sum.inr ())) (Sum.inr ())
      (fun k => Sum.inl (Sum.inl (Sum.inl k))))).imp
    (ψ.relabel (args (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())
      (fun k => Sum.inl (Sum.inl (Sum.inl k)))))))))

noncomputable def htr_infC (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) : lang.Formula ℕ :=
  htr_all ((φ.relabel (fun _ => Sum.inr ())).imp
    (htr_ex ((φ.relabel (fun _ => Sum.inr ())) ⊓
      ψ.relabel (args (Sum.inl (Sum.inr ())) (Sum.inr ()) (fun k => Sum.inl (Sum.inl k))))))

noncomputable def htr_infD (φ : lang.Formula (Fin 1)) : lang.Formula ℕ :=
  htr_ex (htr_all ((htr_mem (Sum.inr ()) (Sum.inl (Sum.inr ()))).iff
    ((φ.relabel (fun _ => Sum.inr ())) ⊓
      ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl (Sum.inr ())))).not)))

noncomputable def htr_infF (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) : lang.Formula ℕ :=
  (htr_infA ψ).imp ((htr_infB ψ).imp ((htr_infC φ ψ).imp (htr_infD φ)))

lemma htr_infF_realize (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) (v : ℕ → N) :
    (htr_infF φ ψ).Realize v ↔
      ((∀ a : N, ¬ ψ.Realize (args a a v)) →
      (∀ a b c : N, ψ.Realize (args a b v) → ψ.Realize (args b c v) → ψ.Realize (args a c v)) →
      (∀ a : N, φ.Realize (fun _ => a) → ∃ b : N, φ.Realize (fun _ => b) ∧ ψ.Realize (args a b v)) →
      ∃ x : N, ∀ y, htr_R y x ↔ φ.Realize (fun _ => y) ∧ y ≠ x) := by
  simp only [htr_infF, htr_infA, htr_infB, htr_infC, htr_infD, htr_ex_realize, Formula.realize_inf, Formula.realize_relabel,
    htr_all_realize, Formula.realize_iff, Formula.realize_imp, Formula.realize_not,
    htr_mem_realize, htr_comp_args, Formula.realize_equal, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  rfl

end htr


lemma htr_level_unique {M : Type} (E : M → M → Prop)
    (hext : ∀ x y : M, (∀ z, E z x ↔ E z y) → x = y) :
    ∀ n x y, atLevel E n x → atLevel E n y → x = y := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy
    exact hext x y fun z => ⟨fun h => absurd h (hx z), fun h => absurd h (hy z)⟩
  | succ n ih =>
    rintro x y ⟨z1, h1, hx⟩ ⟨z2, h2, hy⟩
    obtain rfl := ih z1 z2 h1 h2
    exact hext x y fun w => (hx w).trans (hy w).symm

lemma htr_R_ms {M : Type} (E : M → M → Prop) :
    @htr_R M (membershipStructure E) = E := rfl

lemma htr_ms_R (N : Type) (S : lang.Structure N) :
    membershipStructure (@htr_R N S) = S := by
  obtain ⟨f, r⟩ := S
  unfold membershipStructure
  congr
  · funext n g
    exact (g : Empty).elim
  · funext n q t
    cases q
    simp only [htr_R, htr_memRel]
    congr
    funext j
    fin_cases j <;> rfl

lemma htr_mc (N : Type) [S : lang.Structure N]
    (h1 : ∀ x y : N, (∀ z, htr_R z x ↔ htr_R z y) → x = y)
    (h2 : ∀ (n : ℕ) (φ : lang.Formula ℕ) (v : ℕ → N),
      ∃ x s, atLevel htr_R n x ∧ (∀ y, htr_R y s ↔ htr_R y x ∧ φ.Realize (args y x v)))
    (h3 : ∀ (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) (v : ℕ → N),
      (∀ a : N, ¬ ψ.Realize (args a a v)) →
      (∀ a b c : N, ψ.Realize (args a b v) → ψ.Realize (args b c v) → ψ.Realize (args a c v)) →
      (∀ a : N, φ.Realize (fun _ => a) → ∃ b : N, φ.Realize (fun _ => b) ∧ ψ.Realize (args a b v)) →
      ∃ x : N, ∀ y, htr_R y x ↔ φ.Realize (fun _ => y) ∧ y ≠ x) :
    ModelsConstruction (@htr_R N S) := by
  unfold ModelsConstruction
  rw [htr_ms_R]
  exact ⟨h1, h2, h3⟩

lemma htr_los (M : ℕ → Type) [∀ i, lang.Structure (M i)] [∀ i, Nonempty (M i)]
    (u : Ultrafilter ℕ) {β : Type} (χ : lang.Formula β) (w : β → (u : Filter ℕ).Product M) :
    χ.Realize w ↔ ∀ᶠ i in (u : Filter ℕ), χ.Realize (fun b => (w b).out i) := by
  have hw : (fun b => (((w b).out : ∀ i, M i) : (u : Filter ℕ).Product M)) = w :=
    funext fun b => Quotient.out_eq' (w b)
  rw [← Ultraproduct.realize_formula_cast, hw]
  exact Iff.rfl

lemma transfer (M : ℕ → Type) (E : ∀ i, M i → M i → Prop) (hne : ∀ i, Nonempty (M i))
    (hext : ∀ i, ∀ x y : M i, (∀ z, E i z x ↔ E i z y) → x = y)
    (hsep : ∀ n, ∀ᶠ i in Filter.atTop, SepAt (E i) n)
    (hinf : ∀ i, InfSchema (E i)) :
    ∃ (M' : Type) (E' : M' → M' → Prop), Nonempty M' ∧ ModelsConstruction E' := by
  let _ : ∀ i, lang.Structure (M i) := fun i => membershipStructure (E i)
  have _ : ∀ i, Nonempty (M i) := hne
  let u : Ultrafilter ℕ := Filter.hyperfilter ℕ
  refine ⟨(u : Filter ℕ).Product M, htr_R, inferInstance, ?_⟩
  apply htr_mc
  · intro x y hxy
    have key : htr_extF.Realize ![x, y] := by
      rw [htr_los M u]
      filter_upwards with i
      rw [htr_extF_realize]
      exact hext i _ _
    exact (htr_extF_realize ![x, y]).1 key hxy
  · intro n φ v
    have key : (htr_sepF n φ).Realize v := by
      rw [htr_los M u]
      filter_upwards [(hsep n).filter_mono Nat.hyperfilter_le_atTop] with i hi
      rw [htr_sepF_realize]
      obtain ⟨x0, -, hx0, -⟩ := hi (fun _ => True)
      obtain ⟨x, s, hx, hs⟩ := hi (fun y => φ.Realize (args y x0 (fun k => (v k).out i)))
      obtain rfl := htr_level_unique (E i) (hext i) n x x0 hx hx0
      exact ⟨x, s, hx, hs⟩
    exact (htr_sepF_realize n φ v).1 key
  · intro φ ψ v
    have key : (htr_infF φ ψ).Realize v := by
      rw [htr_los M u]
      filter_upwards with i
      rw [htr_infF_realize]
      exact hinf i (fun y => φ.Realize (fun _ => y))
        (fun a b => ψ.Realize (args a b (fun k => (v k).out i)))
    exact (htr_infF_realize φ ψ v).1 key


end htrall

end OMA.P_mo_492009

open OMA.P_mo_492009 in
theorem OMA.solution : type_of% @OMA.S_mo_492009.main := by
  intro h
  apply h
  exact transfer Mf Ef fin_nonempty fin_ext
    (fun n => Filter.eventually_atTop.mpr ⟨n, fun N hN => fin_sep N n hN⟩) fin_inf
