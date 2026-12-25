import OMAStatements.S_mo_141056

/-!
Source: https://mathoverflow.net/questions/141056
Credit: @Kay0k1

Transvections show that all points outside the span of the parameters have the same type.
-/

namespace OMA.P_mo_141056

open OMA.S_mo_141056 FirstOrder FirstOrder.Language

lemma z2 (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

/-! ### Transvections -/

section
variable {N : Type} [AddCommGroup N] [Module (ZMod 2) N]

lemma add_self (x : N) : x + x = 0 := by
  have : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  rwa [add_smul, one_smul] at this

lemma exists_functional (W : Submodule (ZMod 2) N) (x y : N) (hx : x ∉ W) (hy : y ∉ W) :
    ∃ f : N →ₗ[ZMod 2] ZMod 2, (∀ w ∈ W, f w = 0) ∧ f x = 1 ∧ f y = 1 := by
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨g, hg, hg'⟩ := Submodule.exists_le_ker_of_notMem hy
  have hf1 : f x = 1 := (z2 _).resolve_left hf
  have hg1 : g y = 1 := (z2 _).resolve_left hg
  have hfW : ∀ w ∈ W, f w = 0 := fun w hw => LinearMap.mem_ker.1 (hf' hw)
  have hgW : ∀ w ∈ W, g w = 0 := fun w hw => LinearMap.mem_ker.1 (hg' hw)
  rcases z2 (f y) with h1 | h1
  · rcases z2 (g x) with h2 | h2
    · exact ⟨f + g, fun w hw => by simp [hfW w hw, hgW w hw], by simp [hf1, h2], by simp [hg1, h1]⟩
    · exact ⟨g, hgW, h2, hg1⟩
  · exact ⟨f, hfW, hf1, h1⟩

/-- The transvection `v ↦ v + f v • z`. -/
def tv (f : N →ₗ[ZMod 2] ZMod 2) (z : N) (hz : f z = 0) : N ≃ N where
  toFun v := v + f v • z
  invFun v := v + f v • z
  left_inv v := by
    simp only [map_add, map_smul, hz, smul_zero, add_zero]
    rw [add_assoc, add_self, add_zero]
  right_inv v := by
    simp only [map_add, map_smul, hz, smul_zero, add_zero]
    rw [add_assoc, add_self, add_zero]

variable [Lan.Structure N] (hN : ∀ v : Fin 2 → N, Structure.funMap (L := Lan) AddFn.add v = v 0 + v 1)

/-- The transvection as an automorphism of the structure. -/
def tvE (f : N →ₗ[ZMod 2] ZMod 2) (z : N) (hz : f z = 0)
    (hN : ∀ v : Fin 2 → N, Structure.funMap (L := Lan) AddFn.add v = v 0 + v 1) : N ≃[Lan] N where
  toEquiv := tv f z hz
  map_fun' := by
    intro n F v
    cases F
    change tv f z hz (Structure.funMap (L := Lan) AddFn.add v) = Structure.funMap (L := Lan) AddFn.add _
    rw [hN, hN]
    simp only [tv, Equiv.coe_fn_mk, map_add, add_smul, Function.comp]
    abel
  map_rel' := by
    intro n r
    exact r.elim

include hN in
lemma orbit (A : Set N) (S : Set N) (hS : A.Definable₁ Lan S) (x y : N) (hx : x ∉ Submodule.span (ZMod 2) A)
    (hy : y ∉ Submodule.span (ZMod 2) A) (h : x ∈ S) : y ∈ S := by
  obtain ⟨f, hf, h1, h2⟩ := exists_functional _ x y hx hy
  have hz : f (x + y) = 0 := by rw [map_add, h1, h2]; decide
  have hS' : A.Definable Lan {v : Fin 1 → N | v 0 ∈ S} := hS
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hS'
  have key : ∀ t : N, t ∈ S ↔ φ.Realize (Sum.elim (fun a : A => (a : N)) (fun _ : Fin 1 => t)) := fun t => by
    have := Set.ext_iff.1 hφ (fun _ => t)
    simpa using this
  rw [key] at h ⊢
  rw [← StrongHomClass.realize_formula (tvE f (x + y) hz hN)] at h
  convert h using 1
  funext i
  rcases i with a | i
  · change (a : N) = a + f a • (x + y)
    rw [hf a (Submodule.subset_span a.2), zero_smul, add_zero]
  · change y = x + f x • (x + y)
    rw [h1, one_smul, ← add_assoc, add_self, zero_add]

include hN in
lemma minimal (hi : Infinite N) (S : Set N) (hS : (Set.univ : Set N).Definable₁ Lan S) : S.Finite ∨ Sᶜ.Finite := by
  have hS' : (Set.univ : Set N).Definable Lan {v : Fin 1 → N | v 0 ∈ S} := hS
  obtain ⟨A, -, hA⟩ := Set.definable_iff_finitely_definable.1 hS'
  have hA' : (A : Set N).Definable₁ Lan S := hA
  have hfin : ((Submodule.span (ZMod 2) (A : Set N) : Submodule (ZMod 2) N) : Set N).Finite := by
    have : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (A : Set N)) :=
      Module.Finite.span_of_finite _ A.finite_toSet
    have : Finite (Submodule.span (ZMod 2) (A : Set N)) := Module.finite_of_finite (ZMod 2)
    exact Set.toFinite _
  by_cases h : ∃ x ∈ S, x ∉ Submodule.span (ZMod 2) (A : Set N)
  · obtain ⟨x, hx, hx'⟩ := h
    right
    refine hfin.subset fun y hy => ?_
    by_contra hy'
    exact hy (orbit hN _ S hA' x y hx' hy' hx)
  · left
    push Not at h
    exact hfin.subset h

end

lemma V_add (v : Fin 2 → V) : Structure.funMap (L := Lan) (M := V) AddFn.add v = v 0 + v 1 := rfl

/-! ### Models of the theory -/

/-- The function symbol. -/
def addF : Lan.Functions 2 := AddFn.add

/-- The term for a sum. -/
def tm {α : Type} (s t : Lan.Term α) : Lan.Term α := Term.func addF ![s, t]

lemma realize_tm {N : Type} [Lan.Structure N] {α : Type} (s t : Lan.Term α) (v : α → N) :
    (tm s t).realize v = Structure.funMap (L := Lan) AddFn.add ![s.realize v, t.realize v] := by
  unfold tm
  rw [Term.realize_func]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A bound variable. -/
def bv {n : ℕ} (i : Fin n) : Lan.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

def sComm : Lan.Sentence := BoundedFormula.all (BoundedFormula.all
  (Term.bdEqual (tm (bv (0 : Fin 2)) (bv 1)) (tm (bv 1) (bv 0))))
def sTwo : Lan.Sentence := BoundedFormula.all (BoundedFormula.all
  (Term.bdEqual (tm (tm (bv (0 : Fin 2)) (bv 0)) (bv 1)) (bv 1)))
def sAssoc : Lan.Sentence := BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
  (Term.bdEqual (tm (tm (bv (0 : Fin 3)) (bv 1)) (bv 2)) (tm (bv 0) (tm (bv 1) (bv 2))))))

section
variable (N : Type) [Lan.Structure N]

/-- The operation of the structure. -/
def op (x y : N) : N := Structure.funMap (L := Lan) AddFn.add ![x, y]

lemma r_comm : N ⊨ sComm ↔ ∀ x y : N, op N x y = op N y x := by
  simp only [sComm, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
    realize_tm, bv, Term.realize_var, Sum.elim_inr]
  rfl

lemma r_two : N ⊨ sTwo ↔ ∀ x y : N, op N (op N x x) y = y := by
  simp only [sTwo, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
    realize_tm, bv, Term.realize_var, Sum.elim_inr]
  rfl

lemma r_assoc : N ⊨ sAssoc ↔ ∀ x y z : N, op N (op N x y) z = op N x (op N y z) := by
  simp only [sAssoc, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
    realize_tm, bv, Term.realize_var, Sum.elim_inr]
  rfl

end

lemma stronglyMinimal : StronglyMinimal Lan V := by
  intro N _ h
  have tr : ∀ φ : Lan.Sentence, V ⊨ φ → N ⊨ φ := by
    intro φ hφ
    have : φ ∈ Lan.completeTheory N := by rw [h]; exact hφ
    exact this
  have hinf : Infinite N := (ElementarilyEquivalent.infinite_iff (L := Lan) (M := V) (N := N) h.symm).1 inferInstance
  have hc := (r_comm N).1 (tr _ ((r_comm V).2 fun x y => add_comm x y))
  have h2 := (r_two N).1 (tr _ ((r_two V).2 fun x y => by
    change x + x + y = y
    rw [add_self, zero_add]))
  have ha := (r_assoc N).1 (tr _ ((r_assoc V).2 fun x y z => add_assoc x y z))
  obtain ⟨o⟩ : Nonempty N := inferInstance
  let _ : Add N := ⟨op N⟩
  let _ : Zero N := ⟨op N o o⟩
  let _ : Neg N := ⟨id⟩
  let _ : AddCommGroup N :=
    { add_assoc := ha
      zero_add := h2 o
      add_zero := fun a => (hc _ _).trans (h2 o a)
      add_comm := hc
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a => ((h2 o (op N a a)).symm.trans (hc _ _)).trans (h2 a (op N o o)) }
  let _ : Module (ZMod 2) N := AddCommGroup.zmodModule (n := 2) fun x => by
    rw [two_nsmul]
    exact neg_add_cancel x
  refine ⟨hinf, fun S hS => minimal (N := N) (fun v => ?_) hinf S hS⟩
  change _ = op N (v 0) (v 1)
  unfold op
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ### Algebraic closure -/

lemma compl_infinite (W : Submodule (ZMod 2) V) (hW : W ≠ ⊤) : ((W : Set V)ᶜ).Infinite := by
  intro hfin
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt hW.lt_top
  have h1 : (W : Set V).Finite := by
    refine Set.Finite.of_finite_image (f := fun w => x + w) (hfin.subset ?_) (add_right_injective x).injOn
    rintro _ ⟨w, hw, rfl⟩ h
    exact hx ((Submodule.add_mem_iff_left W hw).1 h)
  have := h1.union hfin
  rw [Set.union_compl_self] at this
  exact Set.infinite_univ this

lemma acl_eq (A : Set V) : acl Lan A = Submodule.span (ZMod 2) A := by
  apply Set.Subset.antisymm
  · rintro x ⟨S, hS, hfin, hx⟩
    by_contra hx'
    refine compl_infinite (Submodule.span (ZMod 2) A) (fun h => hx' (by rw [h]; trivial)) (hfin.subset ?_)
    intro y hy
    exact orbit V_add A S hS x y hx' hy hx
  · have key : ∀ x ∈ Submodule.span (ZMod 2) A, x = 0 ∨ ∃ t : Lan.Term A, t.realize (fun a : A => (a : V)) = x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Or.inr ⟨Term.var ⟨x, hx⟩, rfl⟩
      | zero => exact Or.inl rfl
      | add x y _ _ hx hy =>
        rcases hx with rfl | ⟨t, rfl⟩
        · simpa using hy
        · rcases hy with rfl | ⟨s, rfl⟩
          · right; exact ⟨t, by simp⟩
          · right; exact ⟨tm t s, by rw [realize_tm]; rfl⟩
      | smul c x _ hx =>
        rcases z2 c with rfl | rfl
        · left; simp
        · simpa using hx
    intro x hx
    refine ⟨{x}, ?_, Set.finite_singleton x, rfl⟩
    change A.Definable Lan {v : Fin 1 → V | v 0 ∈ ({x} : Set V)}
    rw [Set.definable_iff_exists_formula_sum]
    rcases key x hx with rfl | ⟨t, rfl⟩
    · refine ⟨Term.equal (tm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))) (Term.var (Sum.inr 0)), ?_⟩
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_equal, realize_tm, Term.realize_var,
        Sum.elim_inr]
      change v 0 = 0 ↔ v 0 + v 0 = v 0
      constructor
      · intro h; rw [h, add_zero]
      · intro h; simpa using h
    · refine ⟨Term.equal (Term.var (Sum.inr 0)) (t.relabel Sum.inl), ?_⟩
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_equal, Term.realize_var,
        Sum.elim_inr, Term.realize_relabel]
      rfl

/-! ### Saturation -/

lemma saturated : Saturated Lan V := by
  classical
  intro A hA 𝒮 hdef hfip
  have hAfin : A.Finite := by
    rw [← Set.finite_coe_iff, ← Cardinal.lt_aleph0_iff_finite]
    exact hA.trans_le (Cardinal.mk_le_aleph0)
  set W := Submodule.span (ZMod 2) A with hW
  have hWfin : (W : Set V).Finite := by
    have : Module.Finite (ZMod 2) W := Module.Finite.span_of_finite _ hAfin
    have : Finite W := Module.finite_of_finite (ZMod 2)
    exact Set.toFinite _
  obtain ⟨z, hz⟩ : ∃ z, z ∉ W := by
    by_contra h
    push Not at h
    exact Set.infinite_univ (hWfin.subset fun x _ => h x)
  by_contra hcon
  push Not at hcon
  choose F hF hF' using hcon
  let 𝒯 : Finset (Set V) := insert (F z) (hWfin.toFinset.image F)
  obtain ⟨x, hx⟩ := hfip 𝒯 (by
    intro S hS
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hS) with rfl | hS
    · exact hF z
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hS
      exact hF w)
  by_cases hxW : x ∈ W
  · exact hF' x (hx _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hWfin.mem_toFinset.2 hxW))))
  · exact hF' z (orbit V_add A _ (hdef _ (hF z)) x z hxW hz (hx _ (Finset.mem_insert_self _ _)))

/-! ### Four lines in a plane -/

/-- The space of coordinates. -/
abbrev C : Type := Fin 3 → ZMod 2

/-- Two points on each of the four lines. -/
def p : Fin 4 → C := ![![0, 1, 0], ![1, 0, 0], ![1, 0, 0], ![1, 1, 0] ]
def q : Fin 4 → C := ![![0, 0, 1], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1] ]

/-- Membership of the lines. -/
def On (i : Fin 4) (w : C) : Prop := ∃ c d : ZMod 2, c • p i + d • q i = w

instance (i : Fin 4) (w : C) : Decidable (On i w) := inferInstanceAs (Decidable (∃ c d : ZMod 2, c • p i + d • q i = w))

lemma meet2 : ∀ s : Finset (Fin 4), s.card = 2 → ∃ w : C, w ≠ 0 ∧ ∀ i ∈ s, On i w := by decide

lemma meet3 : ∀ s : Finset (Fin 4), s.card = 3 → ∀ w : C, (∀ i ∈ s, On i w) → w = 0 := by decide

/-- The coordinates as a subspace of `V`. -/
noncomputable def emb : C →ₗ[ZMod 2] V :=
  (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun i : Fin 3 => (i : ℕ))) ∘ₗ
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin 3)).symm.toLinearMap

lemma emb_inj : Function.Injective emb :=
  (Finsupp.mapDomain_injective Fin.val_injective).comp (LinearEquiv.injective _)

/-- The lines in `V`. -/
noncomputable def line (i : Fin 4) : Set V := acl Lan (({emb (p i), emb (q i)} : Finset V) : Set V)

lemma mem_line (i : Fin 4) (x : V) : x ∈ line i ↔ ∃ w, On i w ∧ emb w = x := by
  unfold line
  rw [acl_eq, Finset.coe_pair, SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, d, rfl⟩
    exact ⟨c • p i + d • q i, ⟨c, d, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨c, d, rfl⟩, rfl⟩
    exact ⟨c, d, by simp⟩

lemma dim_le (E : Set V) (B : Finset V) (h : acl Lan (B : Set V) = E) : dim Lan E ≤ B.card :=
  Nat.sInf_le ⟨B, rfl, h⟩

lemma le_dim (W : Submodule (ZMod 2) V) (n : ℕ) (hn : n ≤ Module.finrank (ZMod 2) W)
    (hW : (W : Set V).Finite) : n ≤ dim Lan (W : Set V) := by
  refine le_csInf ⟨hW.toFinset.card, hW.toFinset, rfl, by rw [acl_eq, hW.coe_toFinset, Submodule.span_eq]⟩ ?_
  rintro m ⟨B', rfl, hB'⟩
  rw [acl_eq] at hB'
  have := SetLike.coe_injective hB'
  subst this
  exact hn.trans (finrank_span_finset_le_card B')

lemma part_eq (s : Finset (Fin 4)) (hs : s ≠ ∅) (x : V) : x ∈ part Lan line s ↔ ∀ i ∈ s, x ∈ line i := by
  simp [part, hs]

lemma part_finite (s : Finset (Fin 4)) (hs : s ≠ ∅) : (part Lan line s).Finite := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hs
  refine (Set.finite_range emb).subset fun x hx => ?_
  obtain ⟨w, -, rfl⟩ := (mem_line i x).1 ((part_eq s hs x).1 hx i hi)
  exact ⟨w, rfl⟩

/-- The sets `E_s` for nonempty `s` as subspaces. -/
noncomputable def partS (s : Finset (Fin 4)) : Submodule (ZMod 2) V :=
  ⨅ i ∈ s, Submodule.span (ZMod 2) (({emb (p i), emb (q i)} : Finset V) : Set V)

lemma partS_eq (s : Finset (Fin 4)) (hs : s ≠ ∅) : (partS s : Set V) = part Lan line s := by
  ext x
  rw [part_eq s hs, SetLike.mem_coe, partS]
  simp only [Submodule.mem_iInf, line, acl_eq, SetLike.mem_coe]

lemma part_empty : part Lan line ∅ = (LinearMap.range emb : Set V) := by
  ext x
  simp only [part, true_and, ne_eq, not_true_eq_false, false_and, or_false, Set.mem_ofPred_eq, acl_eq, SetLike.mem_coe]
  constructor
  · intro h
    refine Submodule.span_le.2 ?_ h
    refine Set.iUnion_subset fun i x hx => ?_
    obtain ⟨w, -, rfl⟩ := (mem_line i x).1 hx
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    have h1 : ∀ i w, On i w → emb w ∈ Submodule.span (ZMod 2) (⋃ i, line i) := fun i w h =>
      Submodule.subset_span (Set.mem_iUnion.2 ⟨i, (mem_line i _).2 ⟨w, h, rfl⟩⟩)
    have h2 : ∀ w : C, ∃ u, On 2 u ∧ ∃ t, On 0 t ∧ w = u + t := by decide
    obtain ⟨u, hu, t, ht, rfl⟩ := h2 w
    rw [map_add]
    exact Submodule.add_mem _ (h1 _ _ hu) (h1 _ _ ht)

/-- The dimensions of the sets `E_s`, in terms of the size of `s`. -/
def gd (n : ℕ) : ℤ := if n = 0 then 3 else if n = 1 then 2 else if n = 2 then 1 else 0

lemma bound (s : Finset (Fin 4)) : (-1 : ℤ) ^ s.card * gd s.card ≤ (-1 : ℤ) ^ s.card * (dim Lan (part Lan line s) : ℤ) := by
  have h4 : s.card ≤ 4 := by simpa using Finset.card_le_univ s
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hcases with h | h | h | h | h
  · obtain rfl := Finset.card_eq_zero.1 h
    have : 3 ≤ dim Lan (part Lan line ∅) := by
      rw [part_empty]
      refine le_dim _ 3 ?_ (Set.finite_range emb)
      rw [LinearMap.finrank_range_of_inj emb_inj]
      simp
    simp only [Finset.card_empty, pow_zero, one_mul, gd, if_true]
    exact_mod_cast this
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    have : dim Lan (part Lan line {i}) ≤ 2 := by
      refine (dim_le _ {emb (p i), emb (q i)} ?_).trans Finset.card_le_two
      ext x
      rw [part_eq _ (Finset.singleton_ne_empty i)]
      simp [line]
    rw [h]
    simp only [pow_one, gd, one_ne_zero, if_false, if_true]
    have : (dim Lan (part Lan line {i}) : ℤ) ≤ 2 := by exact_mod_cast this
    linarith
  · have hs : s ≠ ∅ := by rintro rfl; simp at h
    have : 1 ≤ dim Lan (part Lan line s) := by
      have hf := part_finite s hs
      rw [← partS_eq s hs] at hf ⊢
      refine le_dim _ 1 ?_ hf
      have : Finite (partS s) := hf.to_subtype
      rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
      obtain ⟨w, hw, hw'⟩ := meet2 s h
      refine ⟨emb w, ?_, fun h0 => hw (emb_inj (by rw [h0, map_zero]))⟩
      rw [← SetLike.mem_coe, partS_eq s hs, part_eq s hs]
      exact fun i hi => (mem_line i _).2 ⟨w, hw' i hi, rfl⟩
    rw [h]
    have : (1 : ℤ) ≤ dim Lan (part Lan line s) := by exact_mod_cast this
    simpa [gd] using this
  · have hs : s ≠ ∅ := by rintro rfl; simp at h
    have : dim Lan (part Lan line s) ≤ 0 := by
      refine (dim_le _ ∅ ?_).trans (by simp)
      ext x
      rw [acl_eq, part_eq s hs]
      simp only [Finset.coe_empty, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot]
      constructor
      · rintro rfl i _
        exact (mem_line i _).2 ⟨0, ⟨0, 0, by simp⟩, map_zero _⟩
      · intro hx
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hs
        obtain ⟨w, -, rfl⟩ := (mem_line i x).1 (hx i hi)
        rw [meet3 s h w fun j hj => ?_, map_zero]
        obtain ⟨w', hw', he⟩ := (mem_line j _).1 (hx j hj)
        rwa [← emb_inj he]
    rw [Nat.le_zero.1 this, h]
    simp [gd]
  · rw [h]
    simp [gd]

lemma not_flat : ¬ Flat Lan V := by
  intro h
  have h1 := h (Fin 4) line fun i => ⟨_, rfl⟩
  have h2 := Finset.sum_le_sum fun (s : Finset (Fin 4)) (_ : s ∈ Finset.univ) => bound s
  have h3 : ∑ s : Finset (Fin 4), (-1 : ℤ) ^ s.card * gd s.card = 1 := by decide
  have h4 := h2.trans h1
  rw [h3] at h4
  exact absurd h4 (by norm_num)

/-! ### The extension property -/

lemma generic (B : Type) [AddCommGroup B] [Module (ZMod 2) B] [Finite B] (A : Submodule (ZMod 2) B)
    (f : A →ₗ[ZMod 2] V) (hf : Function.Injective f) :
    ∃ g : B →ₗ[ZMod 2] V, Function.Injective g ∧ ∀ a : A, g a = f a := by
  classical
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl A
  obtain ⟨N, hN⟩ := Finite.exists_le (fun a : A => (f a).support.sup id)
  have hfN : ∀ a n, N < n → f a n = 0 := by
    intro a n hn
    by_contra hne
    have : n ≤ (f a).support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
    exact absurd (this.trans (hN a)) (by omega)
  have : Module.Finite (ZMod 2) D := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) D
  let k := Module.finrank (ZMod 2) D
  let j : Fin k → ℕ := fun i => N + 1 + i
  have hj : Function.Injective j := by
    intro x y h
    simp only [j] at h
    exact Fin.ext (by omega)
  let h : D →ₗ[ZMod 2] V := (Finsupp.lmapDomain (ZMod 2) (ZMod 2) j) ∘ₗ b.repr.toLinearMap
  have hinj : Function.Injective h := (Finsupp.mapDomain_injective hj).comp b.repr.injective
  have hlow : ∀ d n, n ≤ N → h d n = 0 := by
    intro d n hn
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨i, hi⟩
    simp only [j] at hi
    omega
  refine ⟨LinearMap.ofIsCompl hD f h, ?_, fun a => LinearMap.ofIsCompl_apply_left hD a⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, ha, d, hd, rfl⟩ := Submodule.mem_sup.1 (show x ∈ A ⊔ D by rw [hD.sup_eq_top]; trivial)
  have e1 : LinearMap.ofIsCompl hD f h a = f ⟨a, ha⟩ := LinearMap.ofIsCompl_apply_left hD ⟨a, ha⟩
  have e2 : LinearMap.ofIsCompl hD f h d = h ⟨d, hd⟩ := LinearMap.ofIsCompl_apply_right hD ⟨d, hd⟩
  rw [map_add, e1, e2] at hx
  have h1 : f ⟨a, ha⟩ = 0 := by
    ext n
    by_cases hn : n ≤ N
    · have := DFunLike.congr_fun hx n
      rwa [Finsupp.add_apply, hlow _ n hn, add_zero] at this
    · exact hfN _ n (by omega)
  have h2 : h ⟨d, hd⟩ = 0 := by rwa [h1, zero_add] at hx
  have h3 := congrArg Subtype.val (hf (h1.trans (map_zero f).symm))
  have h4 := congrArg Subtype.val (hinj (h2.trans (map_zero h).symm))
  simp only [ZeroMemClass.coe_zero] at h3 h4
  rw [h3, h4, add_zero]

theorem mainT : type_of% @OMA.S_mo_141056.main :=
  ⟨fun B _ _ _ A f hf => generic B A f hf, acl_eq, stronglyMinimal, saturated, not_flat⟩

end OMA.P_mo_141056

theorem OMA.solution : type_of% @OMA.S_mo_141056.main :=
  OMA.P_mo_141056.mainT
