import OMAStatements.S_mo_414669

open OMA.S_mo_414669
open CategoryTheory Simplicial

universe u

private abbrev pt : SSet.{u} := (Functor.const _).obj (PUnit : Type u)
private abbrev emp : SSet.{u} := (Functor.const _).obj (PEmpty : Type u)

private abbrev vmap {n : ℕ} (i : Fin (n+1)) :
    (Opposite.op ⦋n⦌) ⟶ (Opposite.op ⦋0⦌) :=
  (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op

private def cut (k : Fin 2) : Interior ⦋2⦌ := by
  let t : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    { toFun := fun i => if i.val ≤ k.val then 0 else 1
      monotone' := by
        intro i j hij
        change (if i.val ≤ k.val then (0 : Fin 2) else 1) ≤
          (if j.val ≤ k.val then 0 else 1)
        have hij' : i.val ≤ j.val := hij
        split <;> split <;> first | decide | omega }
  refine ⟨t, ?_, ?_⟩
  · intro h
    have hh := SimplexCategory.congr_toOrderHom_apply h 2
    change (if 2 ≤ k.val then (0 : Fin 2) else 1) = 0 at hh
    rw [if_neg (by omega)] at hh
    exact (by decide : (1 : Fin 2) ≠ 0) hh
  · intro h
    have hh := SimplexCategory.congr_toOrderHom_apply h 0
    change (if 0 ≤ k.val then (0 : Fin 2) else 1) = 1 at hh
    rw [if_pos (Nat.zero_le _)] at hh
    exact (by decide : (0 : Fin 2) ≠ 1) hh

private lemma fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private lemma cut_complete (t : Interior ⦋2⦌) : ∃ k, cut k = t := by
  have h0 : t.val.toOrderHom 0 = 0 := by
    by_contra h
    apply t.property.2
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    have hm := t.val.toOrderHom.monotone (Fin.zero_le i)
    change t.val.toOrderHom i = 1
    rcases fin_two (t.val.toOrderHom 0) with h' | h'
    · exact (h h').elim
    rcases fin_two (t.val.toOrderHom i) with hi | hi
    · rw [h', hi] at hm
      exact (by decide : ¬ (1 : Fin 2) ≤ 0) hm |>.elim
    · exact hi
  have h2 : t.val.toOrderHom 2 = 1 := by
    by_contra h
    apply t.property.1
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    have hm := t.val.toOrderHom.monotone (show i ≤ (2 : Fin 3) from Fin.le_last i)
    change t.val.toOrderHom i = 0
    rcases fin_two (t.val.toOrderHom 2) with h' | h'
    · rcases fin_two (t.val.toOrderHom i) with hi | hi
      · exact hi
      · rw [h', hi] at hm
        exact (by decide : ¬ (1 : Fin 2) ≤ 0) hm |>.elim
    · exact (h h').elim
  have aux (k : Fin 2) (hk : (cut k).val.toOrderHom 1 = t.val.toOrderHom 1) :
      cut k = t := by
    apply Subtype.ext
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i
    · change (if 0 ≤ k.val then (0 : Fin 2) else 1) = t.val.toOrderHom 0
      rw [if_pos (Nat.zero_le _), h0]
    · exact hk
    · change (if 2 ≤ k.val then (0 : Fin 2) else 1) = t.val.toOrderHom 2
      rw [if_neg (by omega), h2]
  by_cases h : t.val.toOrderHom 1 = 0
  · exact ⟨1, aux 1 h.symm⟩
  · have h' : t.val.toOrderHom 1 = 1 := (fin_two _).resolve_left h
    exact ⟨0, aux 0 h'.symm⟩

private abbrev X : SSet.{u} × (SSet.{u} × SSet.{u}) := (pt, pt, pt)
private abbrev nv (n : ℕ) := Opposite.op ⦋n⦌
private abbrev L : SSet.{u} := leftAssoc.obj X
private abbrev R : SSet.{u} := rightAssoc.obj X

private abbrev la {n : ℕ} : L.obj (nv n) := .inl (.inl PUnit.unit)
private abbrev lc {n : ℕ} : L.obj (nv n) := .inr (.inl PUnit.unit)
private abbrev ra {n : ℕ} : R.obj (nv n) := .inl PUnit.unit
private abbrev rc {n : ℕ} : R.obj (nv n) := .inr (.inl (.inr (.inl PUnit.unit)))

private abbrev ll (a : (joinObj pt pt).obj (nv 2)) (k : Fin 2) : L.obj (nv 2) :=
  .inr (.inr (a, cut k, PUnit.unit))

private abbrev l₀ : L.obj (nv 2) := ll (.inl PUnit.unit) 1
private abbrev l₁ : L.obj (nv 2) := ll (.inr (.inr (PUnit.unit, cut 1, PUnit.unit))) 1

private lemma left_fiber (x : L.obj (nv 2))
    (h₀ : L.map (vmap (0 : Fin 3)) x = la)
    (h₁ : L.map (vmap (1 : Fin 3)) x = la)
    (h₂ : L.map (vmap (2 : Fin 3)) x = lc) :
    x = l₀ ∨ x = l₁ := by
  change Cell (joinObj pt pt) pt (nv 2) at x
  rcases x with a | (c | ⟨a, k, c⟩)
  · change Sum.inl _ = Sum.inr _ at h₂
    cases h₂
  · cases c
    cases h₀
  · cases c
    obtain ⟨k, rfl⟩ := cut_complete k
    rcases a with a | (b | ⟨a, j, b⟩)
    · cases a
      fin_cases k
      · cases h₁
      · exact Or.inl rfl
    · cases b
      fin_cases k <;> cases h₀
    · cases a
      cases b
      obtain ⟨j, rfl⟩ := cut_complete j
      fin_cases k
      · fin_cases j <;> cases h₁
      · fin_cases j
        · cases h₁
        · exact Or.inr rfl

private abbrev rr (k : Fin 2) (b : (joinObj pt pt).obj (nv 2)) : R.obj (nv 2) :=
  .inr (.inr (PUnit.unit, cut k, b))

private abbrev r₀ : R.obj (nv 2) := rr 1 (.inr (.inl PUnit.unit))
private abbrev r₁ : R.obj (nv 2) := rr 1 (.inr (.inr (PUnit.unit, cut 0, PUnit.unit)))
private abbrev r₂ : R.obj (nv 2) := rr 1 (.inr (.inr (PUnit.unit, cut 1, PUnit.unit)))

private lemma cut_ne : cut 0 ≠ cut 1 := by
  intro h
  have hh := SimplexCategory.congr_toOrderHom_apply (congrArg Subtype.val h) 1
  exact (by decide : (1 : Fin 2) ≠ 0) hh

private lemma r₀_ne_r₁ : r₀.{u} ≠ r₁.{u} := by
  intro h
  cases h

private lemma r₀_ne_r₂ : r₀.{u} ≠ r₂.{u} := by
  intro h
  cases h

private lemma r₁_ne_r₂ : r₁.{u} ≠ r₂.{u} := by
  intro h
  have h' := (Sum.inr.inj (Sum.inr.inj h))
  have h'' := Sum.inr.inj (congrArg (fun q => q.2.2) h')
  have h''' := Sum.inr.inj h''
  exact cut_ne (congrArg (fun q => q.2.1) h''')

private abbrev XA : SSet.{u} × (SSet.{u} × SSet.{u}) := (pt, emp, emp)
private abbrev XC : SSet.{u} × (SSet.{u} × SSet.{u}) := (emp, emp, pt)

private def fromEmp : emp.{u} ⟶ pt.{u} :=
  (Functor.const _).map (↾fun e : PEmpty => e.elim)

private abbrev inclA : XA.{u} ⟶ X.{u} := (𝟙 pt, fromEmp, fromEmp)
private abbrev inclC : XC.{u} ⟶ X.{u} := (fromEmp, fromEmp, 𝟙 pt)

private abbrev raSolo : (rightAssoc.obj XA.{u}).obj (nv 0) := .inl PUnit.unit
private abbrev rcSolo : (rightAssoc.obj XC.{u}).obj (nv 0) :=
  .inr (.inl (.inr (.inl PUnit.unit)))

private lemma left_A (x : (leftAssoc.obj XA.{u}).obj (nv 0)) :
    (leftAssoc.map inclA).app (nv 0) x = la := by
  change Cell (joinObj pt emp) emp (nv 0) at x
  rcases x with (a | (b | ⟨a, j, b⟩)) | (c | ⟨a, k, c⟩)
  · cases a
    rfl
  · exact b.elim
  · exact b.elim
  · exact c.elim
  · exact c.elim

private lemma left_C (x : (leftAssoc.obj XC.{u}).obj (nv 0)) :
    (leftAssoc.map inclC).app (nv 0) x = lc := by
  change Cell (joinObj emp emp) pt (nv 0) at x
  rcases x with (a | (b | ⟨a, j, b⟩)) | (c | ⟨(a | (b | ⟨a, j, b⟩)), k, c⟩)
  · exact a.elim
  · exact b.elim
  · exact a.elim
  · cases c
    rfl
  · exact a.elim
  · exact b.elim
  · exact a.elim

private lemma fixed_A (e : leftAssoc.{u} ≅ rightAssoc.{u}) :
    (e.inv.app X).app (nv 0) ra = la := by
  have h := congrArg (fun m => m.app (nv 0) raSolo) (e.inv.naturality inclA)
  change (e.inv.app X).app (nv 0) ra =
    (leftAssoc.map inclA).app (nv 0) ((e.inv.app XA).app (nv 0) raSolo) at h
  exact h.trans (left_A _)

private lemma fixed_C (e : leftAssoc.{u} ≅ rightAssoc.{u}) :
    (e.inv.app X).app (nv 0) rc = lc := by
  have h := congrArg (fun m => m.app (nv 0) rcSolo) (e.inv.naturality inclC)
  change (e.inv.app X).app (nv 0) rc =
    (leftAssoc.map inclC).app (nv 0) ((e.inv.app XC).app (nv 0) rcSolo) at h
  exact h.trans (left_C _)

private lemma transfer (e : leftAssoc.{u} ≅ rightAssoc.{u}) (x : R.obj (nv 2))
    (h₀ : R.map (vmap (0 : Fin 3)) x = ra)
    (h₁ : R.map (vmap (1 : Fin 3)) x = ra)
    (h₂ : R.map (vmap (2 : Fin 3)) x = rc) :
    (e.inv.app X).app (nv 2) x = l₀ ∨ (e.inv.app X).app (nv 2) x = l₁ := by
  have hv (i : Fin 3) : L.map (vmap i) ((e.inv.app X).app (nv 2) x) =
      (e.inv.app X).app (nv 0) (R.map (vmap i) x) :=
    (ConcreteCategory.congr_hom ((e.inv.app X).naturality (vmap i)) x).symm
  apply left_fiber
  · rw [hv, h₀, fixed_A]
  · rw [hv, h₁, fixed_A]
  · rw [hv, h₂, fixed_C]

theorem OMA.solution : type_of% @OMA.S_mo_414669.main := by
  refine ⟨fun e => ?_⟩
  let f := (e.inv.app X).app (nv 2)
  have f_inj : Function.Injective f := by
    intro x y h
    have hh := congrArg (fun z => (e.hom.app X).app (nv 2) z) h
    have hi (z : R.obj (nv 2)) : (e.hom.app X).app (nv 2) (f z) = z := by
      exact congrArg (fun m => (m.app X).app (nv 2) z) e.inv_hom_id
    rw [hi, hi] at hh
    exact hh
  have h₀ : f r₀ = l₀ ∨ f r₀ = l₁ := transfer e r₀ rfl rfl rfl
  have h₁ : f r₁ = l₀ ∨ f r₁ = l₁ := transfer e r₁ rfl rfl rfl
  have h₂ : f r₂ = l₀ ∨ f r₂ = l₁ := transfer e r₂ rfl rfl rfl
  have h01 : f r₀ ≠ f r₁ := fun h => r₀_ne_r₁ (f_inj h)
  have h02 : f r₀ ≠ f r₂ := fun h => r₀_ne_r₂ (f_inj h)
  have h12 : f r₁ ≠ f r₂ := fun h => r₁_ne_r₂ (f_inj h)
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    first
    | exact h01 (h₀.trans h₁.symm)
    | exact h02 (h₀.trans h₂.symm)
    | exact h12 (h₁.trans h₂.symm)
