import OMAStatements.S_mo_79565

open OMA.S_mo_79565

namespace OMA.P_mo_79565

def Orbit {J α : Type} (e : J → α) :=
  {f : J → α // ∃ g : Equiv.Perm α, f = fun j => g (e j)}

def orbitPoint {J α : Type} (e : J → α) (g : Equiv.Perm α) : Orbit e :=
  ⟨fun j => g (e j), ⟨g, rfl⟩⟩

def orbitAction {J α : Type} (e : J → α) : MulAction (Equiv.Perm α) (Orbit e) where
  smul g f := ⟨fun j => g (f.val j), by
    obtain ⟨p, hp⟩ := f.property
    exact ⟨g * p, by rw [hp]; rfl⟩⟩
  one_smul f := Subtype.ext rfl
  mul_smul g h f := Subtype.ext rfl

def orbitSet {J α : Type} (e : J → α) (hJ : Cardinal.mk J < Cardinal.mk α) :
    SmallSupportSet α where
  carrier := Orbit e
  action := orbitAction e
  supported f := ⟨Set.range f.val, Cardinal.mk_range_le.trans_lt hJ, fun g hg =>
    Subtype.ext (funext fun j => hg _ ⟨j, rfl⟩)⟩

def orbitCover {J α : Type} [Infinite α] (S : SmallSupportSet α)
    (e : J → α) (hJ : Cardinal.mk J < Cardinal.mk α) : Cover α S := by
  let T := orbitSet e hJ
  letI := S.action
  letI := T.action
  refine ⟨⟨S.carrier × T.carrier, inferInstance, ?_⟩, Prod.fst, ?_, ?_⟩
  · intro x
    obtain ⟨D, hD, hfix⟩ := S.supported x.1
    obtain ⟨F, hF, hfix'⟩ := T.supported x.2
    refine ⟨D ∪ F, (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk α) hD hF), ?_⟩
    intro g hg
    exact Prod.ext (hfix g fun a ha => hg a (Or.inl ha))
      (hfix' g fun a ha => hg a (Or.inr ha))
  · intro g x
    rfl
  · intro x
    exact ⟨(x, orbitPoint e 1), rfl⟩

theorem fixed_mem {α : Type} [Infinite α] {D : Set α}
    (hD : Cardinal.mk D < Cardinal.mk α) {a : α}
    (ha : ∀ g : Equiv.Perm α, (∀ x ∈ D, g x = x) → g a = a) : a ∈ D := by
  classical
  by_contra han
  have hsmall : Cardinal.mk (D ∪ {a} : Set α) < Cardinal.mk α :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk α)
      hD (by
        rw [Cardinal.mk_singleton]
        exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk α)))
  obtain ⟨b, hb⟩ := Cardinal.compl_nonempty_of_mk_lt_mk hsmall
  have hbn : b ∉ D := fun h => hb (Or.inl h)
  have hba : b ≠ a := fun h => hb (Or.inr h)
  have h := ha (Equiv.swap a b) (fun x hx => by
    rw [Equiv.swap_apply_def, if_neg (ne_of_mem_of_not_mem hx han),
      if_neg (ne_of_mem_of_not_mem hx hbn)])
  exact hba ((Equiv.swap_apply_left a b).symm.trans h)

theorem failure {α : Type} (hα : IsRegularStrongLimit α) (S : SmallSupportSet α)
    (hS : Nonempty S.carrier) (I : Type) (C : I → Cover α S)
    (hI : Cardinal.mk I < Cardinal.mk α) : ¬ IsWISC S C := by
  classical
  letI := hα.1
  obtain ⟨y⟩ := hS
  choose x hx using fun i => (C i).surjective y
  choose D hD hfix using fun i => (C i).domain.supported (x i)
  let U := ⋃ i, D i
  have hU : Cardinal.mk U < Cardinal.mk α := hα.2.1 I D hI hD
  have hJ := hα.2.2 U hU
  obtain ⟨e⟩ := (Cardinal.le_def (Set U) α).mp hJ.le
  let B := orbitCover S e hJ
  intro hw
  obtain ⟨i, s, hs, _⟩ := hw B
  let f : Orbit (e : Set U → α) := (s (x i)).2
  have hf (j : Set U) : f.val j ∈ U := by
    apply Set.mem_iUnion.mpr
    refine ⟨i, fixed_mem (hD i) ?_⟩
    intro g hg
    have h := hs g (x i)
    rw [hfix i g hg] at h
    exact (congrArg (fun z : B.domain.carrier => z.2.val j) h).symm
  obtain ⟨p, hp⟩ := f.property
  have hinj : Function.Injective f.val := hp.symm ▸ p.injective.comp e.injective
  have hle := Cardinal.mk_le_of_injective
    (f := fun j => (⟨f.val j, hf j⟩ : U)) (fun _ _ h => hinj (congrArg Subtype.val h))
  rw [Cardinal.mk_set] at hle
  exact (Cardinal.cantor _).not_ge hle

def terminalCover {α : Type} [Nonempty α] (E : Set α)
    (hE : Cardinal.mk E < Cardinal.mk α) : Cover α (unitSet α) :=
  ⟨orbitSet (@Subtype.val α (· ∈ E)) hE, fun _ => PUnit.unit, fun _ _ => rfl,
    fun y => ⟨orbitPoint _ 1, @Subsingleton.elim PUnit inferInstance _ y⟩⟩

theorem terminalMap {α : Type} [Nonempty α] (B : Cover α (unitSet α))
    (y : B.domain.carrier) (E : Set α) (hE : Cardinal.mk E < Cardinal.mk α)
    (hfix : ∀ g : Equiv.Perm α, (∀ a ∈ E, g a = a) → B.domain.action.smul g y = y) :
    ∃ s : (terminalCover E hE).domain.carrier → B.domain.carrier,
      EquivariantMap (terminalCover E hE).domain B.domain s ∧
      ∀ x, B.proj (s x) = (terminalCover E hE).proj x := by
  classical
  letI := B.domain.action
  let rep (f : Orbit (@Subtype.val α (· ∈ E))) := f.property.choose
  have hrep (f : Orbit (@Subtype.val α (· ∈ E))) (a : E) : f.val a = rep f a :=
    congrFun f.property.choose_spec a
  have hagree (p q : Equiv.Perm α) (h : ∀ a ∈ E, p a = q a) :
      p • y = q • y := by
    have h' := hfix (q⁻¹ * p) (fun a ha => by
      rw [Equiv.Perm.mul_apply, h a ha]
      exact q.symm_apply_apply a)
    have hh : q • ((q⁻¹ * p) • y) = q • y := congrArg (fun z => q • z) h'
    simpa only [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul] using hh
  refine ⟨fun f => rep f • y, ?_, fun _ => @Subsingleton.elim PUnit inferInstance _ _⟩
  intro g f
  change rep ((orbitAction _).smul g f) • y = g • (rep f • y)
  rw [← mul_smul]
  apply hagree
  intro a ha
  rw [← hrep _ ⟨a, ha⟩, Equiv.Perm.mul_apply, ← hrep f ⟨a, ha⟩]
  rfl

theorem natRegular : IsRegularStrongLimit ℕ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro I E hI hE
    simp only [Cardinal.mk_nat, Cardinal.mk_lt_aleph0_iff] at *
    letI := hI
    letI (i : I) := hE i
    infer_instance
  · intro E hE
    simp only [Cardinal.mk_nat, Cardinal.mk_lt_aleph0_iff] at *
    letI := hE
    letI := Fintype.ofFinite E
    infer_instance

end OMA.P_mo_79565

open OMA.P_mo_79565

theorem OMA.solution : type_of% @OMA.S_mo_79565.main := by
  refine ⟨fun _ => failure, ?_, natRegular, ?_⟩
  · intro α hα
    refine ⟨fun E => terminalCover E.val E.property, fun B => ?_⟩
    obtain ⟨y⟩ := B.surjective PUnit.unit
    obtain ⟨E, hE, hfix⟩ := B.domain.supported y
    exact ⟨⟨E, hE⟩, terminalMap B y E hE hfix⟩
  · classical
    have hs (F : Finset ℕ) : Cardinal.mk (F : Set ℕ) < Cardinal.mk ℕ := by
      rw [Cardinal.mk_nat, Cardinal.mk_lt_aleph0_iff]
      exact F.finite_toSet
    refine ⟨fun F => terminalCover (F : Set ℕ) (hs F), fun B => ?_⟩
    obtain ⟨y⟩ := B.surjective PUnit.unit
    obtain ⟨E, hE, hfix⟩ := B.domain.supported y
    have hfin : E.Finite := Cardinal.mk_lt_aleph0_iff.mp (Cardinal.mk_nat ▸ hE)
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    exact ⟨F, terminalMap B y (F : Set ℕ) (hs F) hfix⟩
