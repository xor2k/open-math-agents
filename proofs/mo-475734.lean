import OMAStatements.S_mo_475734

/-!
Source: https://mathoverflow.net/questions/475734
Credit: @Kay0k1

A model with all reals has an elementary substructure of size continuum with all reals; it is
copied to the reals.  In the other direction take the Mostowski collapse.
-/

namespace OMA.S_mo_475734

open FirstOrder Cardinal

lemma mem_num (n : ℕ) (z : ZFSet.{0}) : z ∈ num n ↔ ∃ m < n, z = num m := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    simp only [num, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨m, hm.trans (Nat.lt_succ_self n), rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨m, h, rfl⟩

lemma num_inj : Function.Injective num := by
  have key : ∀ m n, m < n → num m ≠ num n := fun m n h e =>
    ZFSet.mem_irrefl (num n) ((mem_num n _).2 ⟨m, h, e.symm⟩)
  intro m n h
  rcases lt_trichotomy m n with h' | h' | h'
  · exact absurd h (key _ _ h')
  · exact h'
  · exact absurd h.symm (key _ _ h')

lemma sat_equiv {A : Type*} {B : Type*} {E : A → A → Prop} {F : B → B → Prop} (g : A ≃ B)
    (h : ∀ x y, E x y ↔ F (g x) (g y)) (T : Lset.Theory) : Sat E T ↔ Sat F T := by
  let _ := str E
  let _ := str F
  let G : A ≃[Lset] B :=
    { g with
      map_fun' := fun f _ => Empty.elim f
      map_rel' := by
        intro n r v
        cases r
        exact (h (v 0) (v 1)).symm }
  have : A ≅[Lset] B := G.toElementaryEmbedding.elementarilyEquivalent
  exact this.theory_model_iff

/-- a structure on a type of size continuum with all reals gives a code -/
lemma code_of (T : Lset.Theory) {A : Type 1} (i : A → ZFSet.{0}) (hi : Function.Injective i)
    (hA : #A = 𝔠) (hext : ∀ x y : A, (∀ z, i z ∈ i x ↔ i z ∈ i y) → x = y)
    (hr : ∀ B : Set ℕ, ∃ a, ∀ z, z ∈ i a ↔ ∃ n ∈ B, z = num n)
    (hn : ∀ n, ∃ a, i a = num n)
    (hT : Sat (fun x y => i x ∈ i y) T) :
    ∃ (X : Set (ℝ × ℝ)) (g : ℝ ≃ A), Code T X ∧ ∀ x y, (x, y) ∈ X ↔ i (g x) ∈ i (g y) := by
  have hg : Nonempty (ℝ ≃ A) := by
    rw [← Cardinal.lift_mk_eq']
    simp [hA, Cardinal.mk_real]
  obtain ⟨g⟩ := hg
  choose e he using hn
  refine ⟨{p | i (g p.1) ∈ i (g p.2)}, g, ⟨?_, ?_, ⟨fun n => g.symm (e n), ?_, ?_⟩, ?_⟩,
    fun x y => Iff.rfl⟩
  · intro x y h
    refine g.injective (hext _ _ fun z => ?_)
    have := h (g.symm z)
    simpa using this
  · intro s
    by_contra hc
    push Not at hc
    have : IsEmpty {f : ℕ → ZFSet.{0} // ∀ n, f (n + 1) ∈ f n} :=
      wellFounded_iff_isEmpty_descending_chain.1 ZFSet.mem_wf
    exact this.elim ⟨fun n => i (g (s n)), fun n => hc n⟩
  · intro n z
    show i (g z) ∈ i (g (g.symm (e n))) ↔ _
    rw [Equiv.apply_symm_apply, he, mem_num]
    refine exists_congr fun m => and_congr Iff.rfl ?_
    rw [← he m, hi.eq_iff, Equiv.eq_symm_apply]
  · intro B
    obtain ⟨a, ha⟩ := hr B
    refine ⟨g.symm a, fun z => ?_⟩
    show i (g z) ∈ i (g (g.symm a)) ↔ _
    rw [Equiv.apply_symm_apply, ha]
    refine exists_congr fun m => and_congr Iff.rfl ?_
    rw [← he m, hi.eq_iff, Equiv.eq_symm_apply]
  · exact (sat_equiv g (fun x y => Iff.rfl) T).2 hT

lemma num_mem {N : ZFSet.{0}} (hN : Big N) (n : ℕ) : num n ∈ N := by
  obtain ⟨a, ha, h⟩ := hN.2 {n}
  exact hN.1 a ha _ ((h _).2 ⟨n, rfl, rfl⟩)

/-- the membership symbol -/
def mb : Lset.Relations 2 := MemRel.mem

/-- first-order extensionality for a pair of points -/
noncomputable def extF : Lset.Formula (Fin 2) :=
  ((FirstOrder.Language.Relations.formula₂ (L := Lset) mb
      (.var (Sum.inr ())) (.var (Sum.inl 0))).iff
    (FirstOrder.Language.Relations.formula₂ (L := Lset) mb
      (.var (Sum.inr ())) (.var (Sum.inl 1)))).iAlls Unit

lemma extF_realize {A : Type*} [Lset.Structure A] (v : Fin 2 → A) : extF.Realize v ↔
    ∀ z : A, FirstOrder.Language.Structure.RelMap (L := Lset) mb ![z, v 0] ↔
      FirstOrder.Language.Structure.RelMap (L := Lset) mb ![z, v 1] := by
  unfold extF
  rw [FirstOrder.Language.Formula.realize_iAlls]
  constructor
  · intro h z
    have := h fun _ => z
    rw [FirstOrder.Language.Formula.realize_iff, FirstOrder.Language.Formula.realize_rel₂,
      FirstOrder.Language.Formula.realize_rel₂] at this
    exact this
  · intro h z
    rw [FirstOrder.Language.Formula.realize_iff, FirstOrder.Language.Formula.realize_rel₂,
      FirstOrder.Language.Formula.realize_rel₂]
    exact h (z ())

lemma hull (T : Lset.Theory) {N : ZFSet.{0}} (hN : Big N)
    (hT : Sat (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T) : ∃ X, Code T X := by
  let _ : Lset.Structure {x // x ∈ N} := str fun x y => x.1 ∈ y.1
  choose a ha hA using hN.2
  let f : Set ℕ → {x // x ∈ N} := fun B => ⟨a B, ha B⟩
  have hf : Function.Injective f := by
    intro B C h
    have h' : a B = a C := congrArg Subtype.val h
    ext n
    have h1 := hA B (num n)
    have h2 := hA C (num n)
    rw [h', h2] at h1
    constructor
    · intro hn
      obtain ⟨m, hm, e⟩ := h1.2 ⟨n, hn, rfl⟩
      exact num_inj e ▸ hm
    · intro hn
      obtain ⟨m, hm, e⟩ := h1.1 ⟨n, hn, rfl⟩
      exact num_inj e ▸ hm
  have hcard : Cardinal.lift.{1} #(Set ℕ) = 𝔠 := by simp
  have h1 : #(Set.range f) = 𝔠 := by
    have := Cardinal.mk_range_eq_of_injective (f := f) hf
    simpa using this
  have h3 : Lset.card ≤ ℵ₀ := by
    have : Countable Lset.Symbols := by
      have h1 : Countable (Σ l, Lset.Functions l) := by
        have : IsEmpty (Σ l, Lset.Functions l) := ⟨fun x => Empty.elim x.2⟩
        infer_instance
      have h2 : Countable (Σ l, Lset.Relations l) := by
        have : Subsingleton (Σ l, Lset.Relations l) := by
          constructor
          rintro ⟨_, r⟩ ⟨_, s⟩
          cases r; cases s; rfl
        infer_instance
      exact inferInstanceAs (Countable ((Σ l, Lset.Functions l) ⊕ (Σ l, Lset.Relations l)))
    exact Cardinal.mk_le_aleph0_iff.2 this
  obtain ⟨S, hS, hc⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq Lset
    (Set.range f) (𝔠 : Cardinal.{1}) aleph0_le_continuum (by rw [h1])
    (by simpa using h3.trans aleph0_le_continuum)
    (by simpa using h1 ▸ Cardinal.mk_set_le (Set.range f))
  have hSc : #S = 𝔠 := by simpa using hc
  have hin : ∀ B, ∃ x : S, x.1 = f B := fun B => ⟨⟨f B, hS ⟨B, rfl⟩⟩, rfl⟩
  refine (fun ⟨X, _, hX, _⟩ => ⟨X, hX⟩ : (∃ (X : Set (ℝ × ℝ)) (g : ℝ ≃ S), Code T X ∧
    ∀ x y, (x, y) ∈ X ↔ (g x).1.1 ∈ (g y).1.1) → ∃ X, Code T X) (code_of T (A := S)
      (fun x => x.1.1) (fun x y h => Subtype.ext (Subtype.ext h)) hSc ?_ ?_ ?_ ?_)
  · intro x y h
    have h1 : extF.Realize (![x, y] : Fin 2 → S) := (extF_realize _).2 h
    have h2 := (S.subtype.map_formula extF ![x, y]).2 h1
    have h4 := (extF_realize _).1 h2
    apply Subtype.ext
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact (h4 ⟨z, hN.1 _ x.1.2 z hz⟩).1 hz
    · intro hz
      exact (h4 ⟨z, hN.1 _ y.1.2 z hz⟩).2 hz
  · intro B
    obtain ⟨x, hx⟩ := hin B
    refine ⟨x, ?_⟩
    rw [hx]; exact hA B
  · intro n
    obtain ⟨x, hx⟩ := hin {m | m < n}
    refine ⟨x, ?_⟩
    rw [hx]
    apply ZFSet.ext
    intro z
    rw [mem_num]; exact hA _ z
  · have h5 : S ⊨ T := by
      have : (S : Type 1) ≅[Lset] {x // x ∈ N} := S.elementarilyEquivalent
      exact this.theory_model_iff.2 hT
    have e : (str fun x y : S => x.1.1 ∈ y.1.1) =
        (inferInstance : Lset.Structure S) := by
      ext n r v
      · exact Empty.elim r
      · cases r; exact Iff.rfl
    unfold Sat
    rw [e]; exact h5

section Coll

variable {X : Set (ℝ × ℝ)} (hwf : WellFounded fun x y => (x, y) ∈ X)

/-- the Mostowski collapse -/
noncomputable def coll : ℝ → ZFSet.{0} :=
  hwf.fix fun x ih => ZFSet.range fun y : {y // (y, x) ∈ X} => ih y.1 y.2

lemma mem_coll (x : ℝ) (z : ZFSet.{0}) : z ∈ coll hwf x ↔ ∃ y, (y, x) ∈ X ∧ coll hwf y = z := by
  have : coll hwf x = ZFSet.range fun y : {y // (y, x) ∈ X} => coll hwf y.1 := hwf.fix_eq _ _
  rw [this, ZFSet.mem_range]
  exact ⟨fun ⟨y, h⟩ => ⟨y.1, y.2, h⟩, fun ⟨y, h, h'⟩ => ⟨⟨y, h⟩, h'⟩⟩

lemma coll_inj (hext : ∀ x y, (∀ z, (z, x) ∈ X ↔ (z, y) ∈ X) → x = y) :
    Function.Injective (coll hwf) := by
  intro x
  induction x using hwf.induction with
  | _ x ih =>
    intro y h
    refine hext _ _ fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨u, hu, e⟩ := (mem_coll hwf y _).1 (h ▸ (mem_coll hwf x _).2 ⟨z, hz, rfl⟩)
      rw [ih z hz e.symm]; exact hu
    · obtain ⟨u, hu, e⟩ := (mem_coll hwf x _).1 (h ▸ (mem_coll hwf y _).2 ⟨z, hz, rfl⟩)
      rw [← ih u hu e]; exact hu

end Coll

lemma decode (T : Lset.Theory) {X : Set (ℝ × ℝ)} (hX : Code T X) : ∃ N : ZFSet.{0}, Big N ∧
    Sat (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T ∧ (∃ π, Collapse X N π) ∧
    ∀ N' π', (∀ x ∈ N', ∀ y ∈ x, y ∈ N') → Collapse X N' π' → N' = N := by
  obtain ⟨hext, hs, ⟨e, he, hr⟩, hT⟩ := hX
  have hwf : WellFounded fun x y => (x, y) ∈ X := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    exact ⟨fun ⟨s, h⟩ => by obtain ⟨n, hn⟩ := hs s; exact hn (h n)⟩
  have hinj := coll_inj hwf hext
  have hmem : ∀ x y, (x, y) ∈ X ↔ coll hwf x ∈ coll hwf y := by
    intro x y
    rw [mem_coll]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, h, e⟩ => hinj e ▸ h⟩
  have hN : ∀ y, y ∈ ZFSet.range (coll hwf) ↔ ∃ x, coll hwf x = y := fun y => ZFSet.mem_range
  have hnum : ∀ n, coll hwf (e n) = num n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      apply ZFSet.ext
      intro z
      rw [mem_coll, mem_num]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨m, hm, rfl⟩ := (he n y).1 hy
        exact ⟨m, hm, ih m hm⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨e m, (he n _).2 ⟨m, hm, rfl⟩, ih m hm⟩
  refine ⟨ZFSet.range (coll hwf), ⟨?_, ?_⟩, ?_, ⟨coll hwf, hinj, hN, hmem⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨u, rfl⟩ := (hN x).1 hx
    obtain ⟨v, -, rfl⟩ := (mem_coll hwf u y).1 hy
    exact (hN _).2 ⟨v, rfl⟩
  · intro A
    obtain ⟨r, h⟩ := hr A
    refine ⟨coll hwf r, (hN _).2 ⟨r, rfl⟩, fun z => ?_⟩
    rw [mem_coll]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨n, hn, rfl⟩ := (h y).1 hy
      exact ⟨n, hn, hnum n⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨e n, (h _).2 ⟨n, hn, rfl⟩, hnum n⟩
  · let g : ℝ ≃ {x // x ∈ ZFSet.range (coll hwf)} := Equiv.ofBijective
      (fun x => ⟨coll hwf x, (hN _).2 ⟨x, rfl⟩⟩)
      ⟨fun x y h => hinj (congrArg Subtype.val h), fun y => by
        obtain ⟨x, hx⟩ := (hN y.1).1 y.2
        exact ⟨x, Subtype.ext hx⟩⟩
    exact (sat_equiv g (fun x y => hmem x y) T).1 hT
  · rintro N' π' htr ⟨h1, h2, h3⟩
    have key : ∀ x, π' x = coll hwf x := by
      intro x
      induction x using hwf.induction with
      | _ x ih =>
        apply ZFSet.ext
        intro z
        rw [mem_coll]
        constructor
        · intro hz
          obtain ⟨y, rfl⟩ := (h2 z).1 (htr _ ((h2 _).2 ⟨x, rfl⟩) z hz)
          have := (h3 y x).2 hz
          exact ⟨y, this, (ih y this).symm⟩
        · rintro ⟨y, hy, rfl⟩
          rw [← ih y hy]; exact (h3 y x).1 hy
    apply ZFSet.ext
    intro z
    rw [h2, hN]
    exact exists_congr fun x => by rw [key x]

end OMA.S_mo_475734

open OMA.S_mo_475734 in
theorem OMA.solution : type_of% @OMA.S_mo_475734.main := by
  intro T
  refine ⟨⟨fun ⟨N, hN, hT⟩ => hull T hN hT, fun ⟨X, hX⟩ => ?_⟩, fun X hX => decode T hX, ?_⟩
  · obtain ⟨N, h1, h2, -⟩ := decode T hX
    exact ⟨N, h1, h2⟩
  · intro N hN hT hc
    have hext : ∀ x y : {x // x ∈ N}, (∀ z : {x // x ∈ N}, z.1 ∈ x.1 ↔ z.1 ∈ y.1) → x = y := by
      intro x y h
      apply Subtype.ext
      apply ZFSet.ext
      intro z
      exact ⟨fun hz => (h ⟨z, hN.1 _ x.2 z hz⟩).1 hz, fun hz => (h ⟨z, hN.1 _ y.2 z hz⟩).2 hz⟩
    have hre : ∀ B : Set ℕ, ∃ a : {x // x ∈ N}, ∀ z, z ∈ a.1 ↔ ∃ n ∈ B, z = num n := by
      intro B
      obtain ⟨a, ha, h⟩ := hN.2 B
      exact ⟨⟨a, ha⟩, h⟩
    obtain ⟨X, g, hX, h⟩ := code_of T (A := {x // x ∈ N}) (fun x => x.1)
      (fun x y h => Subtype.ext h) hc hext hre (fun n => ⟨⟨num n, num_mem hN n⟩, rfl⟩) hT
    refine ⟨X, fun x => (g x).1, hX, fun x y h => g.injective (Subtype.ext h), fun y => ?_, h⟩
    constructor
    · intro hy
      exact ⟨g.symm ⟨y, hy⟩, by simp⟩
    · rintro ⟨x, rfl⟩
      exact (g x).2
