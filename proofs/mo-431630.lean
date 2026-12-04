import OMAStatements.S_mo_431630
open OMA.S_mo_431630
open Set TopologicalSpace

namespace OMA431630

abbrev A := Bool × ℕ
abbrev J := ℕ → A

def cons (a : A) (x : J) : J
  | 0 => a
  | n + 1 => x n

@[simp] lemma cons_zero (a : A) (x : J) : cons a x 0 = a := rfl
@[simp] lemma cons_succ (a : A) (x : J) (n : ℕ) : cons a x (n+1) = x n := rfl

def tail (x : J) : J := fun n => x (n+1)

@[simp] lemma tail_cons (a : A) (x : J) : tail (cons a x) = x := rfl

@[simp] lemma cons_tail (x : J) : cons (x 0) (tail x) = x := by
  funext n
  cases n <;> rfl

def cut (S : Set J) (a : A) : Set J := cons a ⁻¹' S

def heads (S : Set J) (b : Bool) : Set ℕ := {n | (cut S (b,n)).Nonempty}

-- At each finite prefix, only finitely many false children occur in the support.
def Good (S : Set J) : Prop :=
  ∀ w : List A, {n : ℕ | ∃ x : J, w.foldr cons (cons (false,n) x) ∈ S}.Finite

lemma good_iff (S : Set J) :
    Good S ↔ (heads S false).Finite ∧ ∀ a, Good (cut S a) := by
  constructor
  · intro h
    exact ⟨h [], fun a w => h (a :: w)⟩
  · rintro ⟨h, hs⟩ w
    cases w with
    | nil => exact h
    | cons a w => exact hs a w

lemma good_empty : Good ∅ := by
  intro w
  simp

lemma good_union {S T : Set J} (hS : Good S) (hT : Good T) : Good (S ∪ T) := by
  intro w
  apply ((hS w).union (hT w)).subset
  rintro n ⟨x, hx | hx⟩
  · exact Or.inl ⟨x,hx⟩
  · exact Or.inr ⟨x,hx⟩

lemma good_singleton (y : J) : Good {y} := by
  intro w
  apply (Set.finite_singleton (y w.length).2).subset
  rintro n ⟨x,hx⟩
  have aux (w : List A) (z : J) : (w.foldr cons z) w.length = z 0 := by
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  have he := congrFun (Set.mem_singleton_iff.mp hx) w.length
  rw [aux] at he
  exact congrArg Prod.snd he

def split := Equiv.natSumNatEquivNat

-- Merge the nonzero rows with the children of color b in row zero.
def pack (b : Bool) : ℕ × J → J
  | (0,x) => if (x 0).1 = b then cons (b,split (.inl (x 0).2)) (tail x) else x
  | (n+1,x) => cons (b,split (.inr n)) x

def unpack (b : Bool) (x : J) : ℕ × J :=
  if (x 0).1 = b then
    match split.symm (x 0).2 with
    | .inl n => (0,cons (b,n) (tail x))
    | .inr n => (n+1,tail x)
  else (0,x)

@[simp] lemma unpack_left (b : Bool) (n : ℕ) (x : J) :
    unpack b (cons (b,split (.inl n)) x) = (0,cons (b,n) x) := by
  simp [unpack]

@[simp] lemma unpack_right (b : Bool) (n : ℕ) (x : J) :
    unpack b (cons (b,split (.inr n)) x) = (n+1,x) := by
  simp [unpack]

lemma unpack_other {b c : Bool} (h : c ≠ b) (n : ℕ) (x : J) :
    unpack b (cons (c,n) x) = (0,cons (c,n) x) := by
  simp [unpack, h]

def packing (b : Bool) : ℕ × J ≃ J where
  toFun := pack b
  invFun := unpack b
  left_inv := by
    rintro ⟨_ | n,x⟩
    · by_cases h : (x 0).1 = b
      · have hx : (b,(x 0).2) = x 0 := Prod.ext h.symm rfl
        simp [pack, h, hx]
      · simp [pack, unpack, h]
    · simp [pack]
  right_inv := by
    intro x
    by_cases h : (x 0).1 = b
    · have hx : (b,(x 0).2) = x 0 := Prod.ext h.symm rfl
      rcases hs : split.symm (x 0).2 with n | n
      · have hn := congrArg split hs
        simp only [Equiv.apply_symm_apply] at hn
        simp [unpack, h, hs, pack, ← hn, hx]
      · have hn := congrArg split hs
        simp only [Equiv.apply_symm_apply] at hn
        simp [unpack, h, hs, pack, ← hn, hx]
    · simp [unpack, pack, h]

def row (S : Set (ℕ × J)) (i : ℕ) : Set J := (fun x => (i,x)) ⁻¹' S

def active (S : Set (ℕ × J)) : Set ℕ := {i | (row S i).Nonempty}

def Grid (b : Bool) (S : Set (ℕ × J)) : Prop :=
  (∀ i, Good (row S i)) ∧ (b = false → (active S).Finite)

lemma finite_split (s : Set ℕ) :
    s.Finite ↔ ((fun n => split (.inl n)) ⁻¹' s).Finite ∧
      ((fun n => split (.inr n)) ⁻¹' s).Finite := by
  constructor
  · intro h
    exact ⟨h.preimage (fun _ _ _ _ e => Sum.inl.inj (split.injective e)),
      h.preimage (fun _ _ _ _ e => Sum.inr.inj (split.injective e))⟩
  · rintro ⟨hl,hr⟩
    apply ((hl.image _).union (hr.image _)).subset
    intro n hn
    obtain ⟨a,rfl⟩ := split.surjective n
    cases a with
    | inl a => exact Or.inl ⟨a,hn,rfl⟩
    | inr a => exact Or.inr ⟨a,hn,rfl⟩

lemma finite_succ (s : Set ℕ) : s.Finite ↔ (Nat.succ ⁻¹' s).Finite := by
  constructor
  · exact fun h => h.preimage Nat.succ_injective.injOn
  · intro h
    apply ((Set.finite_singleton 0).union (h.image Nat.succ)).subset
    rintro (_ | n) hn
    · exact Or.inl rfl
    · exact Or.inr ⟨n,hn,rfl⟩

@[simp] lemma cut_unpack_left (b : Bool) (S : Set (ℕ × J)) (n : ℕ) :
    cut (unpack b ⁻¹' S) (b,split (.inl n)) = cut (row S 0) (b,n) := by
  ext x
  simp [cut,row]

@[simp] lemma cut_unpack_right (b : Bool) (S : Set (ℕ × J)) (n : ℕ) :
    cut (unpack b ⁻¹' S) (b,split (.inr n)) = row S (n+1) := by
  ext x
  simp [cut,row]

lemma cut_unpack_other {b c : Bool} (h : c ≠ b) (S : Set (ℕ × J)) (n : ℕ) :
    cut (unpack b ⁻¹' S) (c,n) = cut (row S 0) (c,n) := by
  ext x
  simp [cut,row,unpack_other h]

lemma all_cut_unpack (b : Bool) (S : Set (ℕ × J)) :
    (∀ a, Good (cut (unpack b ⁻¹' S) a)) ↔
      (∀ a, Good (cut (row S 0) a)) ∧ ∀ n, Good (row S (n+1)) := by
  constructor
  · intro h
    refine ⟨?_, fun n => by simpa using h (b,split (.inr n))⟩
    rintro ⟨c,n⟩
    by_cases hc : c = b
    · subst c
      simpa using h (b,split (.inl n))
    · simpa only [cut_unpack_other hc] using h (c,n)
  · rintro ⟨h0,hs⟩ ⟨c,n⟩
    by_cases hc : c = b
    · subst c
      obtain ⟨a,rfl⟩ := split.surjective n
      cases a with
      | inl a => simpa using h0 (b,a)
      | inr a => simpa using hs a
    · simpa only [cut_unpack_other hc] using h0 (c,n)

lemma heads_unpack_false (S : Set (ℕ × J)) :
    (heads (unpack false ⁻¹' S) false).Finite ↔
      (heads (row S 0) false).Finite ∧ (active S).Finite := by
  rw [finite_split (heads (unpack false ⁻¹' S) false), finite_succ (active S)]
  have l : (fun n => split (.inl n)) ⁻¹' heads (unpack false ⁻¹' S) false =
      heads (row S 0) false := by
    ext n
    change (cut (unpack false ⁻¹' S) (false,split (.inl n))).Nonempty ↔ _
    rw [cut_unpack_left]
    rfl
  have r : (fun n => split (.inr n)) ⁻¹' heads (unpack false ⁻¹' S) false =
      Nat.succ ⁻¹' active S := by
    ext n
    change (cut (unpack false ⁻¹' S) (false,split (.inr n))).Nonempty ↔ _
    rw [cut_unpack_right]
    rfl
  rw [l,r]

lemma grid_unpack (b : Bool) (S : Set (ℕ × J)) :
    Good (unpack b ⁻¹' S) ↔ Grid b S := by
  have hrows : (∀ i, Good (row S i)) ↔ Good (row S 0) ∧ ∀ n, Good (row S (n+1)) :=
    ⟨fun h => ⟨h 0, fun n => h (n+1)⟩, fun ⟨h0,hs⟩ i => by cases i; exacts [h0, hs _]⟩
  rw [good_iff, all_cut_unpack, Grid, hrows, good_iff (row S 0)]
  cases b
  · rw [heads_unpack_false]
    simp only [forall_const]
    tauto
  · have hh : heads (unpack true ⁻¹' S) false = heads (row S 0) false := by
      ext n
      change (cut (unpack true ⁻¹' S) (false,n)).Nonempty ↔ _
      rw [cut_unpack_other Bool.false_ne_true]
      rfl
    rw [hh]
    simp
    tauto

abbrev X := J → Bool

-- A support specifies the coordinates required to have value true.
def cyl (S : Set J) : Set X := {x | ∀ j ∈ S, x j = true}

abbrev tx : TopologicalSpace X :=
  generateFrom {s | ∃ S, Good S ∧ s = cyl S}

lemma open_cyl {S : Set J} (h : Good S) : @IsOpen X tx (cyl S) :=
  isOpen_generateFrom_of_mem ⟨S,h,rfl⟩

lemma cyl_union (S T : Set J) : cyl (S ∪ T) = cyl S ∩ cyl T := by
  ext x
  constructor
  · intro h
    exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
  · rintro ⟨hS,hT⟩ j (hj | hj)
    · exact hS j hj
    · exact hT j hj

lemma cyl_basis {s : Set X} (h : @IsOpen X tx s) :
    ∀ x ∈ s, ∃ S, Good S ∧ x ∈ cyl S ∧ cyl S ⊆ s := by
  change GenerateOpen {s | ∃ S, Good S ∧ s = cyl S} s at h
  induction h with
  | basic s h =>
    obtain ⟨S,hS,rfl⟩ := h
    exact fun x hx => ⟨S,hS,hx,Subset.rfl⟩
  | univ =>
    exact fun x _ => ⟨∅,good_empty,fun j hj => hj.elim,subset_univ _⟩
  | inter s t _ _ ihs iht =>
    rintro x ⟨hs,ht⟩
    obtain ⟨S,hS,hxS,hs⟩ := ihs x hs
    obtain ⟨T,hT,hxT,ht⟩ := iht x ht
    refine ⟨S ∪ T,good_union hS hT, ?_, ?_⟩
    · rw [cyl_union]
      exact ⟨hxS,hxT⟩
    · rw [cyl_union]
      exact fun _ hy => ⟨hs hy.1,ht hy.2⟩
  | sUnion C _ ih =>
    intro x hx
    obtain ⟨s,hs,hx⟩ := mem_sUnion.mp hx
    obtain ⟨S,hS,hx,hsub⟩ := ih s hs x hx
    exact ⟨S,hS,hx,hsub.trans (subset_sUnion_of_mem hs)⟩

lemma tx_ne_top : tx ≠ ⊤ := by
  intro h
  let j : J := fun _ => (false,0)
  have ho := open_cyl (good_singleton j)
  rw [h] at ho
  rcases (isOpen_top_iff _).1 ho with he | hu
  · have hm : (fun _ : J => true) ∈ cyl {j} := fun _ _ => rfl
    rw [he] at hm
    exact hm.elim
  · have hm : (fun _ : J => false) ∈ cyl {j} := by rw [hu]; trivial
    exact Bool.false_ne_true (hm j (mem_singleton j))

abbrev Y := ℕ → X

abbrev tp : TopologicalSpace Y := by
  letI : TopologicalSpace X := tx
  exact inferInstance

abbrev tb : TopologicalSpace Y :=
  generateFrom {s | ∃ U : ℕ → Set X,
    (∀ i, @IsOpen X tx (U i)) ∧ s = Set.pi univ U}

def gcyl (S : Set (ℕ × J)) : Set Y := {f | ∀ p ∈ S, f p.1 p.2 = true}

lemma gcyl_pi (S : Set (ℕ × J)) : gcyl S = (active S).pi (fun i => cyl (row S i)) := by
  ext f
  rw [mem_pi]
  constructor
  · intro h i _ j hj
    exact h (i,j) hj
  · intro h ⟨i,j⟩ hj
    exact h i ⟨j,hj⟩ j hj

lemma gcyl_pi_univ (S : Set (ℕ × J)) : gcyl S = univ.pi (fun i => cyl (row S i)) := by
  ext f
  rw [mem_pi]
  constructor
  · intro h i _ j hj
    exact h (i,j) hj
  · intro h ⟨i,j⟩ hj
    exact h i (mem_univ i) j hj

abbrev ty (b : Bool) : TopologicalSpace Y := if b then tb else tp

lemma open_gcyl {b : Bool} {S : Set (ℕ × J)} (h : Grid b S) :
    @IsOpen Y (ty b) (gcyl S) := by
  cases b
  · rw [gcyl_pi]
    let _ : TopologicalSpace X := tx
    exact isOpen_set_pi (h.2 rfl) (fun i _ => open_cyl (h.1 i))
  · rw [gcyl_pi_univ]
    exact isOpen_generateFrom_of_mem ⟨_,fun i => open_cyl (h.1 i),rfl⟩

def rearrange (b : Bool) : Y ≃ X :=
  (Equiv.curry ℕ J Bool).symm.trans (Equiv.arrowCongr (packing b) (Equiv.refl Bool))

lemma rearrange_apply (b : Bool) (f : Y) (j : J) :
    rearrange b f j = f (unpack b j).1 (unpack b j).2 := rfl

lemma rearrange_symm_apply (b : Bool) (f : X) (i : ℕ) (j : J) :
    (rearrange b).symm f i j = f (pack b (i,j)) := rfl

lemma rearrange_preimage (b : Bool) (S : Set J) :
    rearrange b ⁻¹' cyl S = gcyl (pack b ⁻¹' S) := by
  ext f
  constructor
  · intro h p hp
    have hh := h (pack b p) hp
    have he := (packing b).left_inv p
    change unpack b (pack b p) = p at he
    simpa only [rearrange_apply, he] using hh
  · intro h j hj
    have he := (packing b).right_inv j
    change pack b (unpack b j) = j at he
    exact h (unpack b j) (show pack b (unpack b j) ∈ S by rw [he]; exact hj)

lemma rearrange_symm_preimage (b : Bool) (S : Set (ℕ × J)) :
    (rearrange b).symm ⁻¹' gcyl S = cyl (unpack b ⁻¹' S) := by
  ext f
  constructor
  · intro h j hj
    have hh := h (unpack b j) hj
    have he := (packing b).right_inv j
    change pack b (unpack b j) = j at he
    simpa only [rearrange_symm_apply, Prod.mk.eta, he] using hh
  · intro h p hp
    change f (pack b (p.1,p.2)) = true
    have he := (packing b).left_inv p
    change unpack b (pack b p) = p at he
    exact h (pack b p) (show unpack b (pack b p) ∈ S by rw [he]; exact hp)

lemma open_rearrange_symm_gcyl {b : Bool} {S : Set (ℕ × J)} (h : Grid b S) :
    @IsOpen X tx ((rearrange b).symm ⁻¹' gcyl S) := by
  rw [rearrange_symm_preimage]
  exact open_cyl ((grid_unpack b S).2 h)

lemma rearrange_continuous (b : Bool) : @Continuous Y X (ty b) tx (rearrange b) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨S,hS,rfl⟩
  rw [rearrange_preimage]
  apply open_gcyl
  apply (grid_unpack b _).1
  have he : unpack b ⁻¹' (pack b ⁻¹' S) = S := by
    ext x
    change pack b (unpack b x) ∈ S ↔ x ∈ S
    exact Iff.of_eq (congrArg (fun y => y ∈ S) ((packing b).right_inv x))
  rw [he]
  exact hS

lemma rearrange_symm_continuous_prod :
    @Continuous X Y tx tp (rearrange false).symm := by
  classical
  let _ : TopologicalSpace X := tx
  apply continuous_pi
  intro i
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨S,hS,rfl⟩
  let R : Set (ℕ × J) := {p | p.1 = i ∧ p.2 ∈ S}
  have hr (k : ℕ) : row R k = if k = i then S else ∅ := by
    ext j
    by_cases h : k = i <;> simp [R,row,h]
  have hg : Grid false R := by
    refine ⟨fun k => ?_, fun _ => ?_⟩
    · rw [hr]
      split
      · exact hS
      · exact good_empty
    · apply (finite_singleton i).subset
      rintro k ⟨j,hj⟩
      exact hj.1
  have he : (fun f => (rearrange false).symm f i) ⁻¹' cyl S =
      (rearrange false).symm ⁻¹' gcyl R := by
    ext f
    constructor
    · rintro h ⟨k,j⟩ ⟨hk,hj⟩
      change k = i at hk
      subst k
      exact h j hj
    · intro h j hj
      exact h (i,j) ⟨rfl,hj⟩
  rw [he]
  exact open_rearrange_symm_gcyl hg

lemma rearrange_symm_continuous_box :
    @Continuous X Y tx tb (rearrange true).symm := by
  classical
  let _ : TopologicalSpace X := tx
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U,hU,rfl⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro f hf
  have hh (i : ℕ) := cyl_basis (hU i) ((rearrange true).symm f i)
    ((mem_pi.mp hf) i (mem_univ i))
  choose V hV hvf hVU using hh
  let R : Set (ℕ × J) := {p | p.2 ∈ V p.1}
  have hg : Grid true R := ⟨hV, fun h => nomatch h⟩
  refine ⟨(rearrange true).symm ⁻¹' gcyl R, ?_, open_rearrange_symm_gcyl hg, ?_⟩
  · intro g hg
    apply mem_pi.mpr
    intro i _
    apply hVU i
    intro j hj
    exact hg (i,j) hj
  · intro p hp
    exact hvf p.1 p.2 hp

def homeo (b : Bool) : @Homeomorph Y X (ty b) tx :=
  @Homeomorph.mk Y X (ty b) tx (rearrange b) (rearrange_continuous b) (by
    cases b
    · exact rearrange_symm_continuous_prod
    · exact rearrange_symm_continuous_box)

end OMA431630

open OMA431630

theorem OMA.solution : type_of% @OMA.S_mo_431630.main := by
  refine ⟨OMA431630.X, ℕ, OMA431630.tx, inferInstance, OMA431630.tx_ne_top, ?_⟩
  exact ⟨@Homeomorph.trans Y X Y (ty false) tx (ty true) (homeo false)
    (@Homeomorph.symm Y X (ty true) tx (homeo true))⟩
