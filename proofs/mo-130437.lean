import OMAStatements.S_mo_130437
open OMA.S_mo_130437

namespace MOSquare

abbrev PathRel {n : ℕ} (a b : Fin n) : Prop :=
  a = b ∨
    a.val % 2 = 1 ∧ b.val % 2 = 0 ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)

abbrev StarRel (a b : Fin 4) : Prop := a = 0 ∨ a = b

lemma path_refl {n : ℕ} (a : Fin n) : PathRel a a := Or.inl rfl

lemma path_trans {n : ℕ} {a b c : Fin n} :
    PathRel a b → PathRel b c → PathRel a c := by
  rintro (rfl | ⟨_, hb, _⟩) (rfl | ⟨hb', _, _⟩)
  · exact path_refl _
  · exact Or.inr ⟨hb', by assumption, by assumption⟩
  · exact Or.inr ⟨by assumption, hb, by assumption⟩
  · omega

lemma star_trans {a b c : Fin 4} :
    StarRel a b → StarRel b c → StarRel a c := by
  rintro (ha | rfl) h
  · exact Or.inl ha
  · exact h

lemma path_adjacent {n : ℕ} {a b : Fin n} (h : a.val + 1 = b.val) :
    PathRel a b ∨ PathRel b a := by
  by_cases ha : a.val % 2 = 1
  · exact Or.inl (Or.inr ⟨ha, by omega, Or.inl h⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr h⟩)

lemma path_no_cross {n : ℕ} {a b c d : Fin n}
    (hab : PathRel a b) (hcd : PathRel c d)
    (hac : a.val < c.val) (hdb : d.val < b.val) : False := by
  rcases hab with rfl | ⟨ha, hb, hab⟩ <;>
    rcases hcd with rfl | ⟨hc, hd, hcd⟩ <;> omega

lemma path_universal {m n : ℕ} (u : Fin (m + 1) → Fin (n + 1))
    (hu : ∀ i j, PathRel i j → PathRel (u i) (u j))
    (hfirst : (u 0).val = 0) (hlast : (u (Fin.last m)).val = n)
    (f : Fin (m + 1) → Fin (n + 1))
    (hf : ∀ i j, PathRel i j → PathRel (f i) (f j)) :
    ∃ i, f i = u i := by
  by_contra h
  have hne (i : Fin (m + 1)) : f i ≠ u i := fun hi => h ⟨i, hi⟩
  have hstep : ∀ k (hk : k < m + 1),
      (u ⟨k, hk⟩).val < (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hh := hne 0
      by_contra! hn
      apply hh
      apply Fin.ext
      change (f ⟨0, hk⟩).val = (u ⟨0, hk⟩).val
      change (u ⟨0, hk⟩).val = 0 at hfirst
      omega
    | succ k ih =>
      intro hk
      let i : Fin (m + 1) := ⟨k, by omega⟩
      let j : Fin (m + 1) := ⟨k + 1, hk⟩
      change (u j).val < (f j).val
      have hi : (u i).val < (f i).val := ih i.isLt
      by_contra! hj
      have hj' : (f j).val < (u j).val :=
        lt_of_le_of_ne hj (fun he => hne j (Fin.ext he))
      rcases path_adjacent (a := i) (b := j) rfl with hij | hji
      · exact path_no_cross (hu i j hij) (hf i j hij) hi hj'
      · exact path_no_cross (hf j i hji) (hu j i hji) hj' hi
  have hh : (u (Fin.last m)).val < (f (Fin.last m)).val :=
    hstep m (Fin.last m).isLt
  have hb := (f (Fin.last m)).isLt
  omega

def flatten (i : Fin 7) : Fin 5 :=
  ⟨if i.val ≤ 2 then i.val else if i.val ≤ 4 then 2 else i.val - 2, by
    have := i.isLt
    split <;> (try split) <;> omega⟩

def paint (i : Fin 5) : Fin 4 :=
  ⟨if i.val % 2 = 1 then 0 else i.val / 2 + 1, by
    split <;> have := i.isLt <;> omega⟩

def dodge (i : Fin 7) : Fin 4 :=
  ⟨if i.val < 3 then 3 else if i.val = 3 then 0 else 1, by
    split <;> (try split) <;> omega⟩

lemma flatten_rel : ∀ i j, PathRel i j → PathRel (flatten i) (flatten j) := by
  decide

lemma paint_rel : ∀ i j, PathRel i j → StarRel (paint i) (paint j) := by
  decide

lemma dodge_rel : ∀ i j, PathRel i j → StarRel (dodge i) (dodge j) := by
  decide

lemma dodge_ne : ∀ i, dodge i ≠ paint (flatten i) := by
  decide

lemma paint_universal (f : Fin 5 → Fin 4)
    (hf : ∀ i j, PathRel i j → StarRel (f i) (f j)) :
    ∃ i, f i = paint i := by
  by_contra h
  have h1 : f 1 ≠ 0 := fun he => h ⟨1, he⟩
  have h3 : f 3 ≠ 0 := fun he => h ⟨3, he⟩
  have h10 := (hf 1 0 (by decide)).resolve_left h1
  have h12 := (hf 1 2 (by decide)).resolve_left h1
  have h32 := (hf 3 2 (by decide)).resolve_left h3
  have h34 := (hf 3 4 (by decide)).resolve_left h3
  have hsurj : ∀ a : Fin 4, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hsurj (f 1) h1 with ha | ha | ha
  · exact h ⟨0, h10.symm.trans ha⟩
  · exact h ⟨2, h12.symm.trans ha⟩
  · exact h ⟨4, h34.symm.trans (h32.trans (h12.symm.trans ha))⟩

abbrev width : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | _ + 2 => 7

def BranchRel : (n : ℕ) → Fin (width n) → Fin (width n) → Prop
  | 0 => StarRel
  | _ + 1 => PathRel

lemma branch_refl (n : ℕ) (a : Fin (width n)) : BranchRel n a a := by
  cases n with
  | zero => exact Or.inr rfl
  | succ n => exact path_refl a

lemma branch_trans (n : ℕ) {a b c : Fin (width n)} :
    BranchRel n a b → BranchRel n b c → BranchRel n a c := by
  cases n with
  | zero => exact star_trans
  | succ n => exact path_trans

abbrev Space := Option ((n : ℕ) × Fin (width n))

abbrev point (n : ℕ) (a : Fin (width n)) : Space := some ⟨n, a⟩

inductive Below : Space → Space → Prop
  | bottom (x : Space) : Below none x
  | branch (n : ℕ) (a b : Fin (width n)) :
      BranchRel n a b → Below (point n a) (point n b)

lemma below_refl (x : Space) : Below x x := by
  rcases x with _ | ⟨n, a⟩
  · exact Below.bottom _
  · exact Below.branch n a a (branch_refl n a)

lemma below_trans {x y z : Space} (hxy : Below x y) (hyz : Below y z) :
    Below x z := by
  cases hxy with
  | bottom => exact Below.bottom _
  | branch n a b hab =>
    cases hyz with
    | branch _ _ c hbc => exact Below.branch n a c (branch_trans n hab hbc)

lemma above_point {n : ℕ} {a : Fin (width n)} {x : Space}
    (h : Below (point n a) x) : ∃ b, x = point n b := by
  cases h with
  | branch _ _ b _ => exact ⟨b, rfl⟩

lemma below_branch {n : ℕ} {a b : Fin (width n)}
    (h : Below (point n a) (point n b)) : BranchRel n a b := by
  cases h with
  | branch _ _ _ h => exact h

instance topology : TopologicalSpace Space where
  IsOpen s := ∀ ⦃x y⦄, x ∈ s → Below x y → y ∈ s
  isOpen_univ := by
    intros
    trivial
  isOpen_inter := by
    intro s t hs ht x y hxy h
    exact ⟨hs hxy.1 h, ht hxy.2 h⟩
  isOpen_sUnion := by
    intro ss hs x y hx h
    obtain ⟨s, hss, hxs⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨s, hss, hs s hss hxs h⟩

lemma continuous_iff_below (f : Space → Space) :
    @Continuous Space Space topology topology f ↔
      ∀ ⦃x y⦄, Below x y → Below (f x) (f y) := by
  constructor
  · intro hf x y hxy
    let s : Set Space := {z | Below (f x) z}
    have hs : @IsOpen Space topology s := fun _ _ h₁ h₂ => below_trans h₁ h₂
    have hp : @IsOpen Space topology (f ⁻¹' s) := hf.isOpen_preimage s hs
    exact hp (below_refl (f x)) hxy
  · intro hf
    exact ⟨fun s hs _ _ hx h => hs hx (hf h)⟩

def down : (n : ℕ) → Fin (width (n + 1)) → Fin (width n)
  | 0 => paint
  | 1 => flatten
  | _ + 2 => id

lemma down_rel (n : ℕ) (a b : Fin (width (n + 1)))
    (h : BranchRel (n + 1) a b) : BranchRel n (down n a) (down n b) := by
  rcases n with _ | _ | n
  · exact paint_rel a b h
  · exact flatten_rel a b h
  · exact h

lemma down_universal (n : ℕ) (f : Fin (width (n + 1)) → Fin (width n))
    (hf : ∀ i j, BranchRel (n + 1) i j → BranchRel n (f i) (f j)) :
    ∃ i, f i = down n i := by
  rcases n with _ | _ | n
  · exact paint_universal f hf
  · exact path_universal flatten flatten_rel rfl rfl f hf
  · exact path_universal (m := 6) (n := 6) id (fun _ _ h => h) rfl rfl f hf

def shift : Space → Space
  | none => none
  | some ⟨0, _⟩ => none
  | some ⟨n + 1, a⟩ => point n (down n a)

lemma shift_rel {x y : Space} (h : Below x y) : Below (shift x) (shift y) := by
  cases h with
  | bottom => exact Below.bottom _
  | branch n a b hab =>
    cases n with
    | zero => exact Below.bottom _
    | succ n => exact Below.branch n _ _ (down_rel n a b hab)

def dodgeAt : (n : ℕ) → Fin (width n) → Fin 4
  | 2 => dodge
  | _ => fun _ => 0

def witness : Space → Space
  | none => point 0 0
  | some ⟨n, a⟩ => point 0 (dodgeAt n a)

lemma witness_rel {x y : Space} (h : Below x y) :
    Below (witness x) (witness y) := by
  cases h with
  | bottom y =>
    rcases y with _ | ⟨n, a⟩
    · exact below_refl _
    · exact Below.branch 0 _ _ (Or.inl rfl)
  | branch n a b hab =>
    apply Below.branch 0
    rcases n with _ | _ | _ | n
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact dodge_rel a b hab
    · exact Or.inl rfl

lemma witness_ne (x : Space) : witness x ≠ shift (shift x) := by
  rcases x with _ | ⟨n, a⟩
  · simp [witness, shift]
  · rcases n with _ | _ | _ | n
    · simp [witness, shift]
    · simp [witness, shift]
    · simpa [witness, shift, dodgeAt, down] using dodge_ne a
    · simp [witness, shift]

end MOSquare

open MOSquare

theorem OMA.solution : type_of% @OMA.S_mo_130437.main := by
  classical
  refine ⟨Space, topology, shift, ⟨(continuous_iff_below shift).2 (fun _ _ h => shift_rel h), ?_⟩, ?_⟩
  · intro f hf
    have hmono := (continuous_iff_below f).1 hf
    cases he : f none with
    | none => exact ⟨none, he⟩
    | some v =>
      obtain ⟨n, a⟩ := v
      have hbranch (i : Fin (width (n + 1))) :
          ∃ b : Fin (width n), f (point (n + 1) i) = point n b := by
        have h := hmono (Below.bottom (point (n + 1) i))
        rw [he] at h
        exact above_point h
      choose g hg using hbranch
      have hgrel (i j : Fin (width (n + 1))) (h : BranchRel (n + 1) i j) :
          BranchRel n (g i) (g j) := by
        have hp := hmono (Below.branch (n + 1) i j h)
        rw [hg i, hg j] at hp
        exact below_branch hp
      obtain ⟨i, hi⟩ := down_universal n g hgrel
      exact ⟨point (n + 1) i, (hg i).trans (congrArg (point n) hi)⟩
  · intro hu
    obtain ⟨x, hx⟩ := hu.2 witness ((continuous_iff_below witness).2 (fun _ _ h => witness_rel h))
    exact witness_ne x hx
