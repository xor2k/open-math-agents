import OMAStatements.S_mo_492406

open OMA.S_mo_492406

namespace Counter

universe u
variable {R : Type u}

structure Cell (x y : R × R) where
  val : R
  same : x = y

lemma extC {x y : R × R} {m n : Cell x y} (h : m.val = n.val) : m = n := by
  cases m
  cases n
  congr

lemma he {x y z w : R × R} {m : Cell x y} {n : Cell z w}
    (h : x = z) (e : m.val = n.val) : HEq m n := by
  have k := m.same.symm.trans (h.trans n.same)
  subst z w
  exact heq_of_eq (extC e)

lemma val_eq {x y z w : R × R} {m : Cell x y} {n : Cell z w}
    (h : x = z) (e : HEq m n) : m.val = n.val := by
  have k := m.same.symm.trans (h.trans n.same)
  subst z w
  rw [eq_of_heq e]

variable [CommRing R]

variable (R) in
abbrev base : Local.{u} where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => .unit
  comp := fun _ _ => .unit
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  comp_assoc := by intros; rfl
  Two := fun _ _ => R × R
  id₂ := fun _ => 0
  comp₂ := fun x y => x + y
  id_comp₂ := by intros; apply zero_add
  comp_id₂ := by intros; apply add_zero
  assoc₂ := by intros; apply add_assoc
  Three := Cell
  id₃ := fun _ => ⟨0, rfl⟩
  vert := fun m n => ⟨m.val + n.val, m.same.trans n.same⟩
  id_vert := by intros; apply extC; exact zero_add _
  vert_id := by intros; apply extC; exact add_zero _
  assoc_vert := by intros; apply extC; exact add_assoc _ _ _
  hor := fun m n => ⟨m.val + n.val, congrArg₂ (· + ·) m.same n.same⟩
  id_hor := by intros; apply he (zero_add _); exact zero_add _
  hor_id := by intros; apply he (add_zero _); exact add_zero _
  assoc_hor := by intros; apply he (add_assoc _ _ _); exact add_assoc _ _ _
  hor_id₃ := by intros; apply extC; exact zero_add _
  hor_vert := by intros; apply extC; exact add_add_add_comm _ _ _ _

variable (R) in
abbrev whisk : Whiskering.{u} where
  toLocal := base R
  left := by intros; exact ‹_›
  right := fun _ x => x
  left₃ := by intros; exact ‹_›
  right₃ := by intros; exact ‹_›
  left_id₂ := by intros; rfl
  right_id₂ := by intros; rfl
  left_comp₂ := by intros; rfl
  right_comp₂ := by intros; rfl
  left_id₃ := by intros; rfl
  right_id₃ := by intros; rfl
  left_vert := by intros; rfl
  right_vert := by intros; rfl
  left_hor := by intros; rfl
  right_hor := by intros; rfl
  unit_left₂ := by intros; rfl
  unit_right₂ := by intros; rfl
  assoc_left₂ := by intros; rfl
  assoc_right₂ := by intros; rfl
  assoc_middle₂ := by intros; rfl
  unit_left₃ := by intros; rfl
  unit_right₃ := by intros; rfl
  assoc_left₃ := by intros; rfl
  assoc_right₃ := by intros; rfl
  assoc_middle₃ := by intros; rfl

omit [CommRing R] in
lemma transport {x y z w : R × R} (m : Cell x y) (h : x = z) (k : y = w) :
    (h ▸ k ▸ m : Cell z w).val = m.val := by
  subst z w
  rfl

abbrev det (x y : R × R) := x.1 * y.2 - x.2 * y.1

abbrev model (t : R) : Gray.{u} where
  toWhiskering := whisk R
  swap := fun x y => ⟨t * det x y, add_comm (G := R × R) x y⟩
  swap_id_left := by intros; apply he (zero_add _); simp [det]
  swap_id_right := by intros; apply he (add_zero _); simp [det]
  swap_natural := by
    intro a b c f f' g g' x x' y y' m n
    apply extC
    dsimp [whisk, base] at *
    rw [congrArg₂ det m.same n.same]
    ac_rfl
  swap_comp_left := by
    intros
    apply he rfl
    dsimp [whisk, base, Local.rebracket, det] at *
    rw [transport]
    simp
    ring
  swap_comp_right := by
    intros
    apply he (add_assoc _ _ _).symm
    dsimp [whisk, base, Local.rebracket, det] at *
    rw [transport]
    simp
    ring
  swap_prefix := by intros; rfl
  swap_suffix := by intros; rfl
  swap_middle := by intros; rfl

abbrev probe (R : Type u) [CommRing R] : StrictGray.{u} :=
  ⟨model (0 : R), by
    unfold Gray.IsStrict
    intros
    constructor
    · exact add_comm _ _
    · apply he rfl
      exact zero_mul _⟩

abbrev line (v x : R × R) := (x.1 * v.1, x.1 * v.2)

lemma line_add (v x y : R × R) : line v (x + y) = line v x + line v y := by
  simp [line, add_mul]

abbrev test (v : R × R) : Map (probe R).val (model (1 : R)) where
  obj := fun _ => PUnit.unit
  one := fun _ => PUnit.unit
  two := line v
  three := fun m => ⟨Cell.val m, congrArg (line v) (Cell.same m)⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl
  map_id₂ := by intros; change line v 0 = 0; simp [line]
  map_comp₂ := by intros; apply line_add
  map_id₃ := by intros; rfl
  map_vert := by intros; rfl
  map_hor := by intros; apply he (line_add _ _ _); rfl
  map_left := by intros; rfl
  map_right := by intros; rfl
  map_left₃ := by intros; rfl
  map_right₃ := by intros; rfl
  map_swap := by
    intros
    apply he (line_add _ _ _)
    change (0 : R) * det _ _ = 1 * det (line v _) (line v _)
    unfold det line
    dsimp
    ring

abbrev X (R : Type u) [CommRing R] := model (1 : R)

def wipe {x y : R × R} (m : Cell x y) : Cell x y := ⟨0, m.same⟩

lemma fixed {A : Gray.{u}} (F : Map A (X R)) {a b} {f g : A.Hom a b}
    {x y : A.Two f g} (m : A.Three x y) (e : x = y) (h : HEq m (A.id₃ x)) :
    wipe (F.three m) = F.three m := by
  subst y
  rw [eq_of_heq h, F.map_id₃]
  rfl

abbrev tau (P : StrictGray.{u}) (F : Map P.val (X R)) : Map P.val (X R) where
  obj := F.obj
  one := F.one
  two := F.two
  three := fun m => wipe (F.three m)
  map_id := F.map_id
  map_comp := F.map_comp
  map_id₂ := F.map_id₂
  map_comp₂ := F.map_comp₂
  map_id₃ := by intros; rfl
  map_vert := by intros; apply extC; exact (zero_add _).symm
  map_hor := by
    intro a b f g h x x' y y' m n
    apply he (F.map_comp₂ x y)
    exact (zero_add _).symm
  map_left := F.map_left
  map_right := F.map_right
  map_left₃ := by
    intro a b c f g g' x y m
    apply he (eq_of_heq (F.map_left f x))
    rfl
  map_right₃ := by
    intro a b c f f' g x y m
    apply he (eq_of_heq (F.map_right g x))
    rfl
  map_swap := by
    intro a b c f f' g g' x y
    obtain ⟨e, h⟩ := P.property x y
    rw [fixed F _ e h]
    exact F.map_swap x y

lemma natural (P Q : StrictGray.{u}) (K : Map P.val Q.val) (F : Map Q.val (X R))
    (H : Map P.val (X R)) (h : K.Composite F H) :
    K.Composite (tau Q F) (tau P H) := by
  obtain ⟨o, i, j, _⟩ := h
  refine ⟨o, i, j, ?_⟩
  intro a b f g x y m
  apply he (eq_of_heq (j x))
  rfl

abbrev act (G : Map (X R) (X R)) (x : R × R) : R × R :=
  G.two (a := .unit) (b := .unit) (f := .unit) (g := .unit) x

abbrev weight (G : Map (X R) (X R)) (x : R × R) (r : R) : R :=
  Cell.val (G.three (a := .unit) (b := .unit) (f := .unit) (g := .unit)
    (x := x) (y := x) ⟨r, rfl⟩)

lemma impossible [Nontrivial R] (G : Map (X R) (X R))
    (h : ∀ (P : StrictGray.{u}) (F : Map P.val (X R)), F.Composite G (tau P F)) :
    False := by
  have forced (v : R × R) (r : R) : v = act G v ∧ 0 = weight G v r := by
    obtain ⟨_, _, h₂, h₃⟩ := h (probe R) (test v)
    let e : R × R := (1, 0)
    have p := eq_of_heq (h₂ (a := .unit) (b := .unit) (f := .unit) (g := .unit) e)
    have q := val_eq p (h₃ (a := .unit) (b := .unit) (f := .unit) (g := .unit)
      (x := e) (y := e) ⟨r, rfl⟩)
    change line v e = act G (line v e) at p
    change 0 = weight G (line v e) r at q
    have le : line v e = v := by simp [line, e]
    rw [le] at p q
    exact ⟨p, q⟩
  let x : R × R := (1, 0)
  let y : R × R := (0, 1)
  have sw := G.map_swap (a := .unit) (b := .unit) (c := .unit)
    (f := .unit) (f' := .unit) (g := .unit) (g' := .unit) x y
  have bd : act G (x + y) = act G x + act G y := by
    rw [← (forced x 0).1, ← (forced y 0).1, ← (forced (x + y) 0).1]
  have z := val_eq bd sw
  have kill (a b : R × R) (m : Cell a b) :
      0 = Cell.val (G.three (a := .unit) (b := .unit) (f := .unit) (g := .unit)
        (x := a) (y := b) m) := by
    obtain ⟨r, rfl⟩ := m
    exact (forced a r).2
  have bad : (0 : R) = 1 * det (act G x) (act G y) := (kill _ _ _).trans z
  rw [← (forced x 0).1, ← (forced y 0).1] at bad
  simp [det, x, y] at bad

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492406.main) := by
  intro h
  obtain ⟨G, hg, _⟩ := h (X (ULift ℤ)) (X (ULift ℤ)) tau natural
  exact impossible G hg
