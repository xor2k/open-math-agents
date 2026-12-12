import OMAStatements.S_mo_426847
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel

open OMA.S_mo_426847

namespace OMA.Mo426847

private theorem nerve_ff {A : Type} (g : GroupData A) (n i j : Nat)
    (t : NerveTuple A (n + 2)) (hij : i ≤ j) (hj : j ≤ n + 1) :
    nerveFace g n i (nerveFace g (n + 1) (j + 1) t) =
      nerveFace g n j (nerveFace g (n + 1) i t) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨a, b, t⟩
    rcases i with _ | _ | i
    · cases j <;> rfl
    · rcases j with _ | _ | j
      · omega
      · rcases t with ⟨c, t⟩
        simp [nerveFace, g.mul_assoc]; rfl
      · rcases t with ⟨c, t⟩
        rfl
    · rcases j with _ | _ | j
      · omega
      · omega
      · exact congrArg (fun z : NerveTuple A n => (a, z))
          (ih (i + 1) (j + 1) (b, t) (by omega) (by omega))

private theorem nerve_dd {A : Type} (g : GroupData A) (n i j : Nat)
    (t : NerveTuple A n) (hij : i ≤ j) (hj : j ≤ n) :
    nerveDeg g (n + 1) (j + 1) (nerveDeg g n i t) =
      nerveDeg g (n + 1) i (nerveDeg g n j t) := by
  induction n generalizing i j with
  | zero =>
    have : j = 0 := by omega
    have : i = 0 := by omega
    subst i
    subst j
    rfl
  | succ n ih =>
    rcases t with ⟨a, t⟩
    cases i with
    | zero => rfl
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [nerveDeg]
        rw [ih i j t (by omega) (by omega)]

private theorem nerve_fdlt {A : Type} (g : GroupData A) (n i j : Nat)
    (t : NerveTuple A (n + 1)) (hij : i < j) (hj : j ≤ n + 1) :
    nerveFace g (n + 1) i (nerveDeg g (n + 1) j t) =
      nerveDeg g n (j - 1) (nerveFace g n i t) := by
  induction n generalizing i j with
  | zero =>
    have : j = 1 := by omega
    have : i = 0 := by omega
    subst i
    subst j
    rfl
  | succ n ih =>
    rcases t with ⟨a, b, t⟩
    cases j with
    | zero => omega
    | succ j =>
      rcases i with _ | _ | i
      · rfl
      · cases j with
        | zero => omega
        | succ j => rfl
      · cases j with
        | zero => omega
        | succ j =>
          exact congrArg (fun z : NerveTuple A (n + 1) => (a, z))
            (ih (i + 1) (j + 1) (b, t) (by omega) (by omega))

private theorem nerve_fdeq {A : Type} (g : GroupData A) (n j : Nat)
    (t : NerveTuple A n) (hj : j ≤ n) :
    nerveFace g n j (nerveDeg g n j t) = t := by
  induction n generalizing j with
  | zero => cases t; rfl
  | succ n ih =>
    rcases t with ⟨a, t⟩
    rcases j with _ | _ | j
    · rfl
    · cases n with
      | zero => cases t; simp [nerveFace, nerveDeg, g.mul_one]; rfl
      | succ n => simp [nerveFace, nerveDeg, g.mul_one]; rfl
    · simp only [nerveDeg, nerveFace]
      rw [ih (j + 1) t (by omega)]

private theorem nerve_fdsucc {A : Type} (g : GroupData A) (n j : Nat)
    (t : NerveTuple A n) (hj : j ≤ n) :
    nerveFace g n (j + 1) (nerveDeg g n j t) = t := by
  induction n generalizing j with
  | zero => cases t; rfl
  | succ n ih =>
    rcases t with ⟨a, t⟩
    cases j with
    | zero => simp [nerveFace, nerveDeg, g.one_mul]; rfl
    | succ j =>
      simp only [nerveFace, nerveDeg]
      rw [ih j t (by omega)]

private theorem nerve_fdgt {A : Type} (g : GroupData A) (n i j : Nat)
    (t : NerveTuple A (n + 1)) (hij : j + 1 < i) (hi : i ≤ n + 2) :
    nerveFace g (n + 1) i (nerveDeg g (n + 1) j t) =
      nerveDeg g n j (nerveFace g n (i - 1) t) := by
  induction n generalizing i j with
  | zero =>
    have : j = 0 := by omega
    have : i = 2 := by omega
    subst i
    subst j
    rfl
  | succ n ih =>
    rcases t with ⟨a, t⟩
    rcases i with _ | _ | i
    · omega
    · omega
    · cases j with
      | zero => rfl
      | succ j =>
        cases i with
        | zero => omega
        | succ i =>
          exact congrArg (fun z : NerveTuple A (n + 1) => (a, z))
            (ih (i + 2) j t (by omega) (by omega))

private def nerve {A : Type} (g : GroupData A) : SimplicialSetOn (NerveTuple A) where
  face := nerveFace g
  deg := nerveDeg g
  face_face := nerve_ff g
  deg_deg := nerve_dd g
  face_deg_lt := nerve_fdlt g
  face_deg_eq := nerve_fdeq g
  face_deg_succ := nerve_fdsucc g
  face_deg_gt := nerve_fdgt g

private theorem deltaFaceVal (n i : Nat) (t : Delta1Simplex (n + 1)) :
    (delta1Face n i t).val = if i < t.val then t.val - 1 else min t.val (n + 1) := by
  by_cases h : i < t.val <;> simp [delta1Face, h]

private theorem deltaDegVal (n j : Nat) (t : Delta1Simplex n) :
    (delta1Deg n j t).val = if j < t.val then t.val + 1 else t.val := by
  by_cases h : j < t.val <;> simp [delta1Deg, h]

private def delta : SimplicialSetOn Delta1Simplex where
  face := delta1Face
  deg := delta1Deg
  face_face := by
    intro n i j t hij hj
    have := t.2
    apply Subtype.ext
    simp only [deltaFaceVal]
    split_ifs <;> omega
  deg_deg := by
    intro n i j t hij hj
    have := t.2
    apply Subtype.ext
    simp only [deltaDegVal]
    split_ifs <;> omega
  face_deg_lt := by
    intro n i j t hij hj
    have := t.2
    apply Subtype.ext
    simp only [deltaFaceVal, deltaDegVal]
    split_ifs <;> omega
  face_deg_eq := by
    intro n j t hj
    have := t.2
    apply Subtype.ext
    simp only [deltaFaceVal, deltaDegVal]
    split_ifs <;> omega
  face_deg_succ := by
    intro n j t hj
    have := t.2
    apply Subtype.ext
    simp only [deltaFaceVal, deltaDegVal]
    split_ifs <;> omega
  face_deg_gt := by
    intro n i j t hij hi
    have := t.2
    apply Subtype.ext
    simp only [deltaFaceVal, deltaDegVal]
    split_ifs <;> omega

private def cyl {X : Nat → Type} (s : SimplicialSetOn X) :
    SimplicialSetOn (CylCarrier X) where
  face n i t := (s.face n i t.1, delta.face n i t.2)
  deg n j t := (s.deg n j t.1, delta.deg n j t.2)
  face_face n i j t h k := Prod.ext (s.face_face n i j t.1 h k) (delta.face_face n i j t.2 h k)
  deg_deg n i j t h k := Prod.ext (s.deg_deg n i j t.1 h k) (delta.deg_deg n i j t.2 h k)
  face_deg_lt n i j t h k :=
    Prod.ext (s.face_deg_lt n i j t.1 h k) (delta.face_deg_lt n i j t.2 h k)
  face_deg_eq n j t h := Prod.ext (s.face_deg_eq n j t.1 h) (delta.face_deg_eq n j t.2 h)
  face_deg_succ n j t h := Prod.ext (s.face_deg_succ n j t.1 h) (delta.face_deg_succ n j t.2 h)
  face_deg_gt n i j t h k :=
    Prod.ext (s.face_deg_gt n i j t.1 h k) (delta.face_deg_gt n i j t.2 h k)

private def firstEdge {X : Nat → Type} (s : SimplicialSetOn X) :
    (n : Nat) → X (n + 1) → X 1
  | 0, t => t
  | n + 1, t => firstEdge s n (s.face (n + 1) (n + 2) t)

private def firstTriangle {X : Nat → Type} (s : SimplicialSetOn X) :
    (n : Nat) → X (n + 2) → X 2
  | 0, t => t
  | n + 1, t => firstTriangle s n (s.face (n + 2) (n + 3) t)

private theorem edge_face_small {X : Nat → Type} (s : SimplicialSetOn X)
    (n i : Nat) (t : X (n + 2)) (hi : i ≤ 2) :
    firstEdge s n (s.face (n + 1) i t) = s.face 1 i (firstTriangle s n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstEdge, firstTriangle, ← s.face_face (n + 1) i (n + 2) t (by omega) (by omega)]
    exact ih _

private theorem edge_face_large {X : Nat → Type} (s : SimplicialSetOn X)
    (n i : Nat) (t : X (n + 2)) (lo : 2 ≤ i) (hi : i ≤ n + 2) :
    firstEdge s n (s.face (n + 1) i t) = firstEdge s (n + 1) t := by
  induction n generalizing i with
  | zero =>
    have : i = 2 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases h : i = n + 3
    · subst i; rfl
    · rw [firstEdge.eq_2, firstEdge.eq_2,
        ← s.face_face (n + 1) i (n + 2) t (by omega) (by omega)]
      exact ih i _ lo (by omega)

private def firstVertex {X : Nat → Type} (s : SimplicialSetOn X) :
    (n : Nat) → X n → X 0
  | 0, t => t
  | n + 1, t => firstVertex s n (s.face n (n + 1) t)

private theorem edge_deg_zero {X : Nat → Type} (s : SimplicialSetOn X)
    (n : Nat) (t : X n) :
    firstEdge s n (s.deg n 0 t) = s.deg 0 0 (firstVertex s n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstEdge, firstVertex, s.face_deg_gt n (n + 2) 0 t (by omega) (by omega)]
    exact ih _

private theorem edge_deg_pos {X : Nat → Type} (s : SimplicialSetOn X)
    (n j : Nat) (t : X (n + 1)) (lo : 0 < j) (hi : j ≤ n + 1) :
    firstEdge s (n + 1) (s.deg (n + 1) j t) = firstEdge s n t := by
  induction n generalizing j with
  | zero =>
    have : j = 1 := by omega
    subst j
    change s.face 1 2 (s.deg 1 1 t) = t
    exact s.face_deg_succ 1 1 t (by omega)
  | succ n ih =>
    rw [firstEdge.eq_2]
    by_cases h : j = n + 2
    · subst j
      rw [s.face_deg_succ (n + 2) (n + 2) t (by omega)]
    · rw [firstEdge.eq_2, s.face_deg_gt (n + 1) (n + 3) j t (by omega) (by omega)]
      exact ih j _ lo (by omega)

private def tupleOf {X : Nat → Type} {A : Type} (s : SimplicialSetOn X)
    (l : X 1 → A) : (n : Nat) → X n → NerveTuple A n
  | 0, _ => ()
  | n + 1, t => (l (firstEdge s n t), tupleOf s l n (s.face n 0 t))

private theorem tuple_face {X : Nat → Type} {A : Type} (s : SimplicialSetOn X)
    (g : GroupData A) (l : X 1 → A)
    (ht : ∀ t : X 2, l (s.face 1 1 t) = g.mul (l (s.face 1 2 t)) (l (s.face 1 0 t)))
    (n i : Nat) (hi : i ≤ n + 1) (t : X (n + 1)) :
    tupleOf s l n (s.face n i t) = nerveFace g n i (tupleOf s l (n + 1) t) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rcases i with _ | _ | i
    · rfl
    · apply Prod.ext
      · change l (firstEdge s n (s.face (n + 1) 1 t)) =
          g.mul (l (firstEdge s (n + 1) t)) (l (firstEdge s n (s.face (n + 1) 0 t)))
        rw [← edge_face_large s n 2 t (by omega) (by omega),
          edge_face_small s n 1 t (by omega), edge_face_small s n 2 t (by omega),
          edge_face_small s n 0 t (by omega)]
        exact ht _
      · change tupleOf s l n (s.face n 0 (s.face (n + 1) 1 t)) =
          tupleOf s l n (s.face n 0 (s.face (n + 1) 0 t))
        rw [s.face_face n 0 0 t (by omega) (by omega)]
    · apply Prod.ext
      · exact congrArg l (edge_face_large s n (i + 2) t (by omega) hi)
      · change tupleOf s l n (s.face n 0 (s.face (n + 1) (i + 2) t)) =
          nerveFace g n (i + 1) (tupleOf s l (n + 1) (s.face (n + 1) 0 t))
        rw [s.face_face n 0 (i + 1) t (by omega) (by omega)]
        exact ih (i + 1) (by omega) _

private theorem tuple_deg {X : Nat → Type} {A : Type} (s : SimplicialSetOn X)
    (g : GroupData A) (l : X 1 → A) (hl : ∀ v, l (s.deg 0 0 v) = g.one)
    (n j : Nat) (hj : j ≤ n) (t : X n) :
    tupleOf s l (n + 1) (s.deg n j t) = nerveDeg g n j (tupleOf s l n t) := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact Prod.ext (hl t) rfl
  | succ n ih =>
    cases j with
    | zero =>
      apply Prod.ext
      · change l (firstEdge s (n + 1) (s.deg (n + 1) 0 t)) = g.one
        rw [edge_deg_zero, hl]
      · change tupleOf s l (n + 1) (s.face (n + 1) 0 (s.deg (n + 1) 0 t)) = tupleOf s l (n + 1) t
        rw [s.face_deg_eq (n + 1) 0 t (by omega)]
    | succ j =>
      apply Prod.ext
      · exact congrArg l (edge_deg_pos s n (j + 1) t (by omega) hj)
      · change tupleOf s l (n + 1) (s.face (n + 1) 0 (s.deg (n + 1) (j + 1) t)) =
          nerveDeg g n j (tupleOf s l n (s.face n 0 t))
        rw [s.face_deg_lt n 0 (j + 1) t (by omega) hj]
        exact ih j (by omega) _

private def tupleMap {A B : Type} (f : A → B) :
    (n : Nat) → NerveTuple A n → NerveTuple B n
  | 0, _ => ()
  | n + 1, (a, t) => (f a, tupleMap f n t)

private theorem map_face {A B : Type} (g : GroupData A) (g' : GroupData B)
    (f : A → B) (hf : ∀ a b, f (g.mul a b) = g'.mul (f a) (f b))
    (n i : Nat) (t : NerveTuple A (n + 1)) :
    tupleMap f n (nerveFace g n i t) = nerveFace g' n i (tupleMap f (n + 1) t) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨a, b, t⟩
    rcases i with _ | _ | i
    · rfl
    · exact Prod.ext (hf a b) rfl
    · exact congrArg (fun z : NerveTuple B n => (f a, z)) (ih (i + 1) (b, t))

private theorem map_deg {A B : Type} (g : GroupData A) (g' : GroupData B)
    (f : A → B) (hf : f g.one = g'.one) (n i : Nat) (t : NerveTuple A n) :
    tupleMap f (n + 1) (nerveDeg g n i t) = nerveDeg g' n i (tupleMap f n t) := by
  induction n generalizing i with
  | zero => exact Prod.ext hf rfl
  | succ n ih =>
    rcases t with ⟨a, t⟩
    cases i with
    | zero => exact Prod.ext hf rfl
    | succ i => exact congrArg (fun z : NerveTuple B (n + 1) => (f a, z)) (ih i t)

private def nerveMap {A B : Type} (g : GroupData A) (g' : GroupData B)
    (f : A → B) (h1 : f g.one = g'.one)
    (hm : ∀ a b, f (g.mul a b) = g'.mul (f a) (f b)) :
    SimplicialMap (nerve g) (nerve g') where
  app := tupleMap f
  comm_face n i _ := map_face g g' f hm n i
  comm_deg n i _ := map_deg g g' f h1 n i

private theorem tuple_proj {Pi G : Type} (n : Nat) (t : NerveTuple (G × Pi) n) :
    tupleMap Prod.snd n t = borelProjApp n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨a, t⟩
    exact congrArg (fun z : NerveTuple Pi n => (a.2, z)) (ih t)

private def additiveAsGroup {G : Type} (g : AbGroupData G) : GroupData G :=
  ⟨g.zero, g.add, g.neg, g.add_assoc, g.zero_add, g.add_zero, g.neg_add, g.add_neg⟩

private def identityMap {X : Nat → Type} (s : SimplicialSetOn X) : SimplicialMap s s :=
  ⟨fun _ t => t, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private def compMap {X Y Z : Nat → Type}
    {sX : SimplicialSetOn X} {sY : SimplicialSetOn Y} {sZ : SimplicialSetOn Z}
    (f : SimplicialMap sX sY) (g : SimplicialMap sY sZ) : SimplicialMap sX sZ where
  app n x := g.app n (f.app n x)
  comm_face n i hi x := by rw [f.comm_face n i hi, g.comm_face n i hi]
  comm_deg n j hj x := by rw [f.comm_deg n j hj, g.comm_deg n j hj]

private def cylFst {X : Nat → Type} (s : SimplicialSetOn X) : SimplicialMap (cyl s) s :=
  ⟨fun _ t => t.1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private def intoNerve {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    (g : GroupData A) {S : SimplicialSetOn (NerveTuple A)}
    (hf : ∀ n i, i ≤ n + 1 → ∀ t, S.face n i t = nerveFace g n i t)
    (hd : ∀ n i, i ≤ n → ∀ t, S.deg n i t = nerveDeg g n i t)
    (f : SimplicialMap s S) : SimplicialMap s (nerve g) where
  app := f.app
  comm_face n i hi t := (f.comm_face n i hi t).trans (hf n i hi _)
  comm_deg n j hj t := (f.comm_deg n j hj t).trans (hd n j hj _)

private def fromNerve {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    (g : GroupData A) {S : SimplicialSetOn (NerveTuple A)}
    (hf : ∀ n i, i ≤ n + 1 → ∀ t, S.face n i t = nerveFace g n i t)
    (hd : ∀ n i, i ≤ n → ∀ t, S.deg n i t = nerveDeg g n i t)
    (f : SimplicialMap s (nerve g)) : SimplicialMap s S where
  app := f.app
  comm_face n i hi t := (f.comm_face n i hi t).trans (hf n i hi _).symm
  comm_deg n j hj t := (f.comm_deg n j hj t).trans (hd n j hj _).symm

private def fromEdges {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    (g : GroupData A) (l : X 1 → A) (hl : ∀ v, l (s.deg 0 0 v) = g.one)
    (ht : ∀ t : X 2, l (s.face 1 1 t) = g.mul (l (s.face 1 2 t)) (l (s.face 1 0 t))) :
    SimplicialMap s (nerve g) :=
  ⟨tupleOf s l, tuple_face s g l ht, tuple_deg s g l hl⟩

private def edgeLabel {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {S : SimplicialSetOn (NerveTuple A)} (f : SimplicialMap s S) (e : X 1) : A :=
  (f.app 1 e).1

private theorem label_deg {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f : SimplicialMap s (nerve g)) (v : X 0) :
    edgeLabel f (s.deg 0 0 v) = g.one :=
  congrArg Prod.fst (f.comm_deg 0 0 (by omega) v)

private theorem label_face {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f : SimplicialMap s (nerve g)) (t : X 2) :
    edgeLabel f (s.face 1 1 t) = g.mul (edgeLabel f (s.face 1 2 t)) (edgeLabel f (s.face 1 0 t)) := by
  unfold edgeLabel
  rw [f.comm_face 1 1 (by omega), f.comm_face 1 2 (by omega), f.comm_face 1 0 (by omega)]
  rfl

private theorem label_head {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f : SimplicialMap s (nerve g)) (n : Nat) (t : X (n + 1)) :
    edgeLabel f (firstEdge s n t) = (f.app (n + 1) t).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstEdge, ih, f.comm_face (n + 1) (n + 2) (by omega)]
    rfl

private theorem maps_agree {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f f' : SimplicialMap s (nerve g))
    (h : ∀ e, edgeLabel f e = edgeLabel f' e) (n : Nat) (t : X n) :
    f.app n t = f'.app n t := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    apply Prod.ext
    · rw [← label_head f, ← label_head f']
      exact h _
    · have he := ih (s.face n 0 t)
      rw [f.comm_face n 0 (by omega), f'.comm_face n 0 (by omega)] at he
      cases n with
      | zero => exact Subsingleton.elim (α := Unit) _ _
      | succ n => exact he

section Pullback

variable {X : Nat → Type} {Pi G : Type} {sX : SimplicialSetOn X}
  {BPi : SimplicialSetOn (NerveTuple Pi)} {LPi : SimplicialSetOn (NerveTuple (G × Pi))}
  (u : SimplicialMap sX BPi) (p : SimplicialMap LPi BPi)
  (hp : ∀ n t, p.app n t = borelProjApp n t)

private abbrev PB := PullbackCarrier X Pi G sX BPi u borelProjApp

private def pbFace (n i : Nat) (t : PB (G := G) u (n + 1)) : PB (G := G) u n :=
  ⟨(sX.face n (min i (n + 1)) t.1.1, LPi.face n (min i (n + 1)) t.1.2), by
    have ht := t.2
    rw [← hp] at ht
    rw [u.comm_face n _ (Nat.min_le_right ..), ← hp, p.comm_face n _ (Nat.min_le_right ..), ht]⟩

private def pbDeg (n j : Nat) (t : PB (G := G) u n) : PB (G := G) u (n + 1) :=
  ⟨(sX.deg n (min j n) t.1.1, LPi.deg n (min j n) t.1.2), by
    have ht := t.2
    rw [← hp] at ht
    rw [u.comm_deg n _ (Nat.min_le_right ..), ← hp, p.comm_deg n _ (Nat.min_le_right ..), ht]⟩

private theorem pbFace_val (n i : Nat) (hi : i ≤ n + 1) (t : PB (G := G) u (n + 1)) :
    (pbFace u p hp n i t).val = (sX.face n i t.1.1, LPi.face n i t.1.2) := by
  simp [pbFace, Nat.min_eq_left hi]

private theorem pbDeg_val (n j : Nat) (hj : j ≤ n) (t : PB (G := G) u n) :
    (pbDeg u p hp n j t).val = (sX.deg n j t.1.1, LPi.deg n j t.1.2) := by
  simp [pbDeg, Nat.min_eq_left hj]

private def pullback : SimplicialSetOn (PB (G := G) u) where
  face := pbFace u p hp
  deg := pbDeg u p hp
  face_face n i j t h k := by
    apply Subtype.ext
    simp only [pbFace_val _ _ _ _ _ (by omega : i ≤ n + 1),
      pbFace_val _ _ _ _ _ (by omega : j + 1 ≤ n + 1 + 1),
      pbFace_val _ _ _ _ _ k, pbFace_val _ _ _ _ _ (by omega : i ≤ n + 1 + 1)]
    exact Prod.ext (sX.face_face n i j t.1.1 h k) (LPi.face_face n i j t.1.2 h k)
  deg_deg n i j t h k := by
    apply Subtype.ext
    simp only [pbDeg_val _ _ _ _ _ (by omega : j + 1 ≤ n + 1),
      pbDeg_val _ _ _ _ _ (by omega : i ≤ n),
      pbDeg_val _ _ _ _ _ (by omega : i ≤ n + 1), pbDeg_val _ _ _ _ _ k]
    exact Prod.ext (sX.deg_deg n i j t.1.1 h k) (LPi.deg_deg n i j t.1.2 h k)
  face_deg_lt n i j t h k := by
    apply Subtype.ext
    simp only [pbFace_val _ _ _ _ _ (by omega : i ≤ n + 1 + 1), pbDeg_val _ _ _ _ _ k,
      pbDeg_val _ _ _ _ _ (by omega : j - 1 ≤ n), pbFace_val _ _ _ _ _ (by omega : i ≤ n + 1)]
    exact Prod.ext (sX.face_deg_lt n i j t.1.1 h k) (LPi.face_deg_lt n i j t.1.2 h k)
  face_deg_eq n j t h := by
    apply Subtype.ext
    simp only [pbFace_val _ _ _ _ _ (by omega : j ≤ n + 1), pbDeg_val _ _ _ _ _ h]
    exact Prod.ext (sX.face_deg_eq n j t.1.1 h) (LPi.face_deg_eq n j t.1.2 h)
  face_deg_succ n j t h := by
    apply Subtype.ext
    simp only [pbFace_val _ _ _ _ _ (by omega : j + 1 ≤ n + 1), pbDeg_val _ _ _ _ _ h]
    exact Prod.ext (sX.face_deg_succ n j t.1.1 h) (LPi.face_deg_succ n j t.1.2 h)
  face_deg_gt n i j t h k := by
    apply Subtype.ext
    simp only [pbFace_val _ _ _ _ _ (by omega : i ≤ n + 1 + 1),
      pbDeg_val _ _ _ _ _ (by omega : j ≤ n + 1),
      pbDeg_val _ _ _ _ _ (by omega : j ≤ n), pbFace_val _ _ _ _ _ (by omega : i - 1 ≤ n + 1)]
    exact Prod.ext (sX.face_deg_gt n i j t.1.1 h k) (LPi.face_deg_gt n i j t.1.2 h k)

private def pbFst : SimplicialMap (pullback u p hp) sX where
  app _ t := t.1.1
  comm_face n i h t := congrArg Prod.fst (pbFace_val u p hp n i h t)
  comm_deg n j h t := congrArg Prod.fst (pbDeg_val u p hp n j h t)

private def pbSnd : SimplicialMap (pullback u p hp) LPi where
  app _ t := t.1.2
  comm_face n i h t := congrArg Prod.snd (pbFace_val u p hp n i h t)
  comm_deg n j h t := congrArg Prod.snd (pbDeg_val u p hp n j h t)

private def pbLift {Y : Nat → Type} {sY : SimplicialSetOn Y}
    (f : SimplicialMap sY sX) (g : SimplicialMap sY LPi)
    (h : ∀ n t, p.app n (g.app n t) = u.app n (f.app n t)) :
    SimplicialMap sY (pullback u p hp) where
  app n t := ⟨(f.app n t, g.app n t), (h n t).symm.trans (hp n _)⟩
  comm_face n i hi t := by
    apply Subtype.ext
    exact (Prod.ext (f.comm_face n i hi t) (g.comm_face n i hi t)).trans
      (pbFace_val u p hp n i hi _).symm
  comm_deg n j hj t := by
    apply Subtype.ext
    exact (Prod.ext (f.comm_deg n j hj t) (g.comm_deg n j hj t)).trans
      (pbDeg_val u p hp n j hj _).symm

end Pullback

private def crossEdge {X : Nat → Type} (e : X 1) : CylCarrier X 1 :=
  (e, ⟨1, by omega⟩)

private def crossLabel {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f f' : SimplicialMap s (nerve g))
    (b : X 0 → A) (e : CylCarrier X 1) : A :=
  if e.2.val = 0 then edgeLabel f' e.1
  else if e.2.val = 1 then g.mul (edgeLabel f e.1) (b (s.face 0 0 e.1))
  else edgeLabel f e.1

private theorem cross_norm {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f f' : SimplicialMap s (nerve g))
    (b : X 0 → A) (v : CylCarrier X 0) :
    crossLabel f f' b ((cyl s).deg 0 0 v) = g.one := by
  rcases v with ⟨v, k, hk⟩
  have hc : k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl
  · exact label_deg f' v
  · exact label_deg f v

private theorem cross_cocycle {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f f' : SimplicialMap s (nerve g)) (b : X 0 → A)
    (hb : ∀ e, g.mul (edgeLabel f e) (b (s.face 0 0 e)) =
      g.mul (b (s.face 0 1 e)) (edgeLabel f' e))
    (t : CylCarrier X 2) :
    crossLabel f f' b ((cyl s).face 1 1 t) =
      g.mul (crossLabel f f' b ((cyl s).face 1 2 t)) (crossLabel f f' b ((cyl s).face 1 0 t)) := by
  rcases t with ⟨t, k, hk⟩
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact label_face f' t
  · change g.mul (edgeLabel f (s.face 1 1 t)) (b (s.face 0 0 (s.face 1 1 t))) =
      g.mul (g.mul (edgeLabel f (s.face 1 2 t)) (b (s.face 0 0 (s.face 1 2 t))))
        (edgeLabel f' (s.face 1 0 t))
    rw [label_face f, s.face_face 0 0 0 t (by omega) (by omega),
      s.face_face 0 0 1 t (by omega) (by omega), g.mul_assoc, g.mul_assoc, hb]
  · change g.mul (edgeLabel f (s.face 1 1 t)) (b (s.face 0 0 (s.face 1 1 t))) =
      g.mul (edgeLabel f (s.face 1 2 t))
        (g.mul (edgeLabel f (s.face 1 0 t)) (b (s.face 0 0 (s.face 1 0 t))))
    rw [label_face f, s.face_face 0 0 0 t (by omega) (by omega), g.mul_assoc]
  · exact label_face f t

private def inclZero {X : Nat → Type} (s : SimplicialSetOn X) : SimplicialMap s (cyl s) where
  app := cylIncl0
  comm_face n i hi t := by
    refine Prod.ext rfl (Subtype.ext ?_)
    let k : Delta1Simplex (n + 1) := ⟨n + 2, by omega⟩
    change n + 1 = (delta1Face n i k).val
    rw [deltaFaceVal, if_pos (show i < k.val from by dsimp [k]; omega)]
    rfl
  comm_deg n j hj t := by
    refine Prod.ext rfl (Subtype.ext ?_)
    let k : Delta1Simplex n := ⟨n + 1, by omega⟩
    change n + 2 = (delta1Deg n j k).val
    rw [deltaDegVal, if_pos (show j < k.val from by dsimp [k]; omega)]

private def inclOne {X : Nat → Type} (s : SimplicialSetOn X) : SimplicialMap s (cyl s) :=
  ⟨cylIncl1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem cross_ends {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f f' : SimplicialMap s (nerve g)) (b : X 0 → A)
    (H : SimplicialMap (cyl s) (nerve g))
    (hH : ∀ e, edgeLabel H e = crossLabel f f' b e) :
    (∀ n t, H.app n (cylIncl0 n t) = f.app n t) ∧
    (∀ n t, H.app n (cylIncl1 n t) = f'.app n t) := by
  constructor
  · exact maps_agree (compMap (inclZero s) H) f (fun e => hH (cylIncl0 1 e))
  · exact maps_agree (compMap (inclOne s) H) f' (fun e => hH (cylIncl1 1 e))

private theorem cross_relation {X : Nat → Type} {A : Type} {s : SimplicialSetOn X}
    {g : GroupData A} (f f' : SimplicialMap s (nerve g)) (H : SimplicialMap (cyl s) (nerve g))
    (h0 : ∀ n t, H.app n (cylIncl0 n t) = f.app n t)
    (h1 : ∀ n t, H.app n (cylIncl1 n t) = f'.app n t)
    (e : X 1) :
    g.mul (edgeLabel f e) (edgeLabel H (crossEdge (s.deg 0 0 (s.face 0 0 e)))) =
      g.mul (edgeLabel H (crossEdge (s.deg 0 0 (s.face 0 1 e)))) (edgeLabel f' e) := by
  have a := label_face H (⟨s.deg 1 1 e, ⟨2, by omega⟩⟩)
  have b := label_face H (⟨s.deg 1 0 e, ⟨1, by omega⟩⟩)
  change edgeLabel H (crossEdge (s.face 1 1 (s.deg 1 1 e))) =
    g.mul (edgeLabel H (cylIncl0 1 (s.face 1 2 (s.deg 1 1 e))))
      (edgeLabel H (crossEdge (s.face 1 0 (s.deg 1 1 e)))) at a
  change edgeLabel H (crossEdge (s.face 1 1 (s.deg 1 0 e))) =
    g.mul (edgeLabel H (crossEdge (s.face 1 2 (s.deg 1 0 e))))
      (edgeLabel H (cylIncl1 1 (s.face 1 0 (s.deg 1 0 e)))) at b
  rw [s.face_deg_eq 1 1 e (by omega), s.face_deg_succ 1 1 e (by omega),
    s.face_deg_lt 0 0 1 e (by omega) (by omega)] at a
  rw [s.face_deg_succ 1 0 e (by omega), s.face_deg_eq 1 0 e (by omega),
    s.face_deg_gt 0 2 0 e (by omega) (by omega)] at b
  unfold edgeLabel at a b ⊢
  rw [h0] at a
  rw [h1] at b
  exact a.symm.trans b

private def cylChange {X : Nat → Type} {s : SimplicialSetOn X}
    {C C' : SimplicialSetOn (CylCarrier X)}
    (hf : ∀ n i, i ≤ n + 1 → ∀ t, C.face n i t = (s.face n i t.1, delta1Face n i t.2))
    (hd : ∀ n j, j ≤ n → ∀ t, C.deg n j t = (s.deg n j t.1, delta1Deg n j t.2))
    (hf' : ∀ n i, i ≤ n + 1 → ∀ t, C'.face n i t = (s.face n i t.1, delta1Face n i t.2))
    (hd' : ∀ n j, j ≤ n → ∀ t, C'.deg n j t = (s.deg n j t.1, delta1Deg n j t.2)) :
    SimplicialMap C C' :=
  ⟨fun _ t => t, fun n i hi t => (hf n i hi t).trans (hf' n i hi t).symm,
    fun n j hj t => (hd n j hj t).trans (hd' n j hj t).symm⟩

private abbrev additive {G : Type} (g : AbGroupData G) : AddCommGroup G :=
  letI : Add G := ⟨g.add⟩
  letI : Zero G := ⟨g.zero⟩
  letI : Neg G := ⟨g.neg⟩
  { add := g.add
    zero := g.zero
    neg := g.neg
    add_assoc := g.add_assoc
    zero_add := g.zero_add
    add_zero := g.add_zero
    neg_add_cancel := g.neg_add
    add_comm := g.add_comm
    nsmul := nsmulRec
    nsmul_zero := by intros; rfl
    nsmul_succ := by intros; rfl
    sub_eq_add_neg := by intros; rfl
    zsmul := zsmulRec
    zsmul_zero' := by intros; rfl
    zsmul_succ' := by intros; rfl
    zsmul_neg' := by intros; rfl }

private theorem shift_iff {G : Type} (g : AbGroupData G) (x y c d : G) :
    g.add y (g.neg x) = g.add c (g.neg d) ↔ g.add x c = g.add d y := by
  let := additive g
  change y + -x = c + -d ↔ x + c = d + y
  constructor
  · intro h
    calc
      x + c = (c + -d) + (x + d) := by abel
      _ = (y + -x) + (x + d) := by rw [h]
      _ = d + y := by abel
  · intro h
    calc
      y + -x = (d + y) + (-d + -x) := by abel
      _ = (x + c) + (-d + -x) := by rw [h]
      _ = c + -d := by abel

private theorem action_zero {Pi G : Type} {gPi : GroupData Pi} {gG : AbGroupData G}
    (rho : GroupActionData Pi G gPi gG) (p : Pi) :
    rho.act p gG.zero = gG.zero := by
  let := additive gG
  change rho.act p 0 = 0
  have h : rho.act p 0 = rho.act p 0 + rho.act p 0 :=
    (congrArg (rho.act p) (gG.zero_add gG.zero)).symm.trans (rho.act_add p _ _)
  have h' := congrArg (fun z => z + -rho.act p 0) h
  have h₀ : rho.act p 0 + -rho.act p 0 = 0 := by abel
  have h₁ : rho.act p 0 + rho.act p 0 + -rho.act p 0 = rho.act p 0 := by abel
  exact (h₀.symm.trans h').trans h₁ |>.symm

private theorem action_neg {Pi G : Type} {gPi : GroupData Pi} {gG : AbGroupData G}
    (rho : GroupActionData Pi G gPi gG) (p : Pi) (z : G) :
    rho.act p (gG.neg z) = gG.neg (rho.act p z) := by
  let := additive gG
  change rho.act p (-z) = -rho.act p z
  have h : rho.act p (-z) + rho.act p z = 0 :=
    (rho.act_add p _ _).symm.trans ((congrArg (rho.act p) (gG.neg_add z)).trans (action_zero rho p))
  calc
    rho.act p (-z) = (rho.act p (-z) + rho.act p z) + -rho.act p z := by abel
    _ = -rho.act p z := by rw [h, zero_add]

private theorem map_over {X : Nat → Type} {Pi G : Type} {s : SimplicialSetOn X}
    {gPi : GroupData Pi} {gG : AbGroupData G} (rho : GroupActionData Pi G gPi gG)
    (F : SimplicialMap s (nerve (semidirectGroup gPi gG rho))) (U : SimplicialMap s (nerve gPi))
    (h : ∀ e, (edgeLabel F e).2 = edgeLabel U e) (n : Nat) (t : X n) :
    borelProjApp n (F.app n t) = U.app n t := by
  let p := nerveMap (semidirectGroup gPi gG rho) gPi Prod.snd rfl (fun _ _ => rfl)
  exact (tuple_proj n _).symm.trans (maps_agree (compMap F p) U h n t)

end OMA.Mo426847

open OMA.Mo426847

theorem OMA.solution : type_of% @OMA.S_mo_426847.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Pi G gPi gG rho
    let g := semidirectGroup gPi gG rho
    let p := nerveMap g gPi Prod.snd rfl (fun _ _ => rfl)
    let incl := nerveMap (additiveAsGroup gG) g (fun z => (z, gPi.one)) rfl (by
      intro a b
      change (gG.add a b, gPi.one) = (gG.add a (rho.act gPi.one b), gPi.mul gPi.one gPi.one)
      rw [rho.act_one, gPi.one_mul])
    refine ⟨nerve gPi, nerve g, nerve (additiveAsGroup gG), p, incl,
      (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl),
      (fun _ _ _ _ => rfl), tuple_proj, ?_, ?_⟩
    · intro n t
      induction n with
      | zero => rfl
      | succ n ih =>
        rcases t with ⟨a, t⟩
        refine congrArg (fun z : NerveTuple Pi n => (gPi.one, z)) ?_
        cases n with
        | zero => rfl
        | succ n => exact ih t
    · intro n t
      induction n with
      | zero => rfl
      | succ n ih =>
        rcases t with ⟨a, t⟩
        refine congrArg (fun z : NerveTuple (G × Pi) n => ((a, gPi.one), z)) ?_
        cases n with
        | zero => rfl
        | succ n => exact ih t
  · intro X Pi G sX gPi gG rho BPi LPi hBf hBd hLf hLd p hp u
    let P := pullback u p hp
    let piP := pbFst u p hp
    let q := pbSnd u p hp
    refine ⟨P, piP, cyl sX, cyl P, (fun _ _ => rfl), ?_, ?_, ?_, ?_,
      (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl)⟩
    · intro f hf
      exact ⟨pbLift u p hp (identityMap sX) f hf, (fun _ _ => rfl), (fun _ _ => rfl)⟩
    · intro sec hs
      refine ⟨compMap sec q, ?_, fun _ _ => rfl⟩
      intro n x
      exact (hp n _).trans ((sec.app n x).2.symm.trans (congrArg (u.app n) (hs n x)))
    · intro f f' hf hf' H h0 h1 hH
      refine ⟨pbLift u p hp (cylFst sX) H (fun n t => hH n t.1 t.2), ?_, h0, h1⟩
      intro n t
      rfl
    · intro sec sec' Hs hs h0 h1
      refine ⟨compMap Hs q, ?_, ?_, ?_⟩
      · intro n x
        exact congrArg (q.app n) (h0 n x)
      · intro n x
        exact congrArg (q.app n) (h1 n x)
      · intro n x k
        exact (hp n _).trans ((Hs.app n (x,k)).2.symm.trans (congrArg (u.app n) (hs n (x,k))))
  · intro X Pi G sX gPi gG rho BPi LPi hBf hBd hLf hLd p hp u
    let g := semidirectGroup gPi gG rho
    let uN := intoNerve gPi hBf hBd u
    have hu (e : X 1) : edgeLabel uN e = (u.app 1 e).1 := rfl
    have edge_over (f : SimplicialMap sX LPi) (hf : ∀ n x, p.app n (f.app n x) = u.app n x)
        (e : X 1) : (edgeLabel (intoNerve g hLf hLd f) e).2 = edgeLabel uN e :=
      congrArg Prod.fst ((hp 1 _).symm.trans (hf 1 e))
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      let F := intoNerve g hLf hLd f
      refine ⟨⟨fun e => (edgeLabel F e).1, ?_, ?_⟩, fun _ => rfl⟩
      · intro v
        exact congrArg Prod.fst (label_deg F v)
      · intro t
        have h := congrArg Prod.fst (label_face F t)
        change (edgeLabel F (sX.face 1 1 t)).1 =
          gG.add (edgeLabel F (sX.face 1 2 t)).1
            (rho.act (edgeLabel F (sX.face 1 2 t)).2 (edgeLabel F (sX.face 1 0 t)).1) at h
        rw [edge_over f hf, hu] at h
        exact h
    · intro alpha
      let l (e : X 1) := (alpha.val e, edgeLabel uN e)
      have hl (v : X 0) : l (sX.deg 0 0 v) = g.one :=
        Prod.ext (alpha.norm v) (label_deg uN v)
      have ht (t : X 2) : l (sX.face 1 1 t) = g.mul (l (sX.face 1 2 t)) (l (sX.face 1 0 t)) :=
        Prod.ext (alpha.cocycle t) (label_face uN t)
      let F := fromEdges g l hl ht
      refine ⟨fromNerve g hLf hLd F, ?_, fun _ => rfl⟩
      intro n t
      exact (hp n _).trans (map_over rho F uN (fun _ => rfl) n t)
    · intro f f' hf hf' C hcF hcD
      let F := intoNerve g hLf hLd f
      let F' := intoNerve g hLf hLd f'
      let uC := compMap (cylFst sX) uN
      let cTo : SimplicialMap C (cyl sX) := cylChange hcF hcD (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      let cFrom : SimplicialMap (cyl sX) C := cylChange (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hcF hcD
      constructor
      · rintro ⟨H, h0, h1, hH⟩
        let HH := compMap cFrom (intoNerve g hLf hLd H)
        let b (v : X 0) := (edgeLabel HH (crossEdge (sX.deg 0 0 v))).1
        have hV (v : X 0) : (edgeLabel HH (crossEdge (sX.deg 0 0 v))).2 = gPi.one :=
          (congrArg Prod.fst ((hp 1 _).symm.trans (hH 1 (sX.deg 0 0 v) ⟨1, by omega⟩))).trans
            (label_deg uN v)
        refine ⟨b, fun e => ?_⟩
        have h := congrArg Prod.fst (cross_relation F F' HH h0 h1 e)
        change gG.add (edgeLabel F e).1
            (rho.act (edgeLabel F e).2 (b (sX.face 0 0 e))) =
          gG.add (b (sX.face 0 1 e))
            (rho.act (edgeLabel HH (crossEdge (sX.deg 0 0 (sX.face 0 1 e)))).2 (edgeLabel F' e).1) at h
        rw [hV, rho.act_one] at h
        rw [show (edgeLabel F e).2 = edgeLabel uN e from edge_over f hf e, hu] at h
        exact (shift_iff gG _ _ _ _).mpr h
      · rintro ⟨b, hb⟩
        let B (v : X 0) := (b v, gPi.one)
        have hB (e : X 1) : g.mul (edgeLabel F e) (B (sX.face 0 0 e)) =
            g.mul (B (sX.face 0 1 e)) (edgeLabel F' e) := by
          apply Prod.ext
          · change gG.add (edgeLabel F e).1 (rho.act (edgeLabel F e).2 (b (sX.face 0 0 e))) =
              gG.add (b (sX.face 0 1 e)) (rho.act gPi.one (edgeLabel F' e).1)
            rw [show (edgeLabel F e).2 = edgeLabel uN e from edge_over f hf e, hu, rho.act_one]
            exact (shift_iff gG _ _ _ _).mp (hb e)
          · change gPi.mul (edgeLabel F e).2 gPi.one = gPi.mul gPi.one (edgeLabel F' e).2
            rw [gPi.mul_one, gPi.one_mul,
              show (edgeLabel F e).2 = edgeLabel uN e from edge_over f hf e,
              show (edgeLabel F' e).2 = edgeLabel uN e from edge_over f' hf' e]
        let HH := fromEdges g (crossLabel F F' B) (cross_norm F F' B) (cross_cocycle F F' B hB)
        have he (e) : edgeLabel HH e = crossLabel F F' B e := rfl
        obtain ⟨h0, h1⟩ := cross_ends F F' B HH he
        refine ⟨compMap cTo (fromNerve g hLf hLd HH), h0, h1, ?_⟩
        intro n x k
        refine (hp n _).trans (map_over rho HH uC ?_ n (x,k))
        intro e
        rw [he]
        change (crossLabel F F' B e).2 = edgeLabel uN e.1
        unfold crossLabel
        split_ifs
        · exact edge_over f' hf' e.1
        · change gPi.mul (edgeLabel F e.1).2 gPi.one = edgeLabel uN e.1
          rw [gPi.mul_one]
          exact edge_over f hf e.1
        · exact edge_over f hf e.1
  · intro X Pi G sX gPi gG rho BPi hBf hBd u alpha
    let uN := intoNerve gPi hBf hBd u
    have hn (v : X 0) : (u.app 1 (sX.deg 0 0 v)).1 = gPi.one := label_deg uN v
    have ht (t : X 2) : (u.app 1 (sX.face 1 1 t)).1 =
        gPi.mul (u.app 1 (sX.face 1 2 t)).1 (u.app 1 (sX.face 1 0 t)).1 := label_face uN t
    refine ⟨?_, ?_, ?_⟩
    · intro v z
      unfold twistedBundleTransition
      rw [alpha.norm, hn, rho.act_one, gG.zero_add]
    · intro t z
      unfold twistedBundleTransition
      rw [rho.act_add, ← rho.act_mul, ← ht, alpha.cocycle, gG.add_assoc]
    · intro b alpha' h e z
      unfold twistedBundleTransition
      rw [rho.act_add, action_neg]
      let := additive gG
      let a := alpha.val e
      let a' := alpha' e
      let r := rho.act (u.app 1 e).1 z
      let c := rho.act (u.app 1 e).1 (b (sX.face 0 0 e))
      let d := b (sX.face 0 1 e)
      have he : a' + -a = c + -d := h e
      change (a + r) + -d = a' + (r + -c)
      calc
        (a + r) + -d = (c + -d) + (a + r + -c) := by abel
        _ = (a' + -a) + (a + r + -c) := by rw [he]
        _ = a' + (r + -c) := by abel
  · let S := nerve z2Grp
    let idS := identityMap S
    refine ⟨S, (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl), idS, (fun _ _ => rfl),
      ⟨witnessTwistedCocycle, (fun _ => rfl), ?_⟩, (fun _ => rfl), ?_⟩
    · rintro ⟨a, b, t⟩
      cases t
      cases a <;> cases b <;> decide
    · intro b
      refine ⟨(true, ()), ?_⟩
      intro h
      have hh := congrArg Fin.val h
      change 1 = (((4 - (b ()).val) % 4) + ((4 - (b ()).val) % 4)) % 4 at hh
      omega
