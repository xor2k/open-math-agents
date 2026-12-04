import OMAStatements.S_mo_203975
open OMA.S_mo_203975

namespace OMA.Mo203975Proof

def IsObject {P : Type*} (L : P → P → Prop) (l r x : P) : Prop :=
  x ≠ l ∧ x ≠ r ∧ ¬ ∃ y, L y x ∧ y ≠ x

def HasEdge {P : Type*} (L : P → P → Prop) (l r x y : P) : Prop :=
  ∃ a b c, L x a ∧ L l a ∧ ¬ L r a ∧
    L y b ∧ L r b ∧ ¬ L l b ∧ L a c ∧ L b c

lemma holds_obj_iff {P : Type*} (L : P → P → Prop) (s : Nat → P)
    (l r i : Nat) :
    holds L s (objF l r i) ↔ IsObject L (s l) (s r) (s i) := by
  rfl

lemma holds_edge_iff {P : Type*} (L : P → P → Prop) (s : Nat → P)
    (l r i j : Nat) :
    holds L s (edgeF l r i j) ↔ HasEdge L (s l) (s r) (s i) (s j) := by
  rfl

lemma translate_spec {A : Type*} {P : Type*}
    (R : A → A → Prop) (L : P → P → Prop) (l r : P) (f : A → P)
    (hf : Function.Injective f)
    (ho : ∀ x, IsObject L l r x ↔ ∃ a, f a = x)
    (he : ∀ a b, HasEdge L l r (f a) (f b) ↔ R a b)
    (p : F) :
    ∀ (s : Nat → P) (i j : Nat) (v : Nat → Nat) (t : Nat → A),
      s i = l → s j = r → (∀ k, s (v k) = f (t k)) →
      (holds L s (translate i j v p) ↔ holds R t p) := by
  induction p with
  | eq m n =>
    intro s i j v t hi hj hs
    change (s (v m) = s (v n)) ↔ t m = t n
    rw [hs m, hs n]
    exact ⟨fun h => hf h, fun h => congrArg f h⟩
  | atom m n =>
    intro s i j v t hi hj hs
    change holds L s (edgeF i j (v m) (v n)) ↔ R (t m) (t n)
    rw [holds_edge_iff, hi, hj, hs m, hs n]
    exact he (t m) (t n)
  | neg p ih =>
    intro s i j v t hi hj hs
    change (¬ holds L s (translate i j v p)) ↔ ¬ holds R t p
    exact not_congr (ih s i j v t hi hj hs)
  | conj p q ihp ihq =>
    intro s i j v t hi hj hs
    change
      (holds L s (translate i j v p) ∧ holds L s (translate i j v q)) ↔
      (holds R t p ∧ holds R t q)
    exact and_congr (ihp s i j v t hi hj hs) (ihq s i j v t hi hj hs)
  | ex p ih =>
    intro s i j v t hi hj hs
    change
      (∃ x : P, holds L (push x s) (objF (i + 1) (j + 1) 0) ∧
        holds L (push x s)
          (translate (i + 1) (j + 1) (push 0 (fun k => v k + 1)) p)) ↔
      ∃ a : A, holds R (push a t) p
    have hobj (x : P) :
        holds L (push x s) (objF (i + 1) (j + 1) 0) ↔ IsObject L l r x := by
      rw [holds_obj_iff]
      change IsObject L (s i) (s j) x ↔ IsObject L l r x
      rw [hi, hj]
    have hval (a : A) (k : Nat) :
        push (f a) s (push 0 (fun n => v n + 1) k) = f (push a t k) := by
      cases k with
      | zero => rfl
      | succ k => exact hs k
    have hbody (a : A) :
        holds L (push (f a) s)
          (translate (i + 1) (j + 1) (push 0 (fun k => v k + 1)) p) ↔
        holds R (push a t) p :=
      ih (push (f a) s) (i + 1) (j + 1) (push 0 (fun k => v k + 1))
        (push a t) hi hj (hval a)
    constructor
    · rintro ⟨x, hx, hp⟩
      rcases (ho x).mp ((hobj x).mp hx) with ⟨a, ha⟩
      subst x
      exact ⟨a, (hbody a).mp hp⟩
    · rintro ⟨a, hp⟩
      exact ⟨f a, (hobj (f a)).mpr ((ho (f a)).mpr ⟨a, rfl⟩),
        (hbody a).mpr hp⟩

universe u

inductive Node {A : Type u} (R : A → A → Prop) : Type u where
  | point (a : A)
  | tagL
  | tagR
  | armL (a : A)
  | armR (a : A)
  | cap (a b : A) (h : R a b)

def step {A : Type*} {R : A → A → Prop} : Node R → Node R → Prop
  | .point a, .armL b => a = b
  | .point a, .armR b => a = b
  | .point a, .cap b c _ => a = b ∨ a = c
  | .tagL, .armL _ => True
  | .tagR, .armR _ => True
  | .tagL, .cap _ _ _ => True
  | .tagR, .cap _ _ _ => True
  | .armL a, .cap b _ _ => a = b
  | .armR a, .cap _ b _ => a = b
  | _, _ => False

def nodeLE {A : Type*} {R : A → A → Prop} (x y : Node R) : Prop :=
  x = y ∨ step x y

set_option maxHeartbeats 1000000 in
lemma nodeLE_trans {A : Type*} {R : A → A → Prop} {x y z : Node R}
    (hxy : nodeLE x y) (hyz : nodeLE y z) : nodeLE x z := by
  change x = y ∨ step x y at hxy
  change y = z ∨ step y z at hyz
  change x = z ∨ step x z
  rcases hxy with rfl | hxy
  · exact hyz
  rcases hyz with rfl | hyz
  · exact Or.inr hxy
  apply Or.inr
  cases y <;> cases x <;> simp [step] at hxy <;>
    cases z <;> simp_all [step]

lemma nodeLE_antisymm {A : Type*} {R : A → A → Prop} {x y : Node R}
    (hxy : nodeLE x y) (hyx : nodeLE y x) : x = y := by
  change x = y ∨ step x y at hxy
  change y = x ∨ step y x at hyx
  rcases hxy with hxy | hxy
  · exact hxy
  rcases hyx with hyx | hyx
  · exact hyx.symm
  cases x <;> cases y <;> simp_all [step]

instance {A : Type*} {R : A → A → Prop} : PartialOrder (Node R) where
  le := nodeLE
  le_refl _ := Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    exact nodeLE_trans hxy hyz
  le_antisymm := by
    intro x y hxy hyx
    exact nodeLE_antisymm hxy hyx

lemma node_obj_iff {A : Type*} (R : A → A → Prop) (x : Node R) :
    IsObject (· ≤ ·) (Node.tagL : Node R) Node.tagR x ↔
      ∃ a : A, Node.point a = x := by
  change IsObject (nodeLE (R := R)) Node.tagL Node.tagR x ↔
    ∃ a : A, Node.point a = x
  cases x with
  | point a =>
    constructor
    · intro _
      exact ⟨a, rfl⟩
    · intro _
      refine ⟨by simp, by simp, ?_⟩
      rintro ⟨y, hy, hne⟩
      change y = Node.point a ∨ step y (Node.point a) at hy
      rcases hy with he | hs
      · exact hne he
      · cases y <;> simp [step] at hs
  | tagL =>
    constructor
    · intro hx
      exact (hx.1 rfl).elim
    · rintro ⟨a, ha⟩
      cases ha
  | tagR =>
    constructor
    · intro hx
      exact (hx.2.1 rfl).elim
    · rintro ⟨a, ha⟩
      cases ha
  | armL a =>
    constructor
    · intro hx
      exact (hx.2.2 ⟨Node.tagL, Or.inr trivial, by simp⟩).elim
    · rintro ⟨b, hb⟩
      cases hb
  | armR a =>
    constructor
    · intro hx
      exact (hx.2.2 ⟨Node.tagR, Or.inr trivial, by simp⟩).elim
    · rintro ⟨b, hb⟩
      cases hb
  | cap a b h =>
    constructor
    · intro hx
      exact (hx.2.2 ⟨Node.tagL, Or.inr trivial, by simp⟩).elim
    · rintro ⟨c, hc⟩
      cases hc

lemma left_arm_iff {A : Type*} {R : A → A → Prop} (a : A) (x : Node R) :
    (nodeLE (Node.point a) x ∧ nodeLE Node.tagL x ∧ ¬ nodeLE Node.tagR x) ↔
      Node.armL a = x := by
  cases x <;> simp [nodeLE, step]

lemma right_arm_iff {A : Type*} {R : A → A → Prop} (b : A) (y : Node R) :
    (nodeLE (Node.point b) y ∧ nodeLE Node.tagR y ∧ ¬ nodeLE Node.tagL y) ↔
      Node.armR b = y := by
  cases y <;> simp [nodeLE, step]

lemma node_edge_iff {A : Type*} (R : A → A → Prop) (a b : A) :
    HasEdge (· ≤ ·) (Node.tagL : Node R) Node.tagR (Node.point a) (Node.point b) ↔
      R a b := by
  change
    (∃ x y z : Node R, nodeLE (Node.point a) x ∧ nodeLE Node.tagL x ∧
      ¬ nodeLE Node.tagR x ∧ nodeLE (Node.point b) y ∧ nodeLE Node.tagR y ∧
      ¬ nodeLE Node.tagL y ∧ nodeLE x z ∧ nodeLE y z) ↔ R a b
  constructor
  · rintro ⟨x, y, z, hax, hlx, hrx, hby, hry, hly, hxz, hyz⟩
    have hx := (left_arm_iff a x).mp ⟨hax, hlx, hrx⟩
    have hy := (right_arm_iff b y).mp ⟨hby, hry, hly⟩
    subst x
    subst y
    cases z with
    | point c => simp [nodeLE, step] at hxz
    | tagL => simp [nodeLE, step] at hxz
    | tagR => simp [nodeLE, step] at hxz
    | armL c => simp [nodeLE, step] at hyz
    | armR c => simp [nodeLE, step] at hxz
    | cap c d h =>
      have ha : a = c := by simpa [nodeLE, step] using hxz
      have hb : b = d := by simpa [nodeLE, step] using hyz
      rw [ha, hb]
      exact h
  · intro h
    refine ⟨Node.armL a, Node.armR b, Node.cap a b h, ?_⟩
    simp [nodeLE, step]

end OMA.Mo203975Proof

open OMA.Mo203975Proof

theorem OMA.solution : type_of% @OMA.S_mo_203975.main := by
  intro T p
  constructor
  · intro entail P instP s hobj hT
    let L : P → P → Prop := (· ≤ ·)
    let l : P := s 0
    let r : P := s 1
    let A := {x : P // IsObject L l r x}
    let f : A → P := fun a => a.val
    let R : A → A → Prop := fun a b => HasEdge L l r (f a) (f b)
    let t : Nat → A := fun k =>
      ⟨s (k + 2), (holds_obj_iff L s 0 1 (k + 2)).mp (hobj k)⟩
    have hf : Function.Injective f := by
      intro a b hab
      exact Subtype.ext hab
    have ho (x : P) : IsObject L l r x ↔ ∃ a : A, f a = x := by
      constructor
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨a, ha⟩
        rw [← ha]
        exact a.property
    have htr (q : F) : holds L s (translate 0 1 (· + 2) q) ↔ holds R t q :=
      translate_spec R L l r f hf ho (fun _ _ => Iff.rfl)
        q s 0 1 (· + 2) t rfl rfl (fun _ => rfl)
    exact (htr p).mpr (entail A R t (fun q hq => (htr q).mp (hT q hq)))
  · intro entail A R t hT
    let l : Node R := Node.tagL
    let r : Node R := Node.tagR
    let f : A → Node R := Node.point
    let s : Nat → Node R := push l (push r (fun i => f (t i)))
    have hf : Function.Injective f := by
      intro a b h
      change Node.point (R := R) a = Node.point b at h
      injection h
    have htr (q : F) :
        holds (· ≤ ·) s (translate 0 1 (· + 2) q) ↔ holds R t q :=
      translate_spec R (· ≤ ·) l r f hf (node_obj_iff R) (node_edge_iff R)
        q s 0 1 (· + 2) t rfl rfl (fun _ => rfl)
    have hd (i : Nat) : holds (· ≤ ·) s (objF 0 1 (i + 2)) :=
      (holds_obj_iff (· ≤ ·) s 0 1 (i + 2)).mpr
        ((node_obj_iff R (f (t i))).mpr ⟨t i, rfl⟩)
    exact (htr p).mp (entail (Node R) s hd (fun q hq => (htr q).mpr (hT q hq)))
