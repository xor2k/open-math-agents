import OMAStatements.S_mo_143226
import Mathlib.Tactic.Abel

open OMA.S_mo_143226
namespace Gauge

instance (G : AbGrp) : Zero G.carrier := ⟨G.zero⟩
instance (G : AbGrp) : Add G.carrier := ⟨G.add⟩
instance (G : AbGrp) : Neg G.carrier := ⟨G.neg⟩
instance (G : AbGrp) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero a := (G.add_comm a G.zero).trans (G.zero_add a)
  add_comm := G.add_comm
  neg_add_cancel := G.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {G H : AbGrp}
lemma az (f : G.carrier → H.carrier)
    (h : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f G.zero = H.zero := by
  have e := h G.zero G.zero
  rw [G.zero_add] at e
  exact (add_left_cancel (a := f G.zero) ((add_zero (f G.zero)).trans e)).symm

lemma an (f : G.carrier → H.carrier)
    (h : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (x : G.carrier) :
    f (G.neg x) = H.neg (f x) := by
  apply add_right_cancel (b := f x)
  change H.add _ _ = H.add _ _
  rw [← h, G.add_left_neg, az f h, H.add_left_neg]

lemma plus (G : AbGrp) (a b : G.carrier) : G.add a b = a + b := rfl
lemma minus (G : AbGrp) (a : G.carrier) : G.neg a = -a := rfl
lemma z (G : AbGrp) : G.zero = 0 := rfl

variable {A B C D : CurvedDGA}

lemma ext {f g : CurvedMor A B} (h : f.f₀ = g.f₀) (k : f.f₁ = g.f₁)
    (l : f.c = g.c) : f = g := by
  cases f
  cases g
  congr

def unit (A : CurvedDGA) : CurvedMor A A where
  f₀ := id
  f₁ := id
  c := A.A₁.zero
  f₀_add _ _ := rfl
  f₁_add _ _ := rfl
  map_mul₀₀ _ _ := rfl
  map_mul₀₁ _ _ := rfl
  map_mul₁₀ _ _ := rfl
  map_mul₁₁ _ _ := rfl
  compat_d₀ a := by
    simp only [id, az (fun x => A.mul₁₀ x a) (fun x y => A.mul₁₀_add_l x y a),
      az _ (A.mul₀₁_add_r a)]
    simp only [AbGrp.sub, plus, minus, z]
    abel
  compat_d₁ x := by
    simp only [id, az (fun y => A.mul₁₁ y x) (fun y w => A.mul₁₁_add_l y w x),
      az _ (A.mul₁₁_add_r x)]
    simp only [plus, z]
    abel
  compat_m₀ := by
    simp only [id, az _ A.d₁_add, az _ (A.mul₁₁_add_r A.A₁.zero)]
    simp only [plus, z]
    abel

def comp (g : CurvedMor B C) (f : CurvedMor A B) : CurvedMor A C where
  f₀ a := g.f₀ (f.f₀ a)
  f₁ x := g.f₁ (f.f₁ x)
  c := C.A₁.add g.c (g.f₁ f.c)
  f₀_add a b := by rw [f.f₀_add, g.f₀_add]
  f₁_add x y := by rw [f.f₁_add, g.f₁_add]
  map_mul₀₀ a b := by rw [f.map_mul₀₀, g.map_mul₀₀]
  map_mul₀₁ a y := by rw [f.map_mul₀₁, g.map_mul₀₁]
  map_mul₁₀ x b := by rw [f.map_mul₁₀, g.map_mul₁₀]
  map_mul₁₁ x y := by rw [f.map_mul₁₁, g.map_mul₁₁]
  compat_d₀ a := by
    simp only [f.compat_d₀, AbGrp.sub, g.f₁_add, an _ g.f₁_add, g.compat_d₀,
      g.map_mul₁₀, g.map_mul₀₁, C.mul₁₀_add_l, C.mul₀₁_add_r]
    simp only [plus, minus]
    abel
  compat_d₁ x := by
    simp only [f.compat_d₁, g.f₀_add, g.compat_d₁, g.map_mul₁₁, C.mul₁₁_add_l, C.mul₁₁_add_r]
    simp only [plus]
    abel
  compat_m₀ := by
    simp only [f.compat_m₀, g.f₀_add, g.compat_m₀, g.compat_d₁, g.map_mul₁₁,
      C.d₁_add, C.mul₁₁_add_l, C.mul₁₁_add_r]
    simp only [plus]
    abel

def Iso (f : CurvedMor A B) := IsCurvedIso f (unit A) (unit B) comp comp

lemma iso (f : CurvedMor A B) : Iso f ↔
    (∃ u : B.A₀.carrier → A.A₀.carrier, (∀ a, u (f.f₀ a) = a) ∧ (∀ b, f.f₀ (u b) = b)) ∧
    (∃ v : B.A₁.carrier → A.A₁.carrier, (∀ x, v (f.f₁ x) = x) ∧ (∀ y, f.f₁ (v y) = y)) := by
  constructor
  · rintro ⟨g, h, k⟩
    exact ⟨⟨g.f₀, fun a => congrArg (fun m => m.f₀ a) h,
      fun b => congrArg (fun m => m.f₀ b) k⟩,
      ⟨g.f₁, fun x => congrArg (fun m => m.f₁ x) h,
      fun y => congrArg (fun m => m.f₁ y) k⟩⟩
  rintro ⟨⟨u, l, r⟩, ⟨v, p, q⟩⟩
  have i : Function.Injective f.f₀ := Function.LeftInverse.injective l
  have j : Function.Injective f.f₁ := Function.LeftInverse.injective p
  let g : CurvedMor B A := {
    f₀ := u
    f₁ := v
    c := v (B.A₁.neg f.c)
    f₀_add := by intros; apply i; simp only [r, f.f₀_add]
    f₁_add := by intros; apply j; simp only [q, f.f₁_add]
    map_mul₀₀ := by intros; apply i; simp only [r, f.map_mul₀₀]
    map_mul₀₁ := by intros; apply j; simp only [r, q, f.map_mul₀₁]
    map_mul₁₀ := by intros; apply j; simp only [r, q, f.map_mul₁₀]
    map_mul₁₁ := by intros; apply i; simp only [r, q, f.map_mul₁₁]
    compat_d₀ := by
      intro a
      apply j
      simp only [AbGrp.sub, f.f₁_add, an _ f.f₁_add, f.compat_d₀, f.map_mul₁₀,
        f.map_mul₀₁, r, q, an (fun x => B.mul₁₀ x a) (fun x y => B.mul₁₀_add_l x y a),
        an _ (B.mul₀₁_add_r a)]
      simp only [plus, minus]
      abel
    compat_d₁ := by
      intro x
      apply i
      simp only [f.f₀_add, f.compat_d₁, f.map_mul₁₁, r, q,
        an (fun y => B.mul₁₁ y x) (fun y w => B.mul₁₁_add_l y w x), an _ (B.mul₁₁_add_r x)]
      simp only [plus, minus]
      abel
    compat_m₀ := by
      apply i
      simp only [r, f.f₀_add, f.compat_m₀, f.compat_d₁, f.map_mul₁₁, q, an _ B.d₁_add,
        an (fun y => B.mul₁₁ y f.c) (fun y w => B.mul₁₁_add_l y w f.c),
        an _ (B.mul₁₁_add_r f.c), an _ (B.mul₁₁_add_r (B.A₁.neg f.c))]
      simp only [plus, minus]
      abel }
  refine ⟨g, ext (funext l) (funext p) ?_, ext (funext r) (funext q) ?_⟩
  · apply j
    change f.f₁ (A.A₁.add (v (B.A₁.neg f.c)) (v f.c)) = f.f₁ A.A₁.zero
    rw [f.f₁_add, q, q, B.A₁.add_left_neg, az _ f.f₁_add]
  · change B.A₁.add f.c (f.f₁ (v (B.A₁.neg f.c))) = B.A₁.zero
    rw [q, B.A₁.add_comm, B.A₁.add_left_neg]

set_option maxHeartbeats 1000000 in
def twist (A : CurvedDGA) (c : A.A₁.carrier) : CurvedDGA := by
  have n₀₁ := fun a => an _ (A.mul₀₁_add_r a)
  have n₁₀ := fun a => an (fun x => A.mul₁₀ x a) (fun x y => A.mul₁₀_add_l x y a)
  have nl := fun a => an (fun x => A.mul₁₁ x a) (fun x y => A.mul₁₁_add_l x y a)
  have nr := fun a => an _ (A.mul₁₁_add_r a)
  refine { A with
    m₀ := A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)
    d₀ := fun a => A.A₁.add (A.d₀ a) (A.A₁.sub (A.mul₁₀ c a) (A.mul₀₁ a c))
    d₁ := fun x => A.A₀.add (A.d₁ x) (A.A₀.add (A.mul₁₁ c x) (A.mul₁₁ x c))
    d₀_add := ?_
    d₁_add := ?_
    bianchi := ?_
    sq₀ := ?_
    sq₁ := ?_
    leib₀₀ := ?_
    leib₀₁ := ?_
    leib₁₀ := ?_
    leib₁₁ := ?_ }
  all_goals
    intros
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, an _ A.d₁_add, A.bianchi, A.sq₀, A.sq₁,
      A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁, A.mul₀₀_add_l, A.mul₀₀_add_r,
      A.mul₀₁_add_l, A.mul₀₁_add_r, A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l,
      A.mul₁₁_add_r, n₀₁, n₁₀, nl, nr, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁,
      A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀, A.assoc₁₁₁]
    simp only [plus, minus, z]
    abel

def changeMor (A : CurvedDGA) (c : A.A₁.carrier) : CurvedMor (twist A c) A where
  f₀ := id
  f₁ := id
  c := c
  f₀_add _ _ := rfl
  f₁_add _ _ := rfl
  map_mul₀₀ _ _ := rfl
  map_mul₀₁ _ _ := rfl
  map_mul₁₀ _ _ := rfl
  map_mul₁₁ _ _ := rfl
  compat_d₀ _ := rfl
  compat_d₁ _ := rfl
  compat_m₀ := rfl

lemma changeIso (A : CurvedDGA) (c : A.A₁.carrier) : Iso (changeMor A c) :=
  (iso _).2 ⟨⟨id, fun _ => rfl, fun _ => rfl⟩, ⟨id, fun _ => rfl, fun _ => rfl⟩⟩

def center (f : CurvedMor A B) (hf : Iso f) (a : CurvedHH0 A) : CurvedHH0 B := by
  refine ⟨f.f₀ a.val, ?_⟩
  obtain ⟨⟨u, _, r⟩, ⟨v, _, q⟩⟩ := (iso f).1 hf
  obtain ⟨x, dx, ex, ox⟩ := a
  have odd (y : B.A₁.carrier) : B.mul₀₁ (f.f₀ x) y = B.mul₁₀ y (f.f₀ x) := by
    have e := congrArg f.f₁ (ox (v y))
    rwa [f.map_mul₀₁, f.map_mul₁₀, q] at e
  refine ⟨?_, ?_, odd⟩
  · have e := f.compat_d₀ x
    rw [dx, az _ f.f₁_add, odd, AbGrp.sub, B.A₁.add_comm (B.mul₁₀ f.c (f.f₀ x)),
      B.A₁.add_left_neg, B.A₁.add_comm, B.A₁.zero_add] at e
    exact e.symm
  · intro b
    have e := congrArg f.f₀ (ex (u b))
    rwa [f.map_mul₀₀, f.map_mul₀₀, r] at e

def integers : AbGrp where
  carrier := ℤ
  zero := 0
  add := (· + ·)
  neg := (-·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel

def flat : CurvedDGA := by
  refine {
    A₀ := integers
    A₁ := integers
    m₀ := (0 : ℤ)
    d₀ := fun _ => (0 : ℤ)
    d₁ := id
    mul₀₀ := fun _ _ => (0 : ℤ)
    mul₀₁ := fun _ _ => (0 : ℤ)
    mul₁₀ := fun _ _ => (0 : ℤ)
    mul₁₁ := fun _ _ => (0 : ℤ)
    d₀_add := ?_
    d₁_add := ?_
    mul₀₀_add_l := ?_
    mul₀₀_add_r := ?_
    mul₀₁_add_l := ?_
    mul₀₁_add_r := ?_
    mul₁₀_add_l := ?_
    mul₁₀_add_r := ?_
    mul₁₁_add_l := ?_
    mul₁₁_add_r := ?_
    assoc₀₀₀ := ?_
    assoc₀₀₁ := ?_
    assoc₀₁₀ := ?_
    assoc₀₁₁ := ?_
    assoc₁₀₀ := ?_
    assoc₁₀₁ := ?_
    assoc₁₁₀ := ?_
    assoc₁₁₁ := ?_
    bianchi := ?_
    sq₀ := ?_
    sq₁ := ?_
    leib₀₀ := ?_
    leib₀₁ := ?_
    leib₁₀ := ?_
    leib₁₁ := ?_ }
  all_goals intros; rfl

lemma separation : ∃ (A B : CurvedDGA) (f : CurvedMor A B),
    Iso f ∧ A.m₀ = A.A₀.zero ∧ B.m₀ ≠ B.A₀.zero := by
  obtain ⟨g, h, k⟩ := changeIso flat (1 : ℤ)
  refine ⟨_, _, g, ⟨changeMor flat (1 : ℤ), k, h⟩, rfl, ?_⟩
  change (1 : ℤ) ≠ 0
  decide

end Gauge

open Gauge

theorem OMA.solution : type_of% @OMA.S_mo_143226.main := by
  refine ⟨unit, @comp, ?_, ?_, fun _ _ f => iso f, ?_, ?_, separation⟩
  · intro A B f
    constructor
    · exact Gauge.ext rfl rfl (B.A₁.zero_add f.c)
    · refine Gauge.ext rfl rfl ?_
      change B.A₁.add f.c (f.f₁ A.A₁.zero) = f.c
      rw [az _ f.f₁_add, B.A₁.add_comm, B.A₁.zero_add]
  · intro A B C D h g f
    refine Gauge.ext rfl rfl ?_
    change D.A₁.add (D.A₁.add h.c (h.f₁ g.c)) (h.f₁ (g.f₁ f.c)) =
      D.A₁.add h.c (h.f₁ (C.A₁.add g.c (g.f₁ f.c)))
    rw [h.f₁_add, D.A₁.add_assoc]
  · intro A c
    exact ⟨_, changeMor A c, changeIso A c, rfl, rfl⟩
  · rintro A B f ⟨g, h, k⟩
    refine ⟨center f ⟨g, h, k⟩, center g ⟨f, k, h⟩, ?_, ?_⟩
    · intro x
      exact Subtype.ext (congrArg (fun m : CurvedMor A A => m.f₀ x.val) h)
    · intro y
      exact Subtype.ext (congrArg (fun m : CurvedMor B B => m.f₀ y.val) k)
