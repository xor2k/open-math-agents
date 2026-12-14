import OMAStatements.S_mo_443122
import Mathlib.Tactic.Abel
import Mathlib.SetTheory.Cardinal.Order

open OMA.S_mo_443122 FreeAbelianGroup

namespace QuadraticHelpers

variable {A B I : Type*} [AddCommGroup A] [AddCommGroup B]

lemma quadExt {p q : QuadMap A B} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p
  cases q
  rw [QuadMap.mk.injEq]
  exact funext h

lemma polar (u : AbelianThreeCocycle A B) (x y : A) :
    u.c (x+y) (x+y) - u.c x x - u.c y y = u.c x y + u.c y x := by
  have a := u.hex₁ x y (x+y)
  have b := u.hex₂ x x y
  have c := u.hex₂ y x y
  have d := u.cocycle x y x y
  rw [add_comm y x] at d
  grind

lemma symAdd (u : AbelianThreeCocycle A B) (x y z : A) :
    u.c (x+y) z + u.c z (x+y) =
      (u.c x z + u.c z x) + (u.c y z + u.c z y) := by
  have a := u.hex₁ x y z
  have b := u.hex₂ z x y
  grind

def traceHom : AbelianThreeCocycle A B →+ QuadMap A B where
  toFun u :=
    { toFun := fun x => u.c x x
      map_neg' := by
        intro x
        have a := polar u (-x) x
        have b := symAdd u (-x) x x
        have c := symAdd u 0 0 x
        have d := polar u 0 x
        simp only [neg_add_cancel, zero_add] at a b c d
        grind
      cross_add_left' := by
        intro x y z
        rw [polar, polar, polar, symAdd] }
  map_zero' := quadExt fun _ => rfl
  map_add' _ _ := quadExt fun _ => rfl

def traceQuot : AbelianH3 A B →+ QuadMap A B :=
  QuotientAddGroup.lift _ traceHom (by
    rintro _ ⟨f, rfl⟩
    apply quadExt
    intro x
    exact sub_self (f x x))

lemma freeExt {f g : FreeAbelianGroup I →+ B}
    (h : ∀ i, f (of i) = g (of i)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of i => exact h i
  | neg i ih => rw [map_neg, map_neg, ih]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

noncomputable def descend (q : QuadMap A B) : WhiteheadGamma A →+ B :=
  QuotientAddGroup.lift _ (lift q.toFun) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro g (⟨x, rfl⟩ | ⟨x, y, z, rfl⟩)
    · simp [AddMonoidHom.mem_ker, q.map_neg']
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_sub, lift_apply_of]
      have h := q.cross_add_left' x y z
      grind)

lemma descOf (q : QuadMap A B) (x : A) :
    descend q (whiteheadMk x) = q.toFun x :=
  lift_apply_of q.toFun x

def restrictQ (f : WhiteheadGamma A →+ B) : QuadMap A B :=
  let g := f.comp (QuotientAddGroup.mk' (whiteheadRel A))
  have kill : ∀ a ∈ whiteheadRel A, g a = 0 := by
    intro a ha
    change f (QuotientAddGroup.mk a) = 0
    rw [(QuotientAddGroup.eq_zero_iff a).mpr ha, map_zero]
  { toFun := fun x => g (of x)
    map_neg' := by
      intro x
      have h := kill (of (-x) - of x) (AddSubgroup.subset_closure (Or.inl ⟨x, rfl⟩))
      rwa [map_sub, sub_eq_zero] at h
    cross_add_left' := by
      intro x y z
      have h := kill (of (x+y+z) - of (x+y) - of (x+z) - of (y+z) + of x + of y + of z)
        (AddSubgroup.subset_closure (Or.inr ⟨x,y,z,rfl⟩))
      simp only [map_add, map_sub] at h
      grind }

noncomputable def universal : (WhiteheadGamma A →+ B) ≃+ QuadMap A B where
  toFun := restrictQ
  invFun := descend
  left_inv f := by
    have h : (descend (restrictQ f)).comp (QuotientAddGroup.mk' (whiteheadRel A)) =
        f.comp (QuotientAddGroup.mk' (whiteheadRel A)) :=
      freeExt fun x => descOf (restrictQ f) x
    apply AddMonoidHom.ext
    intro a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (whiteheadRel A) a
    exact DFunLike.congr_fun h b
  right_inv q := quadExt (descOf q)
  map_add' _ _ := quadExt fun _ => rfl

lemma extendEq (f g : FreeAbelianGroup I → B)
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y)
    (h : ∀ i, f (of i) = g (of i)) (x : FreeAbelianGroup I) : f x = g x :=
  DFunLike.congr_fun
    (freeExt (f := AddMonoidHom.mk' f hf) (g := AddMonoidHom.mk' g hg) h) x

lemma realize (q : QuadMap (FreeAbelianGroup I) B) :
    ∃ z : AbelianThreeCocycle (FreeAbelianGroup I) B, ∀ x, z.c x x = q.toFun x := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let b := fun x y => q.toFun (x+y) - q.toFun x - q.toFun y
  have sym : ∀ x y, b x y = b y x := by
    intro x y
    dsimp [b]
    rw [add_comm x y, sub_right_comm]
  have addL : ∀ x y z, b (x+y) z = b x z + b y z := q.cross_add_left'
  have diag (x) : b x x = q.toFun x + q.toFun x := by
    have a := addL (-x) x x
    have d := addL 0 0 x
    simp only [b, neg_add_cancel, zero_add, q.map_neg'] at a d
    grind
  let t (i j : I) := if i = j then q.toFun (of i) else if i < j then b (of i) (of j) else 0
  let c : FreeAbelianGroup I →+ FreeAbelianGroup I →+ B := lift fun i => lift (t i)
  have gen (i j : I) : c (of i) (of j) = t i j := by
    simp [c]
  have onBasis (i j : I) : c (of i) (of j) + c (of j) (of i) = b (of i) (of j) := by
    rw [gen, gen]
    rcases lt_trichotomy i j with h | h | h
    · simp [t, h.ne, h.ne', h, h.not_gt]
    · subst j
      simp [t, diag]
    · simp [t, h.ne, h.ne', h, h.not_gt, sym (of j) (of i)]
  let s := fun x y => c x y + c y x
  have sa : ∀ x y z, s (x+y) z = s x z + s y z := by
    intro x y z
    simp only [s, map_add, AddMonoidHom.add_apply]
    abel
  have sb (x y) : s x y = b x y := by
    refine extendEq (fun a => s a y) (fun a => b a y)
      (fun a d => sa a d y) (fun a d => addL a d y) ?_ x
    intro i
    rw [show s (of i) y = s y (of i) from add_comm _ _, sym]
    exact extendEq (fun a => s a (of i)) (fun a => b a (of i))
      (fun a d => sa a d _) (fun a d => addL a d _) (fun j => onBasis j i) y
  refine ⟨{ h := fun _ _ _ => 0
            c := fun x y => c x y
            cocycle := by intros; simp
            hex₁ := by intros; simp [map_add]
            hex₂ := by intros; simp [map_add] }, ?_⟩
  intro x
  change c x x = q.toFun x
  induction x using FreeAbelianGroup.induction_on with
  | zero =>
    have h := addL 0 0 0
    simp [b] at h
    simp [h]
  | of i => simp [gen, t]
  | neg i ih => simp [ih, q.map_neg']
  | add x y hx hy =>
    have h := sb x y
    dsimp [s, b] at h
    simp only [map_add, AddMonoidHom.add_apply]
    grind

end QuadraticHelpers

open QuadraticHelpers

theorem OMA.solution : type_of% @OMA.S_mo_443122.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _
    exact ⟨universal, fun _ _ => rfl⟩
  · intro A B _ _
    exact ⟨traceQuot, fun _ _ => rfl, polar⟩
  · intro I B _ q
    exact realize q
