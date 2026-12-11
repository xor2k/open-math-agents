import OMAStatements.S_mo_141021
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

namespace OMA.Mo141021Proof

open OMA.S_mo_141021

private lemma action_zero {G A : Type*} [Group G] [AddCommGroup A]
    (a : GaloisAction G A) (g : G) : a.act g 0 = 0 := by
  have h := a.map_add g 0 0
  rw [add_zero] at h
  exact add_left_cancel (show a.act g 0 + a.act g 0 = a.act g 0 + 0 by simpa using h.symm)

private lemma kernel {N P G : Type*} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (n : N) : E.q (E.i n) = 1 :=
  (E.exact _).2 ⟨n, rfl⟩

private lemma conjugate {N P G : Type*} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (p : P) (n : N) : ∃! n', IsConjIn E p n n' := by
  obtain ⟨m, hm⟩ := (E.exact (p * E.i n * p⁻¹)).1 (by simp [kernel])
  exact ⟨m, hm, fun x hx => E.inj (hx.trans hm.symm)⟩

private lemma factor {N P G : Type*} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) {p u : P} (h : E.q p = E.q u) :
    ∃ n, p = E.i n * u := by
  obtain ⟨n, hn⟩ := (E.exact (p * u⁻¹)).1 (by simp [h])
  exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩

private lemma commute_conj {N P G : Type*} [Group N] [Group P] [Group G]
    {E : ShortExactSeq N P G} {p : P} {n m : N} (h : IsConjIn E p n m) :
    p * E.i n = E.i m * p := by
  change E.i m = p * E.i n * p⁻¹ at h
  rw [h, inv_mul_cancel_right]

private lemma fiber_conj {N P G A : Type*} [Group N] [Group P] [Group G] [AddCommGroup A]
    (E : ShortExactSeq N P G) (s : G →* P) (hs : ∀ g, E.q (s g) = g)
    (F : EtaleCoverFiber E s A) (g : G) (p : P) (n m : N)
    (hpg : E.q p = g) (hc : IsConjIn E p n m) :
    F.pi m = F.alpha.act g (F.pi n) := by
  obtain ⟨d, hd⟩ := factor E (hpg.trans (hs g).symm)
  have h := congrArg (fun u => F.piAct u 0) (commute_conj hc)
  simp only [F.piAct_mul, F.piAct_geom, zero_add, hd, F.piAct_sec, action_zero] at h
  rw [add_comm (F.alpha.act g (F.pi n))] at h
  exact (add_left_cancel h).symm

private theorem partOne : Part1 := by
  intro N P G _ _ _ E s hs
  refine ⟨conjugate E, ?_, ?_⟩
  · intro A _ F
    refine ⟨fiber_conj E s hs F, ?_⟩
    intro s' hs' g n n₁ n₂ h₁ h₂
    exact (fiber_conj E s hs F g _ _ _ (hs g) h₁).trans
      (fiber_conj E s hs F g _ _ _ (hs' g) h₂).symm
  · intro A _ alpha pi hpi hzero
    constructor
    · intro hc
      have hf (p : P) : ∃ n, p = E.i n * s (E.q p) := factor E (hs (E.q p)).symm
      let d (p : P) : N := Classical.choose (hf p)
      have hd (p : P) : p = E.i (d p) * s (E.q p) := Classical.choose_spec (hf p)
      have unique {p : P} {n : N} {g : G} (h : p = E.i n * s g) :
          E.q p = g ∧ d p = n := by
        have hq : E.q p = g := by rw [h, map_mul, kernel, one_mul, hs]
        refine ⟨hq, E.inj (mul_right_cancel (b := s g) ?_)⟩
        rw [← h, ← hq]
        exact (hd p).symm
      let act (p : P) (x : A) := alpha.act (E.q p) x + pi (d p)
      refine ⟨act, ?_, ?_, ?_, ?_⟩
      · intro x
        obtain ⟨hq, hn⟩ := unique (p := 1) (n := 1) (g := 1) (by simp)
        simp [act, hq, hn, alpha.map_one, hzero]
      · intro p₁ p₂ x
        obtain ⟨m, hm, _⟩ := conjugate E (s (E.q p₁)) (d p₂)
        have h : p₁ * p₂ = E.i (d p₁ * m) * s (E.q p₁ * E.q p₂) := by
          calc
            p₁ * p₂ = (E.i (d p₁) * s (E.q p₁)) * (E.i (d p₂) * s (E.q p₂)) :=
              congrArg₂ (· * ·) (hd p₁) (hd p₂)
            _ = E.i (d p₁) * (s (E.q p₁) * E.i (d p₂)) * s (E.q p₂) := by
              simp only [mul_assoc]
            _ = E.i (d p₁ * m) * s (E.q p₁ * E.q p₂) := by
              rw [commute_conj hm]
              simp only [map_mul, mul_assoc]
        obtain ⟨hq, hn⟩ := unique h
        have hp := hc (E.q p₁) (d p₂) m hm
        simp only [act, hq, hn, alpha.map_mul, hpi, hp, alpha.map_add]
        abel
      · intro n x
        obtain ⟨hq, hn⟩ := unique (p := E.i n) (n := n) (g := 1) (by simp)
        simp [act, hq, hn, alpha.map_one]
      · intro g x
        obtain ⟨hq, hn⟩ := unique (p := s g) (n := 1) (g := g) (by simp)
        simp [act, hq, hn, hzero]
    · rintro ⟨act, h₁, hm, hg, hs'⟩ g n m h
      let F : EtaleCoverFiber E s A := ⟨alpha, pi, hpi, hzero, act, h₁, hm, hg, hs'⟩
      exact fiber_conj E s hs F g (s g) n m (hs g) h

private lemma limit_ext {N P G : Type*} [Group N] [Group P] [Group G]
    {E : ShortExactSeq N P G} {s : G →* P} {T : TateSystem E s}
    {x y : TateLimit T} (h : ∀ k, x.val k = y.val k) : x = y := by
  cases x
  cases y
  exact TateLimit.mk.injEq .. |>.mpr (funext h)

private theorem partTwo : Part2 := by
  intro N P G _ _ _ E s T hs
  have equivariance (g : G) (p : P) (n m : N) (hp : E.q p = g)
      (hm : IsConjIn E p n m) : tatePi T m = tateAlpha T g (tatePi T n) :=
    limit_ext fun k => by
      let _ := T.instAdd k
      exact fiber_conj E s hs (T.fiber k) g p n m hp hm
  refine ⟨?_, ?_, ?_, equivariance, ?_, ?_⟩
  · intro g x y
    exact limit_ext fun k => by
      let _ := T.instAdd k
      exact (T.fiber k).alpha.map_add g (x.val k) (y.val k)
  · intro x
    exact limit_ext fun k => by
      let _ := T.instAdd k
      exact (T.fiber k).alpha.map_one (x.val k)
  · intro g h x
    exact limit_ext fun k => by
      let _ := T.instAdd k
      exact (T.fiber k).alpha.map_mul g h (x.val k)
  · intro surj rho hr g x
    obtain ⟨n, rfl⟩ := surj x
    obtain ⟨m, hm, _⟩ := conjugate E (s g) n
    exact (hr g n m hm).trans (equivariance g (s g) n m (hs g) hm)
  · intro s' hs' g h c d e hc hd he
    obtain ⟨m, hm, _⟩ := conjugate E (s g) d
    have hc' : s' g = E.i c * s g := by
      change E.i c = s' g * (s g)⁻¹ at hc
      rw [hc, inv_mul_cancel_right]
    change E.i d = s' h * (s h)⁻¹ at hd
    change E.i m = s g * E.i d * (s g)⁻¹ at hm
    have he' : e = c * m := by
      apply E.inj
      rw [he, map_mul, map_mul, map_mul, hm, hd, hc']
      group
    have hmul : tatePi T (c * m) = tateAdd T (tatePi T c) (tatePi T m) :=
      limit_ext fun k => by
        let _ := T.instAdd k
        exact (T.fiber k).pi_mul c m
    rw [he', hmul, equivariance g (s g) d m (hs g) hm]

private inductive C2
  | id
  | flip

private def c2mul : C2 → C2 → C2
  | .id, g => g
  | .flip, .id => .flip
  | .flip, .flip => .id

private instance : Group C2 where
  mul := c2mul
  one := .id
  inv := id
  mul_assoc g h k := by cases g <;> cases h <;> cases k <;> rfl
  one_mul g := by cases g <;> rfl
  mul_one g := by cases g <;> rfl
  inv_mul_cancel g := by cases g <;> rfl

private def reflect {A : Type*} [AddCommGroup A] (g : C2) (x : A × A) : A × A :=
  match g with
  | .id => x
  | .flip => (x.1, -x.2)

private lemma reflect_add {A : Type*} [AddCommGroup A] (g : C2) (x y : A × A) :
    reflect g (x + y) = reflect g x + reflect g y := by
  cases g
  · rfl
  · exact Prod.ext rfl (neg_add _ _)

private lemma reflect_mul {A : Type*} [AddCommGroup A] (g h : C2) (x : A × A) :
    reflect (g * h) x = reflect g (reflect h x) := by
  cases g <;> cases h
  · rfl
  · rfl
  · rfl
  · exact Prod.ext rfl (neg_neg _).symm

private def reflection (A : Type*) [AddCommGroup A] :
    C2 →* MulAut (Multiplicative (A × A)) where
  toFun g :=
    { toFun := reflect g
      invFun := reflect g
      left_inv := fun x => (reflect_mul g g x).symm.trans (by cases g <;> rfl)
      right_inv := fun x => (reflect_mul g g x).symm.trans (by cases g <;> rfl)
      map_mul' := reflect_add g }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change reflect C2.id x.toAdd = x.toAdd
    rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    exact reflect_mul g h x

private def both {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    A × A →+ B × B where
  toFun x := (f x.1, f x.2)
  map_zero' := Prod.ext (map_zero f) (map_zero f)
  map_add' x y := Prod.ext (map_add f x.1 y.1) (map_add f x.2 y.2)

private lemma both_reflect {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : C2) (x : A × A) :
    both f (reflect g x) = reflect g (both f x) := by
  cases g
  · rfl
  · exact Prod.ext rfl (map_neg f _)

private def pairEquiv (m : Nat) [NeZero m] : ModPair m ≃ ZMod m × ZMod m :=
  (show ModPair m ≃ Fin m × Fin m from
    { toFun := fun a => (⟨a.x, a.hx⟩, ⟨a.y, a.hy⟩)
      invFun := fun p => ⟨p.1.val, p.2.val, p.1.isLt, p.2.isLt⟩
      left_inv := by rintro ⟨x, y, hx, hy⟩; rfl
      right_inv := by rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; rfl }).trans
    (Equiv.prodCongr (ZMod.finEquiv m).toEquiv (ZMod.finEquiv m).toEquiv)

private noncomputable instance (m : Nat) [NeZero m] : AddCommGroup (ModPair m) :=
  (pairEquiv m).addCommGroup

private noncomputable def pairIso (m : Nat) [NeZero m] : ModPair m ≃+ ZMod m × ZMod m :=
  { pairEquiv m with
    map_add' := fun _ _ => (pairEquiv m).apply_symm_apply _ }

private def reduce (l k : Nat) : ZMod (l ^ (k + 1)) →+* ZMod (l ^ k) :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) _

private def compatible (l : Nat) : AddSubgroup (∀ k : Nat, ZMod (l ^ k)) where
  carrier := {u | ∀ k, reduce l k (u (k + 1)) = u k}
  zero_mem' k := map_zero (reduce l k)
  add_mem' {u v} hu hv k := by
    change reduce l k (u (k + 1) + v (k + 1)) = u k + v k
    rw [map_add, hu k, hv k]
  neg_mem' {u} hu k := by
    change reduce l k (-(u (k + 1))) = -(u k)
    rw [map_neg, hu k]

private def evaluate (l k : Nat) : compatible l →+ ZMod (l ^ k) where
  toFun u := u.val k
  map_zero' := rfl
  map_add' _ _ := rfl

private def limitOne (l : Nat) : compatible l :=
  ⟨fun _ => 1, fun k => map_one (reduce l k)⟩

private def semidirectExact {N : Type*} [Group N] (phi : C2 →* MulAut N) :
    ShortExactSeq N (SemidirectProduct N C2 phi) C2 where
  i := SemidirectProduct.inl
  q := SemidirectProduct.rightHom
  inj := SemidirectProduct.inl_injective
  surj := SemidirectProduct.rightHom_surjective
  exact p := by
    constructor
    · intro h
      exact ⟨p.left, SemidirectProduct.ext rfl h.symm⟩
    · rintro ⟨n, rfl⟩
      exact SemidirectProduct.rightHom_inl n

private def sectionFromInvolution {P : Type*} [Group P] (u : P) (hu : u * u = 1) :
    C2 →* P where
  toFun g := match g with | .id => 1 | .flip => u
  map_one' := rfl
  map_mul' g h := by
    cases g <;> cases h
    · exact (one_mul (1 : P)).symm
    · exact (one_mul u).symm
    · exact (mul_one u).symm
    · exact hu.symm

private noncomputable def fiberOf {A : Type*} [AddCommGroup A]
    (m : Nat) [NeZero m] (f : A →+ ZMod m) :
    EtaleCoverFiber (semidirectExact (reflection A)) SemidirectProduct.inr (ModPair m) := by
  let e := pairIso m
  let ev := both f
  refine
    { alpha :=
        { act := fun g x => e.symm (reflect g (e x))
          map_add := ?_
          map_one := ?_
          map_mul := ?_ }
      pi := fun n => e.symm (ev n.toAdd)
      pi_mul := ?_
      pi_one := ?_
      piAct := fun p x => e.symm (reflect p.right (e x) + ev p.left.toAdd)
      piAct_one := ?_
      piAct_mul := ?_
      piAct_geom := ?_
      piAct_sec := ?_ }
  · intro g x y
    simp only [map_add, reflect_add]
  · intro x
    exact e.symm_apply_apply x
  · intro g h x
    simp only [reflect_mul, AddEquiv.apply_symm_apply]
  · intro n n'
    change e.symm (ev (n.toAdd + n'.toAdd)) = _
    simp only [map_add]
  · change e.symm (ev 0) = 0
    rw [map_zero, map_zero]
  · intro x
    change e.symm (e x + ev 0) = x
    simp
  · intro p q x
    have hh : (p * q).left.toAdd =
        p.left.toAdd + reflect p.right q.left.toAdd := SemidirectProduct.mul_left p q
    change e.symm (reflect (p.right * q.right) (e x) + ev (p * q).left.toAdd) =
      e.symm (reflect p.right (e (e.symm (reflect q.right (e x) + ev q.left.toAdd))) +
        ev p.left.toAdd)
    rw [hh, AddEquiv.apply_symm_apply, reflect_mul, reflect_add, map_add ev]
    rw [show ev (reflect p.right q.left.toAdd) = reflect p.right (ev q.left.toAdd)
      from both_reflect f _ _]
    exact congrArg e.symm ((add_assoc _ _ _).symm.trans (add_right_comm _ _ _))
  · intro n x
    change e.symm (e x + ev n.toAdd) = x + e.symm (ev n.toAdd)
    simp
  · intro g x
    change e.symm (reflect g (e x) + ev 0) = _
    rw [map_zero, add_zero]

private noncomputable def transition (l k : Nat) [NeZero l] :
    ModPair (l ^ (k + 1)) →+ ModPair (l ^ k) :=
  (pairIso (l ^ k)).symm.toAddMonoidHom.comp
    ((both (reduce l k).toAddMonoidHom).comp (pairIso (l ^ (k + 1))).toAddMonoidHom)

private noncomputable def tateSystem (l : Nat) [NeZero l] :
    TateSystem (semidirectExact (reflection (compatible l))) SemidirectProduct.inr where
  A k := ModPair (l ^ k)
  instAdd _ := inferInstance
  fiber k := fiberOf _ (evaluate l k)
  proj k := transition l k
  proj_add k := map_add (transition l k)
  proj_alpha k g x := by
    let e := pairIso (l ^ k)
    let e' := pairIso (l ^ (k + 1))
    let r := both (reduce l k).toAddMonoidHom
    change e.symm (r (e' (e'.symm (reflect g (e' x))))) =
      e.symm (reflect g (e (e.symm (r (e' x)))))
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, both_reflect]
  proj_pi k n := by
    let e := pairIso (l ^ k)
    let e' := pairIso (l ^ (k + 1))
    change e.symm (both (reduce l k).toAddMonoidHom
      (e' (e'.symm (both (evaluate l (k + 1)) n.toAdd)))) =
        e.symm (both (evaluate l k) n.toAdd)
    rw [AddEquiv.apply_symm_apply]
    exact congrArg e.symm (Prod.ext (n.toAdd.1.property k) (n.toAdd.2.property k))

private lemma encode_tatePi (l : Nat) [NeZero l]
    (k : Nat) (n : Multiplicative (compatible l × compatible l)) :
    pairIso (l ^ k) ((tatePi (tateSystem l) n).val k) = both (evaluate l k) n.toAdd :=
  (pairIso (l ^ k)).apply_symm_apply _

private lemma encode_tateAlpha (l : Nat) [NeZero l]
    (k : Nat) (g : C2) (t : TateLimit (tateSystem l)) :
    pairIso (l ^ k) ((tateAlpha (tateSystem l) g t).val k) =
      reflect g (pairIso (l ^ k) (t.val k)) :=
  (pairIso (l ^ k)).apply_symm_apply _

private lemma tate_surj (l : Nat) [NeZero l] :
    Function.Surjective (tatePi (tateSystem l)) := by
  intro t
  let z k := pairIso (l ^ k) (t.val k)
  have hz (k : Nat) : both (reduce l k).toAddMonoidHom (z (k + 1)) = z k := by
    have h := congrArg (pairIso (l ^ k)) (t.compat k)
    change pairIso (l ^ k) ((pairIso (l ^ k)).symm
      (both (reduce l k).toAddMonoidHom (z (k + 1)))) = z k at h
    simpa only [AddEquiv.apply_symm_apply] using h
  let a : compatible l := ⟨fun k => (z k).1, fun k => congrArg Prod.fst (hz k)⟩
  let b : compatible l := ⟨fun k => (z k).2, fun k => congrArg Prod.snd (hz k)⟩
  refine ⟨Multiplicative.ofAdd (a, b), limit_ext fun k => ?_⟩
  apply (pairIso (l ^ k)).injective
  rw [encode_tatePi]
  exact Prod.ext rfl rfl

private lemma zmod_one_ne_zero (m : Nat) (hm : 3 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have h' : ((1 : Nat) : ZMod m).val = ((0 : Nat) : ZMod m).val := by
    simpa only [Nat.cast_one, Nat.cast_zero] using congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.zero_mod] at h'
  omega

private lemma zmod_neg_one_ne_one (m : Nat) (hm : 3 ≤ m) : (-1 : ZMod m) ≠ 1 := by
  cases m with
  | zero => omega
  | succ m =>
    intro h
    have h' := congrArg ZMod.val h
    change (-1 : ZMod m.succ).val = ((1 : Nat) : ZMod m.succ).val at h'
    rw [ZMod.val_neg_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h'
    omega

private theorem partThree : Part3 := by
  intro l hl
  let _ : NeZero l := ⟨by omega⟩
  let L := compatible l
  let N := Multiplicative (L × L)
  let phi := reflection L
  let P := SemidirectProduct N C2 phi
  let E := semidirectExact phi
  let s₀ : C2 →* P := SemidirectProduct.inr
  let c : N := Multiplicative.ofAdd (0, limitOne l)
  let u : P := ⟨c, .flip⟩
  have hu : u * u = 1 := by
    apply SemidirectProduct.ext
    · change ((0, limitOne l) : L × L) + (0, -limitOne l) = 0
      exact Prod.ext (zero_add _) (add_neg_cancel _)
    · rfl
  let s₁ := sectionFromInvolution u hu
  let T := tateSystem l
  have hs₀ (g : C2) : E.q (s₀ g) = g := rfl
  have hs₁ (g : C2) : E.q (s₁ g) = g := by cases g <;> rfl
  have hc : tatePi T c ≠ tatePi T 1 := by
    intro h
    have h' := congrArg (fun t : TateLimit T => (pairIso (l ^ 1) (t.val 1)).2) h
    change (pairIso (l ^ 1) ((tatePi (tateSystem l) c).val 1)).2 =
      (pairIso (l ^ 1) ((tatePi (tateSystem l) 1).val 1)).2 at h'
    rw [encode_tatePi, encode_tatePi] at h'
    exact zmod_one_ne_zero (l ^ 1) (by simpa using hl) (show (1 : ZMod (l ^ 1)) = 0 from h')
  have hu' : u = E.i c * s₀ C2.flip := by
    apply SemidirectProduct.ext
    · change c = c * (1 : N)
      exact (mul_one c).symm
    · rfl
  refine ⟨N, P, C2, inferInstance, inferInstance, inferInstance, E, s₀, s₁, T,
    hs₀, hs₁, fun _ => rfl, tate_surj l, ?_, ?_, ?_⟩
  · refine ⟨C2.flip, ?_, c, ?_, hc⟩
    · intro h
      have h' : (1 : N) = c := congrArg SemidirectProduct.left h
      exact hc (congrArg (tatePi T) h'.symm)
    · change E.i c = u * (s₀ C2.flip)⁻¹
      rw [hu', mul_inv_cancel_right]
  · refine ⟨C2.flip, tatePi T c, ?_⟩
    intro h
    have h' := congrArg (fun t : TateLimit T => (pairIso (l ^ 1) (t.val 1)).2) h
    change (pairIso (l ^ 1) ((tateAlpha (tateSystem l) C2.flip
      (tatePi (tateSystem l) c)).val 1)).2 =
        (pairIso (l ^ 1) ((tatePi (tateSystem l) c).val 1)).2 at h'
    rw [encode_tateAlpha, encode_tatePi] at h'
    exact zmod_neg_one_ne_one (l ^ 1) (by simpa using hl)
      (show (-1 : ZMod (l ^ 1)) = 1 from h')
  · intro g n n₀ n₁ h₀ h₁
    have h := (partTwo E s₀ T hs₀).2.2.2.1
    exact ⟨h g (s₀ g) n n₀ (hs₀ g) h₀, h g (s₁ g) n n₁ (hs₁ g) h₁⟩

end OMA.Mo141021Proof

theorem OMA.solution : type_of% @OMA.S_mo_141021.main :=
  ⟨OMA.Mo141021Proof.partOne, OMA.Mo141021Proof.partTwo, OMA.Mo141021Proof.partThree⟩
