import OMAStatements.S_mo_319308
import Mathlib

open OMA.S_mo_319308

namespace BundleProof

variable {S : CDGA} {M N : DGModule S}

lemma idem {A : Type} (z : A) (op : A → A → A) (inv : A → A)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (unit : ∀ a, op z a = a) (cancel : ∀ a, op (inv a) a = z)
    {x : A} (h : x = op x x) : x = z := by
  calc
    x = op (op (inv x) x) x := by rw [cancel, unit]
    _ = z := by rw [assoc, ← h, cancel]

lemma sz (S : CDGA) {x : S.carrier} (h : x = S.add x x) : x = S.zero :=
  idem _ _ _ S.add_assoc S.zero_add S.neg_add_cancel h

lemma mz (M : DGModule S) {x : M.carrier} (h : x = M.add x x) : x = M.zero :=
  idem _ _ _ M.add_assoc M.zero_add M.neg_add_cancel h

lemma zm (S : CDGA) (a : S.carrier) : S.mul S.zero a = S.zero :=
  sz S (by rw [← S.right_distrib, S.zero_add])

lemma mzero (S : CDGA) (a : S.carrier) : S.mul a S.zero = S.zero :=
  sz S (by rw [← S.left_distrib, S.zero_add])

lemma dz (S : CDGA) : S.d S.zero = S.zero :=
  sz S (by rw [← S.d_add, S.zero_add])

lemma du (S : CDGA) : S.d S.one = S.zero :=
  sz S (by simpa only [S.one_mul, S.mul_one, S.eps_one] using S.leibniz S.one S.one)

lemma zs (M : DGModule S) (x : M.carrier) : M.smul S.zero x = M.zero :=
  mz M (by rw [← M.add_smul, S.zero_add])

lemma smz (M : DGModule S) (a : S.carrier) : M.smul a M.zero = M.zero :=
  mz M (by rw [← M.smul_add, M.zero_add])

lemma negUnique (M : DGModule S) {x y : M.carrier} (h : M.add x y = M.zero) :
    x = M.neg y := by
  calc
    x = M.add x (M.add y (M.neg y)) := by
      rw [M.add_comm y, M.neg_add_cancel, M.add_zero]
    _ = M.neg y := by rw [← M.add_assoc, h, M.zero_add]

lemma cycles (f : DGModHom M N) {n : Nat} {x : M.carrier} (h : IsModCocycle M n x) :
    IsModCocycle N n (f.toFun x) := by
  refine ⟨f.map_homog _ _ h.1, ?_⟩
  rw [← f.map_d, h.2]
  exact mz N (by rw [← f.map_add, M.zero_add])

lemma boundaries (f : DGModHom M N) {n : Nat} {x : M.carrier}
    (h : IsModCoboundary M n x) : IsModCoboundary N n (f.toFun x) := by
  refine ⟨f.map_homog _ _ h.1, ?_⟩
  rcases h.2 with ⟨hn, rfl⟩ | ⟨k, hn, y, hy, rfl⟩
  · exact .inl ⟨hn, mz N (by rw [← f.map_add, M.zero_add])⟩
  · exact .inr ⟨k, hn, f.toFun y, f.map_homog _ _ hy, (f.map_d y).symm⟩

lemma classes (f : DGModHom M N) {n : Nat} {x y : M.carrier}
    (h : ModCohomologous M n x y) : ModCohomologous N n (f.toFun x) (f.toFun y) := by
  have b := boundaries f h.2.2
  have hn : f.toFun (M.neg y) = N.neg (f.toFun y) := by
    apply negUnique
    rw [← f.map_add, M.neg_add_cancel]
    exact mz N (by rw [← f.map_add, M.zero_add])
  rw [f.map_add, hn] at b
  exact ⟨cycles f h.1, cycles f h.2.1, b⟩

lemma sumB {n : Nat} {x y : M.carrier} (h : IsModCoboundary M n x)
    (g : IsModCoboundary M n y) : IsModCoboundary M n (M.add x y) := by
  refine ⟨M.add_homog _ _ _ h.1 g.1, ?_⟩
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨k, rfl, u, hu, rfl⟩
  · rw [M.zero_add]
    exact g.2
  · rcases g.2 with ⟨he, _⟩ | ⟨l, hl, v, hv, rfl⟩
    · contradiction
    cases Nat.succ.inj hl
    exact .inr ⟨k, rfl, M.add u v, M.add_homog _ _ _ hu hv, M.d_add _ _⟩

lemma actC {p q : Nat} {a : S.carrier} {x : M.carrier}
    (ha : IsCDGACocycle S p a) (hx : IsModCocycle M q x) :
    IsModCocycle M (p + q) (M.smul a x) := by
  exact ⟨M.smul_homog _ _ _ _ ha.1 hx.1, by
    rw [M.leibniz, ha.2, hx.2, zs, smz, M.zero_add]⟩

lemma actB {p q : Nat} {a : S.carrier} {x : M.carrier}
    (ha : IsCDGACoboundary S p a) (hx : IsModCocycle M q x) :
    IsModCoboundary M (p + q) (M.smul a x) := by
  refine ⟨M.smul_homog _ _ _ _ ha.1 hx.1, ?_⟩
  rcases ha.2 with ⟨rfl, rfl⟩ | ⟨k, rfl, u, hu, rfl⟩
  · rw [zs, Nat.zero_add]
    cases q with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ k => exact .inr ⟨k, rfl, M.zero, M.zero_homog _, mz M (by rw [← M.d_add, M.zero_add])⟩
  · exact .inr ⟨k + q, by omega, M.smul u x, M.smul_homog _ _ _ _ hu hx.1,
      by rw [M.leibniz, hx.2, smz, M.add_zero]⟩

lemma epsH {p : Nat} {a : S.carrier} (ha : S.IsHomog p a) :
    S.IsHomog p (S.eps a) := by
  rcases show p % 2 = 0 ∨ p % 2 = 1 by omega with h | h
  · rw [S.eps_homog_even _ _ h ha]
    exact ha
  · rw [S.eps_homog_odd _ _ h ha]
    exact S.neg_homog _ _ ha

lemma actB' {p q : Nat} {a : S.carrier} {x : M.carrier}
    (ha : IsCDGACocycle S p a) (hx : IsModCoboundary M q x) :
    IsModCoboundary M (p + q) (M.smul a x) := by
  refine ⟨M.smul_homog _ _ _ _ ha.1 hx.1, ?_⟩
  rcases hx.2 with ⟨rfl, rfl⟩ | ⟨k, rfl, u, hu, rfl⟩
  · rw [smz]
    cases p with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ k => exact .inr ⟨k, rfl, M.zero, M.zero_homog _, mz M (by rw [← M.d_add, M.zero_add])⟩
  · have nz : S.neg S.zero = S.zero := by
      simpa only [S.add_zero] using S.neg_add_cancel S.zero
    exact .inr ⟨p + k, rfl, M.smul (S.eps a) u, M.smul_homog _ _ _ _ (epsH ha.1) hu,
      by rw [M.leibniz, S.d_eps, ha.2, S.eps_zero, nz, zs, M.zero_add, S.eps_invol]⟩

lemma action (S : CDGA) (M : DGModule S) (p q : Nat) (a b : S.carrier) (x y : M.carrier)
    (h : CDGACohomologous S p a b) (g : ModCohomologous M q x y) :
    ModCohomologous M (p + q) (M.smul a x) (M.smul b y) := by
  have t := sumB (actB h.2.2 g.1) (actB' h.2.1 g.2.2)
  have hn : M.smul b (M.neg y) = M.neg (M.smul b y) := by
    apply negUnique
    rw [← M.smul_add, M.neg_add_cancel, smz]
  rw [M.add_smul, M.smul_add, hn, M.add_assoc, ← M.add_assoc (M.smul (S.neg b) x),
    ← M.add_smul, S.neg_add_cancel, zs, M.zero_add] at t
  exact ⟨actC h.1 g.1, actC h.2.1 g.2.1, t⟩

lemma square {e : S.carrier} (h : S.d e = S.zero) (x : S.carrier × S.carrier) :
    twistedS1Diff S e (twistedS1Diff S e x) = (S.zero, S.zero) := by
  simp only [twistedS1Diff, S.d_add, S.d_sq, S.zero_add, S.leibniz, h, mzero,
    S.add_zero, S.d_eps, ← S.right_distrib, S.neg_add_cancel, zm]

lemma criterion (S : CDGA) (e : S.carrier) :
    (∀ x, twistedS1Diff S e (twistedS1Diff S e x) = (S.zero, S.zero)) ↔ S.d e = S.zero := by
  refine ⟨fun h => ?_, square⟩
  simpa only [twistedS1Diff, dz, du, S.eps_one, S.one_mul, S.zero_add,
    S.eps_zero, zm, S.add_zero] using congrArg Prod.fst (h (S.zero, S.one))

lemma swap (S : CDGA) (a b c d : S.carrier) :
    S.add (S.add a b) (S.add c d) = S.add (S.add a c) (S.add b d) := by
  rw [S.add_assoc, ← S.add_assoc b, S.add_comm b c, S.add_assoc c, S.add_assoc]

def bundle (S : CDGA) (e : S.carrier) (he : S.IsHomog 2 e) (h : S.d e = S.zero) :
    DGModule S where
  carrier := S.carrier × S.carrier
  zero := (S.zero, S.zero)
  add x y := (S.add x.1 y.1, S.add x.2 y.2)
  neg x := (S.neg x.1, S.neg x.2)
  smul r x := (S.mul r x.1, S.mul r x.2)
  d := twistedS1Diff S e
  IsHomog := twistedS1Homog S
  add_assoc := by intros; simp only [S.add_assoc]
  zero_add := by intros; simp only [S.zero_add]
  add_zero := by intros; simp only [S.add_zero]
  add_comm := by intros; simp only [S.add_comm]
  neg_add_cancel := by intros; simp only [S.neg_add_cancel]
  smul_add := by intros; simp only [S.left_distrib]
  add_smul := by intros; simp only [S.right_distrib]
  mul_smul := by intros; simp only [S.mul_assoc]
  one_smul := by intros; simp only [S.one_mul]
  d_add := by
    intros
    simp only [twistedS1Diff, S.d_add, S.eps_add, S.right_distrib]
    exact congrArg (fun z => (z, _)) (swap S _ _ _ _)
  d_sq := square h
  leibniz := by
    intros
    simp only [twistedS1Diff, S.leibniz, S.eps_mul, S.mul_assoc, S.left_distrib, S.add_assoc]
  zero_homog := by
    intro n
    refine ⟨S.zero_homog _, ?_⟩
    cases n with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ k => exact .inr ⟨k, rfl, S.zero_homog _⟩
  add_homog := by
    intro n x y hx hy
    refine ⟨S.add_homog _ _ _ hx.1 hy.1, ?_⟩
    rcases hx.2 with ⟨rfl, h0⟩ | ⟨k, rfl, hk⟩
    · simp only [h0, S.zero_add]
      simpa only using hy.2
    · rcases hy.2 with ⟨hf, _⟩ | ⟨l, hl, hy⟩
      · contradiction
      cases Nat.succ.inj hl
      exact .inr ⟨k, rfl, S.add_homog _ _ _ hk hy⟩
  neg_homog := by
    intro n x hx
    refine ⟨S.neg_homog _ _ hx.1, ?_⟩
    rcases hx.2 with ⟨rfl, h0⟩ | ⟨k, rfl, hk⟩
    · exact .inl ⟨rfl, by simpa only [h0, S.add_zero] using S.neg_add_cancel S.zero⟩
    · exact .inr ⟨k, rfl, S.neg_homog _ _ hk⟩
  smul_homog := by
    intro p q r x hr hx
    refine ⟨S.mul_homog _ _ _ _ hr hx.1, ?_⟩
    rcases hx.2 with ⟨rfl, h0⟩ | ⟨k, rfl, hk⟩
    · simp only [h0, mzero, Nat.add_zero]
      cases p with
      | zero => exact .inl ⟨rfl, trivial⟩
      | succ k => exact .inr ⟨k, rfl, S.zero_homog _⟩
    · exact .inr ⟨p + k, rfl, S.mul_homog _ _ _ _ hr hk⟩
  d_homog := by
    intro n x hx
    refine ⟨S.add_homog _ _ _ (S.d_homog _ _ hx.1) ?_, .inr ⟨n, rfl, ?_⟩⟩
    · rcases hx.2 with ⟨rfl, h0⟩ | ⟨k, rfl, hk⟩
      · rw [h0, S.eps_zero, zm]
        exact S.zero_homog _
      · exact S.mul_homog k 2 _ _ (epsH hk) he
    · rcases hx.2 with ⟨rfl, h0⟩ | ⟨k, rfl, hk⟩
      · change S.IsHomog 0 (S.d x.2)
        rw [h0, dz]
        exact S.zero_homog _
      · exact S.d_homog _ _ hk

lemma realizes (S : CDGA) (e : S.carrier) (he : S.IsHomog 2 e) (h : S.d e = S.zero) :
    IsTwistedS1Bundle S e (bundle S e he h) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

lemma gauge (S : CDGA) (a b : S.carrier) (ha : IsCDGACocycle S 2 a)
    (hb : IsCDGACocycle S 2 b) :
    (∃ c, S.IsHomog 1 c ∧ ∀ x, twistedS1Diff S b (gaugeMap S c x) =
      gaugeMap S c (twistedS1Diff S a x)) ↔ CDGACohomologous S 2 a b := by
  constructor
  · rintro ⟨c, hc, h⟩
    have t : S.add (S.d c) b = a := by
      simpa only [twistedS1Diff, gaugeMap, S.one_mul, S.zero_add, S.eps_one, dz,
        du, zm, S.add_zero] using congrArg Prod.fst (h (S.zero, S.one))
    refine ⟨ha, hb, S.add_homog _ _ _ ha.1 (S.neg_homog _ _ hb.1),
      .inr ⟨1, rfl, c, hc, ?_⟩⟩
    rw [← t, S.add_assoc, S.add_comm b, S.neg_add_cancel, S.add_zero]
  · intro h
    rcases h.2.2.2 with ⟨hf, _⟩ | ⟨k, hk, c, hc, hd⟩
    · contradiction
    have eq : S.add (S.d c) b = a := by
      rw [hd, S.add_assoc, S.neg_add_cancel, S.add_zero]
    have : k = 1 := by omega
    subst k
    refine ⟨c, hc, fun x => ?_⟩
    simp only [gaugeMap, twistedS1Diff, S.d_add, S.leibniz, S.add_assoc]
    rw [← S.left_distrib, eq, S.add_comm (S.mul (S.d x.2) c)]

def evenRing : CDGA where
  carrier := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  d := fun _ => 0
  eps := id
  IsHomog n a := n % 2 = 0 ∨ a = 0
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  eps_zero := rfl
  eps_one := rfl
  eps_add := by intros; rfl
  eps_mul := by intros; rfl
  eps_invol := by intros; rfl
  d_add := by intros; simp
  d_sq := by intros; rfl
  d_eps := by intros; simp
  leibniz := by intros; simp
  zero_homog := fun _ => .inr rfl
  one_homog := .inl rfl
  add_homog := by
    rintro n a b (h | rfl) (g | rfl) <;> simp_all
  neg_homog := by
    rintro n a (h | rfl) <;> simp_all
  mul_homog := by
    rintro p q a b (h | rfl) (g | rfl)
    · exact .inl (by omega)
    all_goals simp
  d_homog := fun _ _ _ => .inr rfl
  eps_homog_even := by intros; rfl
  eps_homog_odd := by
    rintro n a h (g | rfl)
    · omega
    · simp
  graded_comm := by
    rintro p q a b (h | rfl) _
    · rw [Nat.mul_mod, h]
      simp [mul_comm]
    · simp

def model (e : ℤ) := bundle evenRing e (.inl rfl) rfl

lemma exactTwo (m : (model 1).carrier) (hm : IsModCocycle (model 1) 2 m) :
    IsModCoboundary (model 1) 2 m := by
  refine ⟨hm.1, .inr ⟨1, rfl, ((0 : ℤ), m.1), ⟨.inr rfl, .inr ⟨0, rfl, .inl rfl⟩⟩, ?_⟩⟩
  have t := congrArg Prod.fst hm.2
  change (0 : ℤ) + (show ℤ from m.2) * 1 = 0 at t
  change ((0 : ℤ) + (show ℤ from m.1) * 1, (0 : ℤ)) = m
  rw [zero_add, mul_one] at t
  rw [mul_one, zero_add, ← t]
  <;> rfl

lemma nonzeroTwo : ∃ m, IsModCocycle (model 0) 2 m ∧ ¬ IsModCoboundary (model 0) 2 m := by
  refine ⟨((1 : ℤ), (0 : ℤ)), ⟨⟨.inl rfl, .inr ⟨1, rfl, .inr rfl⟩⟩, rfl⟩, ?_⟩
  rintro ⟨_, ⟨hf, _⟩ | ⟨k, _, y, _, hy⟩⟩
  · contradiction
  · have t := congrArg Prod.fst hy
    change (0 : ℤ) + (show ℤ from y.2) * 0 = 1 at t
    rw [zero_add, mul_zero] at t
    exact zero_ne_one t

end BundleProof

open BundleProof

theorem OMA.solution : type_of% @OMA.S_mo_319308.main := by
  refine ⟨?_, action, ?_, gauge, ?_⟩
  · intro S M N f n
    exact ⟨fun _ => cycles f, fun _ => boundaries f, fun _ _ => classes f⟩
  · intro S e he
    exact ⟨criterion S e, fun h => ⟨_, realizes S e he h⟩⟩
  · obtain ⟨m, hm, hn⟩ := nonzeroTwo
    refine ⟨evenRing, (1 : ℤ), model 0, model 1, ⟨.inl rfl, rfl⟩,
      realizes evenRing (0 : ℤ) (.inl rfl) rfl, realizes evenRing (1 : ℤ) (.inl rfl) rfl,
      exactTwo, ⟨m, hm, hn⟩, ?_⟩
    exact fun f => ⟨m, hm, hn, exactTwo _ (cycles f hm)⟩
