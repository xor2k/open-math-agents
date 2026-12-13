import OMAStatements.S_mo_369606
import Mathlib

open OMA.S_mo_369606

namespace LatticeProof

variable {m n : ℕ} {P : FinPoset m}

private lemma dext {A B : DownSet P} (h : ∀ x, A.mem x = B.mem x) : A = B := by
  cases A
  cases B
  simp only [DownSet.mk.injEq]
  exact funext h

private lemma pext' {f g : PosetAut P} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hi : f.invFun = g.invFun := funext fun y => by
    have e := congrArg f.invFun (g.right_inv y)
    rw [← h, f.left_inv] at e
    exact e.symm
  cases f
  cases g
  simp only [PosetAut.mk.injEq]
  exact ⟨funext h, hi⟩

private lemma lext {f g : LatticeAut P} (h : ∀ I, f.toFun I = g.toFun I) : f = g := by
  have hi : f.invFun = g.invFun := funext fun y => by
    have e := congrArg f.invFun (g.right_inv y)
    rw [← h, f.left_inv] at e
    exact e.symm
  cases f
  cases g
  simp only [LatticeAut.mk.injEq]
  exact ⟨funext h, hi⟩

private lemma memJoin (p : Fin m) (I : DownSet P) :
    I.mem p = true ↔ dsJoin (principal P p) I = I := by
  constructor
  · intro h
    apply dext
    intro x
    cases e : P.le x p
    · simp [dsJoin, principal, e]
    · simp [dsJoin, principal, e, I.closed x p e h]
  · intro h
    simpa [dsJoin, principal, P.le_refl] using
      (congrArg (fun J => J.mem p) h).symm

private lemma pinj (P : FinPoset m) : Function.Injective (principal P) := by
  intro x y h
  apply P.le_antisymm
  · simpa [principal, P.le_refl] using (congrArg (fun I => I.mem x) h).symm
  · simpa [principal, P.le_refl] using congrArg (fun I => I.mem y) h

private def spanD (P : FinPoset m) (s : List (Fin m)) : DownSet P :=
  ⟨fun x => s.any (P.le x), by
    intro x y h hy
    obtain ⟨z, hz, e⟩ := List.any_eq_true.mp hy
    exact List.any_eq_true.mpr ⟨z, hz, P.le_trans _ _ _ h e⟩⟩

private lemma spans (I : DownSet P) :
    I = spanD P ((List.finRange m).filter I.mem) := by
  apply dext
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [spanD, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨fun h => ⟨x, h, P.le_refl _⟩, fun ⟨y, hy, e⟩ => I.closed x y e hy⟩

private lemma irred (I : DownSet P) :
    IsJoinIrred P I ↔ ∃ p, I = principal P p := by
  constructor
  · intro h
    suffices ∀ s, I = spanD P s → ∃ p, I = principal P p from this _ (spans I)
    intro s
    induction s with
    | nil => exact fun e => (h.1 e).elim
    | cons p s ih =>
      intro e
      have eq : spanD P (p :: s) = dsJoin (principal P p) (spanD P s) :=
        dext fun x => by simp [spanD, dsJoin, principal]
      exact (h.2 _ _ (e.trans eq)).elim (fun a => ⟨p, a⟩) ih
  · rintro ⟨p, rfl⟩
    constructor
    · intro e
      have := congrArg (fun J => J.mem p) e
      simp [principal, dsBot, P.le_refl] at this
    intro A B e
    have hp := congrArg (fun J => J.mem p) e.symm
    simp [principal, dsJoin, P.le_refl] at hp
    rcases hp with ha | hb
    · left
      refine Eq.trans ?_ ((memJoin p A).mp ha)
      rw [e]
      apply dext
      intro x
      simp [dsJoin, Bool.or_comm]
    · right
      refine Eq.trans ?_ ((memJoin p B).mp hb)
      rw [e]
      apply dext
      intro x
      simp [dsJoin]

private lemma preserves (a : LatticeAut P) {I : DownSet P} (h : IsJoinIrred P I) :
    IsJoinIrred P (a.toFun I) := by
  have inj := Function.LeftInverse.injective a.left_inv
  constructor
  · intro e
    apply h.1
    apply inj
    have h' : dsJoin I (dsBot P) = I := dext fun x => by simp [dsJoin, dsBot]
    have t := congrArg a.toFun h'
    rw [a.map_join, e] at t
    rw [e]
    exact t.symm
  intro A B e
  have t : I = dsJoin (a.invFun A) (a.invFun B) := by
    apply inj
    rw [a.map_join, a.right_inv, a.right_inv, e]
  rcases h.2 _ _ t with ha | hb
  · left
    rw [ha, a.right_inv]
  · right
    rw [hb, a.right_inv]

private def rev (f : PosetAut P) : PosetAut P :=
  ⟨f.invFun, f.toFun, f.right_inv, f.left_inv, fun x y => by
    simpa only [f.right_inv] using (f.map_le (f.invFun x) (f.invFun y)).symm⟩

private def pull (f : PosetAut P) (I : DownSet P) : DownSet P :=
  ⟨fun x => I.mem (f.toFun x), fun x y h => I.closed _ (f.toFun y) (by rwa [f.map_le])⟩

private def liftA (f : PosetAut P) : LatticeAut P :=
  ⟨pull (rev f), pull f, fun I => dext fun x => by simp [pull, rev, f.left_inv],
    fun I => dext fun x => by simp [pull, rev, f.right_inv],
    fun _ _ => rfl, fun _ _ => rfl⟩

private lemma onPrin (f : PosetAut P) (p : Fin m) :
    (liftA f).toFun (principal P p) = principal P (f.toFun p) := by
  apply dext
  intro x
  simpa only [liftA, pull, rev, principal, f.right_inv] using
    (f.map_le (f.invFun x) p).symm

private lemma dual (P : FinPoset m) : IsBijective (liftA (P := P)) := by
  constructor
  · intro f g e
    apply pext'
    intro p
    apply pinj P
    rw [← onPrin, ← onPrin, e]
  intro a
  have inj := Function.LeftInverse.injective a.left_inv
  have act (p : Fin m) : ∃ q, a.toFun (principal P p) = principal P q :=
    (irred _).mp (preserves a ((irred _).mpr ⟨p, rfl⟩))
  choose t ht using act
  have ti : Function.Injective t := by
    intro x y e
    apply pinj P
    apply inj
    rw [ht, ht, e]
  have mem (x : Fin m) (I : DownSet P) : (a.toFun I).mem (t x) = I.mem x := by
    apply Bool.eq_iff_iff.mpr
    rw [memJoin, memJoin, ← ht, ← a.map_join, inj.eq_iff]
  let b := Equiv.ofBijective t ⟨ti, Finite.injective_iff_surjective.mp ti⟩
  let f : PosetAut P := ⟨t, b.symm, b.symm_apply_apply, b.apply_symm_apply, by
    intro x y
    have h := mem x (principal P y)
    rw [ht] at h
    exact h⟩
  refine ⟨f, lext fun I => dext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Finite.injective_iff_surjective.mp ti y
  change I.mem (b.symm (b x)) = _
  rw [b.symm_apply_apply, mem]

private lemma fixAbove {α : Type} [Finite α] (R : α → α → Prop)
    (refl : ∀ x, R x x) (anti : ∀ x y, R x y → R y x → x = y)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (f : α → α) (inj : Function.Injective f)
    (mono : ∀ x y, R x y → R (f x) (f y)) (x : α) (h : R x (f x)) : f x = x := by
  let g : {y // R x y} → {y // R x y} :=
    fun y => ⟨f y, trans _ _ _ h (mono _ _ y.property)⟩
  have gi : Function.Injective g := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp gi ⟨x, refl x⟩
  have e : f y = x := congrArg Subtype.val hy
  have t := mono x y y.property
  rw [e] at t
  exact anti _ _ t h

private lemma fixed (f : PosetAut P) (x : Fin m) (h : P.le x (f.toFun x) = true) :
    f.toFun x = x :=
  fixAbove (fun x y => P.le x y = true) P.le_refl P.le_antisymm P.le_trans
    f.toFun (Function.LeftInverse.injective f.left_inv)
    (fun x y e => (f.map_le x y).trans e) x h

private lemma embedD {k : ℕ} (e : Fin k → Fin m) (h : OMA.S_mo_369606.IsAntichain P e) :
    ∃ ι : (Fin k → Bool) → DownSet P, Function.Injective ι := by
  let d := fun s : Fin k → Bool => spanD P (((List.finRange k).filter s).map e)
  have read (s : Fin k → Bool) (i : Fin k) : (d s).mem (e i) = s i := by
    apply Bool.eq_iff_iff.mpr
    simp only [d, spanD, List.any_map, List.any_eq_true, List.mem_filter,
      List.mem_finRange, true_and, Function.comp_apply]
    constructor
    · rintro ⟨j, hj, he⟩
      rwa [h.2 i j he]
    · exact fun hi => ⟨i, hi, P.le_refl _⟩
  exact ⟨d, fun a b hab => funext fun i => by rw [← read a, ← read b, hab]⟩

private lemma orbit {k : ℕ} (e : Fin k → Fin m) (he : Function.Injective e)
    (p : Fin m) (hp : ∀ i, ∃ f : PosetAut P, e i = f.toFun p) :
    OMA.S_mo_369606.IsAntichain P e := by
  refine ⟨he, fun i j h => he ?_⟩
  obtain ⟨f, hf⟩ := hp i
  obtain ⟨g, hg⟩ := hp j
  let u := posetAutComp g (rev f)
  have hu : u.toFun (e i) = e j := by simp [u, posetAutComp, rev, hf, hg, f.left_inv]
  exact (fixed u (e i) (by rwa [hu])).symm.trans hu

private inductive V (n : ℕ)
  | x : Fin n → V n
  | y : Fin n → V n
  | c : Fin n → V n
  | u : Fin n → Fin n → V n
  deriving Fintype

open V

private noncomputable def code (n : ℕ) : V n ≃ Fin (n * n + 3 * n) :=
  Fintype.equivFinOfCardEq (by
    let e : V n ≃ (Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n × Fin n) :=
      ⟨fun v => match v with
        | x a => .inl a
        | y a => .inr (.inl a)
        | c i => .inr (.inr (.inl i))
        | u a i => .inr (.inr (.inr (a, i))),
       Sum.elim x (Sum.elim y (Sum.elim c (Function.uncurry u))),
       by intro v; cases v <;> rfl,
       by rintro (a | a | i | ⟨a, i⟩) <;> rfl⟩
    rw [Fintype.card_congr e]
    simp
    ring)

variable (G : FinGroup n)

private def R : V n → V n → Prop
  | x a, x b | x a, y b | y a, y b => a = b
  | x a, u b j => a = b ∨ a = G.mul b j
  | y a, u b j => a = G.mul b j
  | c i, c j | c i, u _ j => i ≤ j
  | u a i, u b j => a = b ∧ i = j
  | _, _ => False

private lemma rr (v : V n) : R G v v := by
  cases v <;> simp [R]

private lemma ra (v w : V n) (h : R G v w) (k : R G w v) : v = w := by
  cases v <;> cases w <;> simp [R] at * <;> grind

private lemma rt (v w z : V n) (h : R G v w) (k : R G w z) : R G v z := by
  cases v <;> cases w <;> cases z <;> simp only [R] at h k ⊢ <;> grind

private def L (k : Fin n) : V n → V n
  | x a => x (G.mul k a)
  | y a => y (G.mul k a)
  | c i => c i
  | u a i => u (G.mul k a) i

private lemma lone (v : V n) : L G G.one v = v := by
  cases v <;> simp [L, G.one_mul]

private lemma lmul (a b : Fin n) (v : V n) : L G (G.mul a b) v = L G a (L G b v) := by
  cases v <;> simp [L, G.mul_assoc]

private lemma cancel (a : Fin n) : Function.Injective (G.mul a) := by
  apply Function.LeftInverse.injective (g := G.mul (G.inv a))
  intro b
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private lemma lrel (k : Fin n) (v w : V n) : R G (L G k v) (L G k w) ↔ R G v w := by
  cases v <;> cases w <;> simp [L, R, G.mul_assoc, (cancel G k).eq_iff]

private lemma maximal (v : V n) :
    (∀ w, R G v w → v = w) ↔ ∃ a i, v = u a i := by
  constructor
  · intro h
    cases v with
    | x a => cases h (y a) (by simp [R])
    | y a => cases h (u a G.one) (by simp [R, G.mul_one])
    | c i => cases h (u G.one i) (by simp [R])
    | u a i => exact ⟨a, i, rfl⟩
  · rintro ⟨a, i, rfl⟩ w h
    cases w <;> simp [R] at h ⊢
    exact h

private lemma pairKinds {v w : V n} (h : R G v w) (ne : v ≠ w)
    (nm : ∀ a i, w ≠ u a i) :
    (∃ a, v = x a ∧ w = y a) ∨ (∃ i j, v = c i ∧ w = c j ∧ i ≠ j) := by
  cases v <;> cases w <;> simp [R] at * <;> grind

variable (F : V n ≃ V n) (hf : ∀ v w, R G (F v) (F w) ↔ R G v w)

include hf

private lemma imagesU (a i : Fin n) : ∃ b j, F (u a i) = u b j := by
  apply (maximal G _).mp
  intro w
  obtain ⟨z, rfl⟩ := F.surjective w
  intro h
  exact congrArg F ((maximal G _).mpr ⟨a, i, rfl⟩ z ((hf _ _).mp h))

private lemma belowU {v w : V n} (h : R G v w) (hne : v ≠ w) (a i : Fin n) :
    F v ≠ u a i := by
  intro e
  exact hne (F.injective ((maximal G _).mpr ⟨a, i, e⟩ _ ((hf v w).mpr h)))

private lemma imagesXY (g : Fin n) : ∃ a, F (x g) = x a ∧ F (y g) = y a := by
  have nm := belowU G F hf (v := y g) (w := u g G.one)
    (by simp [R, G.mul_one]) (by simp)
  have h := (hf (x g) (y g)).mpr (by simp [R])
  rcases pairKinds G h (by simp) nm with e | ⟨i, j, hi, _, ne⟩
  · exact e
  exfalso
  have low (k : Fin n) : i ≤ k := by
    rcases le_total i k with l | l
    · exact l
    obtain ⟨z, hz⟩ := F.surjective (c k)
    have hz' : R G z (x g) := (hf _ _).mp (by rw [hi, hz]; exact l)
    have ez : z = x g := by cases z <;> simp [R] at hz' ⊢; exact hz'
    rw [ez, hi] at hz
    exact le_of_eq (V.c.inj hz)
  have all (a : Fin n) : g = a := by
    obtain ⟨b, k, hk⟩ := imagesU G F hf a G.one
    have t : R G (x g) (u a G.one) := (hf _ _).mp (by rw [hi, hk]; exact low k)
    simpa [R, G.mul_one] using t
  exact ne ((all i).symm.trans (all j))

private lemma imagesC (i : Fin n) : F (c i) = c i := by
  have nm := belowU G F hf (v := c i) (w := u G.one i) (by simp [R]) (by simp)
  have hc : ∃ j, F (c i) = c j := by
    choose p h₁ h₂ using imagesXY G F hf
    have inj : Function.Injective p := by
      intro a b e
      apply V.x.inj
      apply F.injective
      rw [h₁, h₁, e]
    have sur := Finite.injective_iff_surjective.mp inj
    cases e : F (c i) with
    | x a =>
      obtain ⟨b, rfl⟩ := sur a
      cases F.injective (e.trans (h₁ b).symm)
    | y a =>
      obtain ⟨b, rfl⟩ := sur a
      cases F.injective (e.trans (h₂ b).symm)
    | c j => exact ⟨j, rfl⟩
    | u a j => exact (nm a j e).elim
  obtain ⟨j, e⟩ := hc
  rcases le_total i j with l | l
  · exact fixAbove (R G) (rr G) (ra G) (rt G) F F.injective
      (fun a b => (hf a b).mpr) (c i) (by rw [e]; exact l)
  · exact fixAbove (fun v w => R G w v) (rr G) (fun v w a b => ra G v w b a)
      (fun _ _ _ a b => rt G _ _ _ b a) F F.injective
      (fun a b => (hf b a).mpr) (c i) (by rw [e]; exact l)

private lemma classify : ∃ k, ∀ v, F v = L G k v := by
  choose p hx hy using imagesXY G F hf
  have inj : Function.Injective p := by
    intro a b e
    apply V.x.inj
    apply F.injective
    rw [hx, hx, e]
  have hu (a i : Fin n) : F (u a i) = u (p a) i ∧ p (G.mul a i) = G.mul (p a) i := by
    obtain ⟨b, j, e⟩ := imagesU G F hf a i
    have le (k : Fin n) : k ≤ j ↔ k ≤ i := by
      have t := hf (c k) (u a i)
      rw [imagesC G F hf, e] at t
      exact t
    have eji := le_antisymm ((le j).mp le_rfl) ((le i).mpr le_rfl)
    subst j
    have mul := (hf (y (G.mul a i)) (u a i)).mpr (by simp [R])
    rw [hy, e] at mul
    change p (G.mul a i) = G.mul b i at mul
    have src := (hf (x a) (u a i)).mpr (by simp [R])
    rw [hx, e] at src
    change p a = b ∨ p a = G.mul b i at src
    have eq : p a = b := by
      rcases src with h | h
      · exact h
      have hi : i = G.one := cancel G a ((inj (mul.trans h.symm)).trans (G.mul_one a).symm)
      rwa [hi, G.mul_one] at h
    rw [eq]
    exact ⟨e, mul⟩
  have hp (a : Fin n) : p a = G.mul (p G.one) a := by
    simpa only [G.one_mul] using (hu G.one a).2
  refine ⟨p G.one, ?_⟩
  intro v
  cases v with
  | x a => exact (hx a).trans (congrArg x (hp a))
  | y a => exact (hy a).trans (congrArg y (hp a))
  | c i => exact imagesC G F hf i
  | u a i => exact (hu a i).1.trans (congrArg (fun b => u b i) (hp a))

omit hf

private noncomputable def model : FinPoset (n * n + 3 * n) := by
  classical
  exact ⟨fun a b => decide (R G ((code n).symm a) ((code n).symm b)),
    fun _ => decide_eq_true (rr G _),
    fun _ _ h k => (code n).symm.injective
      (ra G _ _ (of_decide_eq_true h) (of_decide_eq_true k)),
    fun _ _ _ h k => decide_eq_true
      (rt G _ _ _ (of_decide_eq_true h) (of_decide_eq_true k))⟩

private noncomputable def action (k : Fin n) : PosetAut (model G) :=
  ⟨fun a => code n (L G k ((code n).symm a)),
   fun a => code n (L G (G.inv k) ((code n).symm a)),
   fun a => by simp only [Equiv.symm_apply_apply, ← lmul, G.inv_mul, lone, Equiv.apply_symm_apply],
   fun a => by simp only [Equiv.symm_apply_apply, ← lmul, G.mul_inv, lone, Equiv.apply_symm_apply],
   fun a b => by
     apply Bool.eq_iff_iff.mpr
     simp only [model, decide_eq_true_eq, Equiv.symm_apply_apply, lrel]⟩

private lemma regular : IsBijective (action G) := by
  constructor
  · intro a b h
    have e := congrArg (fun f : PosetAut (model G) => f.toFun (code n (x G.one))) h
    simpa [action, L, G.mul_one] using e
  intro f
  let t : Equiv.Perm (Fin (n * n + 3 * n)) :=
    ⟨f.toFun, f.invFun, f.left_inv, f.right_inv⟩
  let q := ((code n).trans t).trans (code n).symm
  have h (v w : V n) : R G (q v) (q w) ↔ R G v w := by
    have e := Bool.eq_iff_iff.mp (f.map_le (code n v) (code n w))
    simp only [model, decide_eq_true_eq, Equiv.symm_apply_apply] at e
    exact e
  obtain ⟨k, hk⟩ := classify G q h
  refine ⟨k, pext' fun a => ?_⟩
  have e := congrArg (code n) (hk ((code n).symm a)).symm
  simp only [q, Equiv.trans_apply, Equiv.apply_symm_apply] at e
  exact e

private lemma actOne : action G G.one = posetAutId (model G) := by
  apply pext'
  intro a
  simp [action, lone, posetAutId]

private lemma actMul (a b : Fin n) :
    action G (G.mul a b) = posetAutComp (action G a) (action G b) := by
  apply pext'
  intro v
  simp [action, posetAutComp, lmul]

end LatticeProof

open LatticeProof

theorem OMA.solution : type_of% @OMA.S_mo_369606.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m P A B C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply dext
      intro x
      simp only [dsJoin, dsMeet, dsBot, dsTop]
      cases A.mem x <;> cases B.mem x <;> cases C.mem x <;> rfl
  · intro m P
    exact ⟨irred, liftA, dual P, rfl, fun _ _ => rfl⟩
  · intro m P
    refine ⟨fixed, fun _ => embedD, ?_⟩
    intro n μ G φ hn _ faith bound
    choose act ha using fun g => (dual P).2 (φ g)
    have hp (g : Fin n) (p : Fin m) :
        (φ g).toFun (principal P p) = principal P ((act g).toFun p) := by
      rw [← ha, onPrin]
    have moved : ∃ p g, (act g).toFun p ≠ p := by
      by_contra! h
      have all (g : Fin n) : g = G.one := by
        apply faith
        have idg : act g = posetAutId P := pext' fun p => h p g
        rw [← ha, idg]
        rfl
      have e : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := (all _).trans (all _).symm
      exact Nat.zero_ne_one (congrArg Fin.val e)
    obtain ⟨p, g, hg⟩ := moved
    obtain ⟨e, he, ho⟩ := bound act hp p ⟨g, hg⟩
    apply embedD e
    apply orbit e he p
    intro i
    obtain ⟨a, ha'⟩ := ho i
    exact ⟨act a, ha'⟩
  · intro n G _
    refine ⟨model G, fun g => liftA (action G g), ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (dual (model G)).1.comp (regular G).1
    · intro a
      obtain ⟨f, rfl⟩ := (dual (model G)).2 a
      obtain ⟨g, rfl⟩ := (regular G).2 f
      exact ⟨g, rfl⟩
    · exact congrArg liftA (actOne G)
    · intro g h
      exact congrArg liftA (actMul G g h)
  · intro k
    refine ⟨⟨DownSet.mem, ?_, ?_⟩, liftA, dual _⟩
    · exact fun _ _ h => dext (congrFun h)
    · intro s
      refine ⟨⟨s, ?_⟩, rfl⟩
      intro x y h
      have e : x = y := of_decide_eq_true h
      rw [e]
      exact id
