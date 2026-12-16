import OMAStatements.S_mo_238718
import Mathlib.Order.OrderIsoNat

open Cardinal OMA.S_mo_238718

namespace TowerProof

lemma large (a : InfNat) (n : ℕ) : n ≤ a.val n := a.property.id_le n

lemma reflA (a : InfNat) : almostSubset a a :=
  ⟨0, fun n _ => ⟨n, rfl⟩⟩

lemma transA {a b c : InfNat} (h : almostSubset a b) (k : almostSubset b c) :
    almostSubset a c := by
  obtain ⟨N, h⟩ := h
  obtain ⟨M, k⟩ := k
  refine ⟨max N (b.val M), fun i hi => ?_⟩
  obtain ⟨j, hj⟩ := h i (le_max_left _ _ |>.trans hi)
  have he : b.val M ≤ b.val j := hj.symm ▸ ((le_max_right _ _).trans (hi.trans (large a i)))
  rw [← hj]
  exact k j (b.property.le_iff_le.mp he)

lemma transE {f g h : ℕ → ℕ} (a : eventuallyLe f g) (b : eventuallyLe g h) :
    eventuallyLe f h := by
  obtain ⟨N, a⟩ := a
  obtain ⟨M, b⟩ := b
  exact ⟨max N M, fun i hi =>
    (a i ((le_max_left _ _).trans hi)).trans (b i ((le_max_right _ _).trans hi))⟩

lemma shift {a b : InfNat} (h : almostSubset a b) :
    eventuallyLe b.val (fun n => a.val (n+n)) := by
  obtain ⟨N, h⟩ := h
  choose j hj using fun i => h (N+i) (Nat.le_add_right _ _)
  have hm : StrictMono j := by
    intro m n hmn
    apply b.property.lt_iff_lt.mp
    rw [hj, hj]
    exact a.property (Nat.add_lt_add_left hmn _)
  refine ⟨N, fun n hn => ?_⟩
  calc
    b.val n ≤ b.val (j n) := b.property.monotone (hm.id_le n)
    _ = a.val (N+n) := hj n
    _ ≤ _ := a.property.monotone (Nat.add_le_add_right hn n)

lemma noPseudo (X : Set InfNat) (hu : ¬ IsBounded X) :
    ¬ ∃ p, IsPseudointersection p X := by
  rintro ⟨p, hp⟩
  exact hu ⟨fun n => p.val (n+n), fun a ha => shift (hp a ha)⟩

lemma characterize (θ : Ordinal.{0}) (s : θ.ToType → InfNat) :
    IsUnboundedTower θ s ↔ IsDecreasingSeq s ∧ ¬ IsBounded (Set.range s) :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, noPseudo _ h.2⟩, h.2⟩⟩

lemma major (f : ℕ → ℕ) : ∃ a : InfNat, ∀ n, f n ≤ a.val n := by
  let g : ℕ → ℕ := Nat.rec (f 0) (fun n x => max (f (n+1)) (x+1))
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_succ_le (le_max_right _ _)
  exact ⟨⟨g, hg⟩, fun n => by cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _⟩

lemma domUnb {X : Set InfNat} (hd : IsDominating X) : ¬ IsBounded X := by
  rintro ⟨g, hg⟩
  obtain ⟨a, ha, h⟩ := hd (fun n => g n + 1)
  obtain ⟨N, hN⟩ := transE h (hg a ha)
  exact Nat.not_succ_le_self (g N) (hN N le_rfl)

lemma allDom : IsDominating Set.univ := by
  intro f
  obtain ⟨a, h⟩ := major f
  exact ⟨a, Set.mem_univ _, 0, fun i _ => h i⟩

lemma bWitness : ∃ X : Set InfNat, #X = boundingNum ∧ ¬ IsBounded X :=
  csInf_mem (s := {κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ ¬ IsBounded X})
    ⟨_, Set.univ, rfl, domUnb allDom⟩

lemma dWitness : ∃ X : Set InfNat, #X = dominatingNum ∧ IsDominating X :=
  csInf_mem (s := {κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ IsDominating X})
    ⟨_, Set.univ, rfl, allDom⟩

lemma bLower {X : Set InfNat} (h : ¬ IsBounded X) : boundingNum ≤ #X :=
  csInf_le' ⟨X, rfl, h⟩

lemma dLower {X : Set InfNat} (h : IsDominating X) : dominatingNum ≤ #X :=
  csInf_le' ⟨X, rfl, h⟩

lemma bd : boundingNum ≤ dominatingNum := by
  obtain ⟨X, hX, h⟩ := dWitness
  exact (bLower (domUnb h)).trans_eq hX

lemma dc : dominatingNum ≤ continuum := by
  refine (dLower allDom).trans ?_
  rw [mk_univ]
  refine (mk_subtype_le _).trans ?_
  simp [aleph0_power_aleph0]

lemma small {κ : Cardinal.{0}} (i : κ.ord.ToType) : #(Set.Iio i) < κ := by
  have h := Ordinal.typein_lt_type (α := κ.ord.ToType) LT.lt i
  rw [Ordinal.type_toType, Cardinal.lt_ord, Ordinal.card_typein] at h
  exact h

lemma enumerate {κ : Cardinal.{0}} {X : Type} (h : #X = κ) :
    ∃ e : κ.ord.ToType → X, Function.Surjective e := by
  obtain ⟨e⟩ := Cardinal.eq.mp (show #κ.ord.ToType = #X by rw [mk_toType, card_ord, h])
  exact ⟨e, e.surjective⟩

lemma build {I B : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty B]
    (P : I → B → Prop) (R : B → B → Prop)
    (step : ∀ i : I, ∀ f : Set.Iio i → B,
      (∀ j k, j < k → R (f j) (f k)) → ∃ x, P i x ∧ ∀ j, R (f j) x) :
    ∃ f : I → B, (∀ i, P i (f i)) ∧ ∀ j k, j < k → R (f j) (f k) := by
  classical
  have total : ∀ i : I, ∀ f : Set.Iio i → B, ∃ x,
      (∀ j k, j < k → R (f j) (f k)) → P i x ∧ ∀ j, R (f j) x := by
    intro i f
    by_cases h : ∀ j k, j < k → R (f j) (f k)
    · obtain ⟨x, hx⟩ := step i f h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary B, fun h' => (h h').elim⟩
  choose F hF using total
  let G (i : I) (f : ∀ j, j < i → B) := F i (fun j => f j.val j.property)
  let f : I → B := wellFounded_lt.fix G
  have hf (i : I) : P i (f i) ∧ ∀ j, j < i → R (f j) (f i) := by
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      have he : f i = F i (fun j => f j.val) := WellFounded.fix_eq _ G i
      rw [he]
      have h := hF i (fun j => f j.val)
        (fun j k hjk => (ih k.val (Set.mem_Iio.mp k.property)).2 j.val hjk)
      exact ⟨h.1, fun j hj => h.2 ⟨j, hj⟩⟩
  exact ⟨f, fun i => (hf i).1, fun j k => (hf k).2 j⟩

variable {I : Type} [LinearOrder I] {s : I → InfNat}

def Weak (s : I → InfNat) := ∀ i j, i ≤ j → almostSubset (s j) (s i)

lemma weakOf (h : ∀ i j, i < j → strictAlmostSubset (s j) (s i)) : Weak s := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact reflA _
  · exact (h i j hij).1

lemma restrictUnb (w : Weak s) (hu : ¬ IsBounded (Set.range s))
    {J : Type} {e : J → I} (he : IsCofinal (Set.range e)) :
    ¬ IsBounded (Set.range (s ∘ e)) := by
  rintro ⟨g, hg⟩
  apply hu
  refine ⟨fun n => g (n+n), ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨_, ⟨j, rfl⟩, hij⟩ := he i
  obtain ⟨N, hN⟩ := hg (s (e j)) ⟨j, rfl⟩
  exact transE (shift (w _ _ hij)) ⟨N, fun n hn => hN (n+n) (hn.trans (Nat.le_add_right _ _))⟩

lemma lowerCof (w : Weak s) (hu : ¬ IsBounded (Set.range s)) :
    boundingNum ≤ Order.cof I := by
  obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq I
  have hc : IsCofinal (Set.range (Subtype.val : S → I)) := by simpa
  exact (bLower (restrictUnb w hu hc)).trans (mk_range_le.trans_eq hcard)

lemma upperCof (w : Weak s) (hu : ¬ IsBounded (Set.range s)) :
    Order.cof I ≤ dominatingNum := by
  obtain ⟨D, hD, hd⟩ := dWitness
  have bad (d : D) : ∃ i, ¬ eventuallyLe (s i).val (fun n => d.val.val (n+n)) := by
    by_contra! h
    apply hu
    refine ⟨fun n => d.val.val (n+n), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact h i
  choose f hf using bad
  suffices IsCofinal (Set.range f) from
    (Order.cof_le this).trans (mk_range_le.trans_eq hD)
  intro i
  obtain ⟨d, h, N, hN⟩ := hd (s i).val
  let x : D := ⟨d, h⟩
  refine ⟨f x, ⟨x, rfl⟩, le_of_not_gt fun hlt => hf x ?_⟩
  exact transE (shift (w _ _ hlt.le)) ⟨N, fun n hn => hN (n+n) (hn.trans (Nat.le_add_right _ _))⟩

lemma extract (w : Weak s) (hn : ¬ ∃ p, IsPseudointersection p (Set.range s)) :
    ∃ e : (Order.cof I).ord.ToType → I,
      IsCofinal (Set.range e) ∧ IsDecreasingSeq (s ∘ e) := by
  have : Nonempty I := by
    by_contra hem
    apply hn
    refine ⟨⟨id, strictMono_id⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hem ⟨i⟩).elim
  obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq I
  obtain ⟨u, hu⟩ := enumerate hcard
  have step (i : (Order.cof I).ord.ToType) (f : Set.Iio i → I) :
      ∃ x, (u i).val ≤ x ∧ ∀ j, strictAlmostSubset (s x) (s (f j)) := by
    have hc : ¬ IsCofinal (Set.range f) :=
      fun h => (small i).not_ge ((Order.cof_le h).trans mk_range_le)
    obtain ⟨y, hy⟩ := not_isCofinal_iff.mp hc
    have hn' : ∃ z, ¬ almostSubset (s y) (s z) := by
      by_contra! h
      apply hn
      refine ⟨s y, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact h k
    obtain ⟨z, hz⟩ := hn'
    let x := max (u i).val (max y z)
    have hxy : y ≤ x := (le_max_left _ _).trans (le_max_right _ _)
    have hxz : z ≤ x := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨x, le_max_left _ _, fun j => ?_⟩
    have hj := (hy (f j) ⟨j, rfl⟩).le
    exact ⟨w _ _ (hj.trans hxy), fun h =>
      hz (transA (w _ _ hj) (transA h (w _ _ hxz)))⟩
  obtain ⟨e, he, hd⟩ := build (fun i x => (u i).val ≤ x)
    (fun x y => strictAlmostSubset (s y) (s x)) (fun i f _ => step i f)
  refine ⟨e, ?_, hd⟩
  intro i
  obtain ⟨y, hy, hiy⟩ := hS i
  obtain ⟨j, hj⟩ := hu ⟨y, hy⟩
  exact ⟨e j, ⟨j, rfl⟩, hiy.trans (by simpa only [hj] using he j)⟩

lemma compress (w : Weak s) (hn : ¬ ∃ p, IsPseudointersection p (Set.range s)) :
    ∃ κ : Cardinal.{0}, κ ≤ #I ∧ ∃ t : κ.ord.ToType → InfNat, IsTower κ.ord t := by
  obtain ⟨e, he, hd⟩ := extract w hn
  have ht : IsTower (Order.cof I).ord (s ∘ e) := by
    refine ⟨hd, ?_⟩
    rintro ⟨p, hp⟩
    apply hn
    refine ⟨p, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨_, ⟨j, rfl⟩, hij⟩ := he i
    exact transA (hp _ ⟨j, rfl⟩) (w _ _ hij)
  exact ⟨_, Order.cof_le_cardinalMk I, _, ht⟩

lemma getBT (w : Weak s) (hu : ¬ IsBounded (Set.range s))
    (h : Order.cof I ≤ boundingNum) : AxiomBT := by
  obtain ⟨e, he, hd⟩ := extract w (noPseudo _ hu)
  have h' : ∃ t : (Order.cof I).ord.ToType → InfNat, IsUnboundedTower (Order.cof I).ord t :=
    ⟨s ∘ e, (characterize _ _).2 ⟨hd, restrictUnb w hu he⟩⟩
  rw [le_antisymm h (lowerCof w hu)] at h'
  exact h'

lemma unboundedList : ∃ f : boundingNum.ord.ToType → InfNat, ¬ IsBounded (Set.range f) := by
  obtain ⟨X, hX, hu⟩ := bWitness
  obtain ⟨e, he⟩ := enumerate hX
  refine ⟨fun i => (e i).val, ?_⟩
  rintro ⟨g, hg⟩
  apply hu
  refine ⟨g, fun x hx => hg x ?_⟩
  obtain ⟨i, hi⟩ := he ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

lemma inheritUnb {J : Type} {f t : J → InfNat} (hu : ¬ IsBounded (Set.range f))
    (h : ∀ i, eventuallyLe (f i).val (t i).val) : ¬ IsBounded (Set.range t) := by
  rintro ⟨g, hg⟩
  apply hu
  refine ⟨g, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact transE (h i) (hg _ ⟨i, rfl⟩)

lemma thin (p a : InfNat) :
    ∃ x : InfNat, eventuallyLe a.val x.val ∧ strictAlmostSubset x p := by
  let x : InfNat := ⟨fun i => p.val (2 * a.val i), p.property.comp
    (fun _ _ h => Nat.mul_lt_mul_of_pos_left (a.property h) (by decide : 0 < 2))⟩
  refine ⟨x, ⟨0, fun n _ => le_trans ?_ (large p (2 * a.val n))⟩,
    ⟨0, fun n _ => ⟨_, rfl⟩⟩, ?_⟩
  · omega
  · rintro ⟨N, hN⟩
    obtain ⟨j, hj⟩ := hN (2*N+1) (by omega)
    have := p.property.injective (show p.val (2 * a.val j) = p.val (2*N+1) from hj)
    omega

def Short := ∃ κ : Cardinal.{0}, κ < boundingNum ∧
  ∃ t : κ.ord.ToType → InfNat, IsTower κ.ord t

lemma btOfNoShort (ht : ¬ Short) : AxiomBT := by
  obtain ⟨f, hf⟩ := unboundedList
  have : Nonempty InfNat := ⟨⟨id, strictMono_id⟩⟩
  have step (i : boundingNum.ord.ToType) (g : Set.Iio i → InfNat)
      (hg : ∀ j k, j < k → strictAlmostSubset (g k) (g j)) :
      ∃ x : InfNat, eventuallyLe (f i).val x.val ∧ ∀ j, strictAlmostSubset x (g j) := by
    have hp : ∃ p, IsPseudointersection p (Set.range g) := by
      by_contra hn
      obtain ⟨κ, hκ, h⟩ := compress (weakOf hg) hn
      exact ht ⟨κ, hκ.trans_lt (small i), h⟩
    obtain ⟨p, hp⟩ := hp
    obtain ⟨x, hx, hxp, hpx⟩ := thin p (f i)
    refine ⟨x, hx, fun j => ?_⟩
    have hj := hp (g j) ⟨j, rfl⟩
    exact ⟨transA hxp hj, fun h => hpx (transA hj h)⟩
  obtain ⟨s, hs, hd⟩ := build (fun i (x : InfNat) => eventuallyLe (f i).val x.val)
    (fun x y => strictAlmostSubset y x) step
  exact ⟨s, (characterize _ _).2 ⟨hd, inheritUnb hf hs⟩⟩

lemma countablePseudo (w : Weak s) (hc : #I ≤ ℵ₀) :
    ∃ p, IsPseudointersection p (Set.range s) := by
  classical
  by_cases h : Nonempty I
  · have : Countable I := mk_le_aleph0_iff.mp hc
    obtain ⟨e, he⟩ := exists_surjective_nat I
    have common (k : ℕ) : ∃ i N, ∀ n ≥ N, ∀ j ≤ k, ∃ m, (s (e j)).val m = (s i).val n := by
      induction k with
      | zero =>
        refine ⟨e 0, 0, fun n _ j hj => ⟨n, ?_⟩⟩
        rw [Nat.eq_zero_of_le_zero hj]
      | succ k ih =>
        obtain ⟨i, N, hi⟩ := ih
        let l := max i (e (k+1))
        obtain ⟨A, hA⟩ := w i l (le_max_left _ _)
        obtain ⟨B, hB⟩ := w (e (k+1)) l (le_max_right _ _)
        refine ⟨l, max (max A B) ((s i).val N), fun n hn j hj => ?_⟩
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · exact hB n (by omega)
        obtain ⟨m, hm⟩ := hA n (by omega)
        have hnm : N ≤ m := (s i).property.le_iff_le.mp (by
          rw [hm]
          exact (le_max_right _ _).trans (hn.trans (large _ _)))
        rw [← hm]
        exact hi m hnm j (Nat.le_of_lt_succ hj)
    have pick (k a : ℕ) : ∃ b, a < b ∧ ∀ j ≤ k, ∃ m, (s (e j)).val m = b := by
      obtain ⟨i, N, hi⟩ := common k
      exact ⟨(s i).val (max N (a+1)), lt_of_lt_of_le (by omega) (large _ _),
        hi _ (le_max_left _ _)⟩
    choose F hF using pick
    let p : ℕ → ℕ := Nat.rec (F 0 0) (fun n x => F (n+1) x)
    have hp : StrictMono p := strictMono_nat_of_lt_succ fun n => (hF (n+1) (p n)).1
    refine ⟨⟨p, hp⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := he i
    refine ⟨j, fun n hn => ?_⟩
    cases n with
    | zero => exact (hF 0 0).2 j hn
    | succ n => exact (hF (n+1) (p n)).2 j hn
  · refine ⟨⟨id, strictMono_id⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (h ⟨i⟩).elim

lemma btOfLe (ht : boundingNum ≤ towerNum) : AxiomBT := by
  apply btOfNoShort
  rintro ⟨κ, hκ, h⟩
  exact hκ.not_ge (ht.trans (show towerNum ≤ κ from csInf_le' h))

lemma tBounds : aleph 1 ≤ towerNum ∧ towerNum ≤ boundingNum := by
  have hex : ∃ κ : Cardinal.{0}, κ ≤ boundingNum ∧
      ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s := by
    by_cases h : Short
    · obtain ⟨κ, hκ, ht⟩ := h
      exact ⟨κ, hκ.le, ht⟩
    · obtain ⟨s, hs⟩ := btOfNoShort h
      exact ⟨_, le_rfl, s, hs.1⟩
  obtain ⟨κ, hκ, ht⟩ := hex
  refine ⟨?_, le_trans (show towerNum ≤ κ from csInf_le' ht) hκ⟩
  have hw : ∃ s : towerNum.ord.ToType → InfNat, IsTower towerNum.ord s :=
    csInf_mem (s := {c : Cardinal.{0} | ∃ s : c.ord.ToType → InfNat, IsTower c.ord s})
      ⟨κ, ht⟩
  obtain ⟨s, hs⟩ := hw
  apply aleph_one_le_iff.mpr
  apply lt_of_not_ge
  intro h
  exact hs.2 (countablePseudo (weakOf hs.1) (by rwa [mk_toType, card_ord]))

lemma scale : ∃ f : boundingNum.ord.ToType → InfNat,
    (¬ IsBounded (Set.range f)) ∧ ∀ i j, i < j → eventuallyLe (f i).val (f j).val := by
  obtain ⟨u, hu⟩ := unboundedList
  have : Nonempty InfNat := ⟨⟨id, strictMono_id⟩⟩
  have step (i : boundingNum.ord.ToType) (g : Set.Iio i → InfNat) :
      ∃ x : InfNat, eventuallyLe (u i).val x.val ∧ ∀ j, eventuallyLe (g j).val x.val := by
    have hb : IsBounded (Set.range g) := by
      by_contra hn
      exact (small i).not_ge ((bLower hn).trans mk_range_le)
    obtain ⟨b, hb⟩ := hb
    obtain ⟨x, hx⟩ := major (fun n => max ((u i).val n) (b n))
    exact ⟨x, ⟨0, fun n _ => (le_max_left _ _).trans (hx n)⟩,
      fun j => transE (hb _ ⟨j, rfl⟩) ⟨0, fun n _ => (le_max_right _ _).trans (hx n)⟩⟩
  obtain ⟨f, hf, he⟩ := build (fun i (x : InfNat) => eventuallyLe (u i).val x.val)
    (fun x y => eventuallyLe x.val y.val) (fun i g _ => step i g)
  exact ⟨f, inheritUnb hu hf, he⟩

lemma enumGood (a g : InfNat) (h : ¬ eventuallyLe g.val a.val) :
    ∃ t : InfNat, ∀ n, (∃ i, t.val i = n) ↔ a.val n < g.val n := by
  let S := {n | a.val n < g.val n}
  have hi : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    by_contra hn
    apply h
    exact ⟨N+1, fun n hn' => le_of_not_gt fun hlt => hn ⟨n, hlt, hn'⟩⟩
  have : Infinite S := hi.to_subtype
  let e := Nat.Subtype.orderIsoOfNat S
  refine ⟨⟨fun i => (e i).val, fun _ _ h => e.strictMono h⟩, fun n => ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hn
    obtain ⟨i, hi⟩ := e.surjective ⟨n, hn⟩
    exact ⟨i, congrArg Subtype.val hi⟩

lemma btOfGap (h : boundingNum < dominatingNum) : AxiomBT := by
  obtain ⟨f, hu, hf⟩ := scale
  have hnd : ¬ IsDominating (Set.range f) := by
    intro hd
    exact h.not_ge ((dLower hd).trans (mk_range_le.trans_eq (by rw [mk_toType, card_ord])))
  unfold IsDominating at hnd
  push Not at hnd
  obtain ⟨b, hb⟩ := hnd
  obtain ⟨g, hg⟩ := major b
  have bad (i) : ¬ eventuallyLe g.val (f i).val :=
    fun hi => hb (f i) ⟨i, rfl⟩ (transE ⟨0, fun n _ => hg n⟩ hi)
  choose t ht using fun i => enumGood (f i) g (bad i)
  have w : Weak t := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact reflA _
    obtain ⟨N, hN⟩ := hf i j hij
    refine ⟨N, fun n hn => (ht i _).mpr ?_⟩
    exact lt_of_le_of_lt (hN _ (hn.trans (large _ _))) ((ht j _).mp ⟨n, rfl⟩)
  have unb : ¬ IsBounded (Set.range t) := by
    rintro ⟨d, hd⟩
    apply hu
    refine ⟨fun n => g.val (d n), ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := hd _ ⟨i, rfl⟩
    refine ⟨N, fun n hn => ?_⟩
    calc
      (f i).val n ≤ (f i).val ((t i).val n) := (f i).property.monotone (large _ _)
      _ ≤ g.val ((t i).val n) := ((ht i _).mp ⟨n, rfl⟩).le
      _ ≤ g.val (d n) := g.property.monotone (hN n hn)
  exact getBT w unb ((Order.cof_le_cardinalMk _).trans_eq (by rw [mk_toType, card_ord]))

lemma sandwich (θ : Ordinal.{0}) (s : θ.ToType → InfNat) (h : IsUnboundedTower θ s) :
    boundingNum ≤ θ.cof ∧ θ.cof ≤ dominatingNum := by
  rw [← Ordinal.cof_toType]
  exact ⟨lowerCof (weakOf h.1.1) h.2, upperCof (weakOf h.1.1) h.2⟩

lemma universal :
    (∃ (κ : Cardinal.{0}) (s : κ.ord.ToType → InfNat), IsUnboundedTower κ.ord s) ↔
      AxiomBT := by
  constructor
  · rintro ⟨κ, s, h⟩
    rcases lt_or_ge boundingNum dominatingNum with hlt | hle
    · exact btOfGap hlt
    · have w := weakOf h.1.1
      exact getBT w h.2 ((upperCof w h.2).trans hle)
  · rintro ⟨s, hs⟩
    exact ⟨_, s, hs⟩

end TowerProof

open TowerProof

theorem OMA.solution : type_of% @OMA.S_mo_238718.main := by
  refine ⟨⟨tBounds.1, tBounds.2, bd, dc⟩, noPseudo, characterize, sandwich, ?_, ?_, universal⟩
  · rintro (he | hlt)
    · exact btOfLe he.ge
    · exact btOfGap hlt
  · intro h
    exact btOfLe ((bd.trans dc).trans (h.le.trans tBounds.1))
