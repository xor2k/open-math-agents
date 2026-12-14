import OMAStatements.S_mo_353331

open OMA.S_mo_353331 Cardinal Ordinal Set
namespace Guess
abbrev O := Ordinal.{0}
abbrev W := ↥(Iio omega1)

lemma count {a : O} (h : a < omega1) : Countable ↥(Iio a) := by
  rw [← mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, lift_le_aleph0]
  exact le_of_not_gt fun e => (lt_omega_iff_card_lt.mp h).not_ge (aleph_one_le_iff.mpr e)

lemma step {a : O} (h : a < omega1) : Order.succ a < omega1 :=
  (isSuccLimit_omega 1).succ_lt h

lemma tail (a : O) (ha : a < omega1) : IsClub (Ioo a omega1) := by
  refine ⟨fun _ h => h.2, fun b hb => ?_, fun b hb h _ => ?_⟩
  · have t := Order.lt_succ (max a b)
    exact ⟨_, ⟨(le_max_left _ _).trans_lt t, step (max_lt ha hb)⟩,
      (le_max_right _ _).trans_lt t⟩
  · obtain ⟨c, hc, hcb⟩ := h
    exact ⟨hc.1.trans hcb, hb⟩

def closedAt (f : O → O) : Set O :=
  {a | a < omega1 ∧ ∀ b < a, f b < a}

lemma closure (f : O → O) (hf : ∀ a < omega1, f a < omega1) :
    IsClub (closedAt f) := by
  refine ⟨fun _ h => h.1, fun a ha => ?_, fun a ha _ h => ?_⟩
  · have ex : ∀ b : W, ∃ c : W, b.val < c.val ∧ ∀ d ≤ b.val, f d < c.val := by
      intro b
      let _ := count (step b.property)
      let g := fun d : Iio (Order.succ b.val) => f d.val
      have hg : (⨆ i, g i) < omega1 :=
        Ordinal.iSup_lt_omega_one fun i => hf _ (lt_trans i.property (step b.property))
      refine ⟨⟨_, step (max_lt b.property hg)⟩,
        (le_max_left _ _).trans_lt (Order.lt_succ _), fun d hd => ?_⟩
      exact ((Ordinal.le_iSup g ⟨d, Order.lt_succ_of_le hd⟩).trans
        (le_max_right _ _)).trans_lt (Order.lt_succ _)
    choose nextB hn using ex
    let s : ℕ → W := Nat.rec ⟨a, ha⟩ (fun _ b => nextB b)
    let u := fun n => (s n).val
    have hu (n : ℕ) : u n < ⨆ i, u i :=
      (hn (s n)).1.trans_le (Ordinal.le_iSup u (n+1))
    refine ⟨_, ⟨Ordinal.iSup_lt_omega_one (f := u) (fun i => (s i).property), ?_⟩, hu 0⟩
    intro b hb
    obtain ⟨n, hn'⟩ := Ordinal.lt_iSup_iff.mp hb
    exact ((hn (s n)).2 b hn'.le).trans (hu (n+1))
  · refine ⟨ha, fun b hb => ?_⟩
    obtain ⟨c, hc, hbc, hca⟩ := h b hb
    exact (hc.2 b hbc).trans hca

lemma square : Nonempty (W × W ≃ W) := by
  apply Cardinal.eq.mp
  rw [mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self]
  simp [W, Cardinal.mk_Iio_ordinal, omega1]

lemma inter (C : ℕ → Set O) (h : ∀ n, IsClub (C n)) : IsClub (⋂ n, C n) := by
  refine ⟨fun a ha => (h 0).1 a (mem_iInter.mp ha 0), fun a ha => ?_, ?_⟩
  · have ex : ∀ b : O, ∀ n, ∃ c : O, c < omega1 ∧ (b < omega1 → c ∈ C n ∧ b < c) := by
      intro b n
      by_cases hb : b < omega1
      · obtain ⟨c, hc, hbc⟩ := (h n).2.1 b hb
        exact ⟨c, (h n).1 _ hc, fun _ => ⟨hc, hbc⟩⟩
      exact ⟨a, ha, fun e => (hb e).elim⟩
    choose g hg using ex
    let f := fun b => ⨆ n, g b n
    obtain ⟨b, hb, hab⟩ := (closure f (fun d _ =>
      Ordinal.iSup_lt_omega_one fun i => (hg d i).1)).2.1 a ha
    refine ⟨b, mem_iInter.mpr fun n => ?_, hab⟩
    have co : ∀ d < b, ∃ c ∈ C n, d < c ∧ c < b := by
      intro d hd
      obtain ⟨hc, hdc⟩ := (hg d n).2 (hd.trans hb.1)
      exact ⟨_, hc, hdc, (Ordinal.le_iSup (g d) n).trans_lt (hb.2 d hd)⟩
    obtain ⟨c, hc, _, hcb⟩ := co a hab
    exact (h n).2.2 b hb.1 ⟨c, hc, hcb⟩ co
  · rintro a ha ⟨b,hb,hba⟩ co
    refine mem_iInter.mpr fun n => (h n).2.2 a ha ⟨b, mem_iInter.mp hb n, hba⟩ ?_
    intro d hd
    obtain ⟨c,hc,t⟩ := co d hd
    exact ⟨c, mem_iInter.mp hc n, t⟩

lemma both {C D : Set O} (h : IsClub C) (k : IsClub D) : IsClub (C ∩ D) := by
  have t := inter (fun n => if n = 0 then C else D) (by intro n; split <;> assumption)
  have e : (⋂ n : ℕ, if n = 0 then C else D) = C ∩ D := by
    ext x
    rw [mem_iInter]
    exact ⟨fun hx => ⟨hx 0, hx 1⟩, fun hx n => by split; exact hx.1; exact hx.2⟩
  rwa [e] at t

lemma ch (h : Diamond) : continuum.{0} = aleph 1 := by
  obtain ⟨A, _, guess⟩ := h
  have ex : ∀ X : Set ℕ, ∃ a : W, ∀ n : ℕ, n ∈ X ↔ (n : O) ∈ A a.val := by
    intro X
    obtain ⟨a, ha, _, he⟩ := guess ((fun n : ℕ => (n : O)) '' X)
      (by rintro _ ⟨n,_,rfl⟩; exact (natCast_lt_omega0 n).trans omega0_lt_omega_one)
      _ (tail _ omega0_lt_omega_one)
    refine ⟨⟨a,ha.2⟩, fun n => ?_⟩
    change n ∈ X ↔ (n : O) ∈ A a
    rw [← he, mem_inter_iff, mem_Iio, and_iff_left ((natCast_lt_omega0 n).trans ha.1)]
    simp
  choose g hg using ex
  have inj : Function.Injective g := by
    intro X Y e
    ext n
    rw [hg X n, hg Y n, e]
  have t := Cardinal.lift_mk_le_lift_mk_of_injective inj
  apply le_antisymm _ aleph_one_le_continuum
  apply Cardinal.lift_le.{1,0}.mp
  simpa [W, omega1, Cardinal.mk_Iio_ordinal, mk_set_nat] using t

structure Coding where
  p : O → O → O
  bound : ∀ x y, p x y < omega1
  inj : ∀ {x y z w}, x < omega1 → y < omega1 → z < omega1 → w < omega1 →
    p x y = p z w → x = z ∧ y = w

lemma coding : Nonempty Coding := by
  obtain ⟨e⟩ := square
  let r : O → W := fun x => if h : x < omega1 then ⟨x,h⟩ else
    ⟨omega0, omega0_lt_omega_one⟩
  refine ⟨⟨fun x y => (e (r x, r y)).val, fun _ _ => (e _).property, ?_⟩⟩
  intro x y z w hx hy hz hw h
  have t := e.injective (Subtype.ext h : e (r x, r y) = e (r z, r w))
  simpa [Subtype.ext_iff,r,hx,hy,hz,hw] using t

lemma pairClub (k : Coding) :
    ∃ D, IsClub D ∧ ∀ a ∈ D, ∀ x < a, ∀ y < a, k.p x y < a := by
  let g := fun b : O => fun i : Iio (Order.succ b) × Iio (Order.succ b) =>
    k.p i.1.val i.2.val
  let f := fun b => ⨆ i, g b i
  have hf : ∀ b < omega1, f b < omega1 := by
    intro b hb
    let _ := count (step hb)
    exact Ordinal.iSup_lt_omega_one fun i => k.bound _ _
  refine ⟨_, closure f hf, fun a ha x hx y hy => ?_⟩
  exact (Ordinal.le_iSup (g (max x y))
    (⟨x, Order.lt_succ_of_le (le_max_left x y)⟩,
     ⟨y, Order.lt_succ_of_le (le_max_right x y)⟩)).trans_lt (ha.2 _ (max_lt hx hy))

lemma strong (k : Coding) (h : DiamondMinus) : Diamond := by
  obtain ⟨B, _, guess⟩ := h
  let A := fun (n : ℕ) (a : O) => {x | x < a ∧ k.p n x ∈ B a n}
  by_contra bad
  have fail : ∀ n : ℕ, ∃ X : Set O, ∃ C : Set O, IsClub C ∧ X ⊆ Iio omega1 ∧
      ∀ a ∈ C, X ∩ Iio a ≠ A n a := by
    intro n
    by_contra no
    apply bad
    refine ⟨A n, fun _ _ _ hx => hx.1, fun X hx C hc => ?_⟩
    by_contra miss
    exact no ⟨X, C, hc, hx, fun a ha e => miss ⟨a, ha, hc.1 _ ha, e⟩⟩
  choose X C hc hx miss using fail
  let Y : Set O := {z | ∃ n : ℕ, ∃ x ∈ X n, k.p n x = z}
  have hy : Y ⊆ Iio omega1 := by
    rintro _ ⟨n,x,_,rfl⟩
    exact k.bound _ _
  obtain ⟨D,hd,cp⟩ := pairClub k
  obtain ⟨a, ⟨⟨ha,had⟩,hac⟩, haw, n, he⟩ :=
    guess Y hy _ (both (both (tail _ omega0_lt_omega_one) hd) (inter C hc))
  apply miss n a (mem_iInter.mp hac n)
  ext x
  change (x ∈ X n ∧ x < a) ↔ x < a ∧ k.p n x ∈ B a n
  rw [← he]
  have hn := (natCast_lt_omega0 n).trans ha.1
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h2, ⟨n,x,h1,rfl⟩, cp a had _ hn _ h2⟩
  · rintro ⟨h2, ⟨m,y,hm,e⟩, _⟩
    obtain ⟨emn,ey⟩ := k.inj ((natCast_lt_omega0 m).trans omega0_lt_omega_one)
      (hx m hm) (hn.trans haw) (h2.trans haw) e
    have eq : m = n := by exact_mod_cast emn
    subst m
    subst y
    exact ⟨hm,h2⟩

lemma funcs (k : Coding) (h : Diamond) : DiamondFunc := by
  obtain ⟨A, _, guess⟩ := h
  have ex : ∀ a x : O, ∃ y : O, (∃ z < omega1, k.p x z ∈ A a) →
      y < omega1 ∧ k.p x y ∈ A a := by
    intro a x
    by_cases t : ∃ z < omega1, k.p x z ∈ A a
    · obtain ⟨z,hz,hp⟩ := t
      exact ⟨z,fun _ => ⟨hz,hp⟩⟩
    exact ⟨0,fun e => (t e).elim⟩
  choose G hg using ex
  refine ⟨G, fun f hf C hc => ?_⟩
  let Y : Set O := {z | ∃ x < omega1, k.p x (f x) = z}
  have hy : Y ⊆ Iio omega1 := by
    rintro _ ⟨x,_,rfl⟩
    exact k.bound _ _
  obtain ⟨D,hd,cp⟩ := pairClub k
  obtain ⟨a, ⟨⟨ha,had⟩,haf⟩, haw, he⟩ :=
    guess Y hy _ (both (both hc hd) (closure f hf))
  refine ⟨a, ha, haw, fun x hx => ?_⟩
  have hw := hx.trans haw
  have mem : k.p x (f x) ∈ A a := by
    rw [← he]
    exact ⟨⟨x,hw,rfl⟩, cp a had _ hx _ (haf.2 x hx)⟩
  obtain ⟨hgw,hp⟩ := hg a x ⟨_, hf x hw, mem⟩
  rw [← he] at hp
  obtain ⟨y,hyw,e⟩ := hp.1
  obtain ⟨rfl,eq⟩ := k.inj hyw (hf _ hyw) hw hgw e
  exact eq

lemma sets (h : DiamondFunc) : Diamond := by
  classical
  obtain ⟨G,guess⟩ := h
  refine ⟨fun a => {x | x < a ∧ G a x = 1}, fun _ _ _ hx => hx.1,
    fun X _ C hc => ?_⟩
  let f : O → O := fun x => if x ∈ X then 1 else 0
  have hf : ∀ x < omega1, f x < omega1 := by
    intro x _
    unfold f
    split <;> apply lt_trans _ omega0_lt_omega_one <;> simp
  obtain ⟨a,ha,haw,he⟩ := guess f hf C hc
  refine ⟨a,ha,haw,?_⟩
  ext x
  change (x ∈ X ∧ x < a) ↔ x < a ∧ G a x = 1
  by_cases hx : x < a
  · rw [← he x hx]
    by_cases t : x ∈ X <;> simp [hx,f,t]
  simp [hx]

end Guess

theorem OMA.solution : type_of% @OMA.S_mo_353331.main := by
  obtain ⟨k⟩ := Guess.coding
  refine ⟨Guess.tail, Guess.inter, Guess.ch, ⟨?_, Guess.strong k⟩, Guess.funcs k, Guess.sets⟩
  rintro ⟨A,sub,guess⟩
  refine ⟨fun a _ => A a, fun a ha _ => sub a ha, fun X hx C hc => ?_⟩
  obtain ⟨a,ha,haw,e⟩ := guess X hx C hc
  exact ⟨a,ha,haw,0,e⟩
