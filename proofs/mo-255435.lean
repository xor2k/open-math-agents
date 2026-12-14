import OMAStatements.S_mo_255435
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

namespace TreeAux
open Cardinal Ordinal OMA.S_mo_255435

abbrev I := Set.Iio (ω₁ : Ordinal.{0})

lemma small (a : I) : Countable (Set.Iio a) := by
  have h : Countable (Set.Iio a.val) := by
    rw [← mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, lift_le_aleph0, ← lt_aleph_one_iff,
      ← Cardinal.lt_ord, ord_aleph]
    exact a.property
  exact Function.Injective.countable (f := fun x : Set.Iio a =>
    (⟨x.val.val, x.property⟩ : Set.Iio a.val))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : Set.Iio a.val => z.val) e)))

lemma big : ¬ Countable I := by
  rw [← mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, lift_le_aleph0, card_omega]
  exact aleph0_lt_aleph_one.not_ge

def Thin (a : I) (f : I → ℕ) := ∀ n, {x | x ≤ a ∧ f x ≤ n}.Finite

def Agree (a : I) (f g : I → ℕ) := {x | x ≤ a ∧ f x ≠ g x}.Finite

def Good (a : I) (g : Set.Iio a → I → ℕ) (f : I → ℕ) :=
  Thin a f ∧ ∀ b, Agree b.val (g b) f

lemma glue (a : I) (g : Set.Iio a → I → ℕ)
    (ht : ∀ b, Thin b.val (g b))
    (hc : ∀ b c, b.val < c.val → Agree b.val (g b) (g c)) :
    ∃ f, Good a g f := by
  classical
  by_cases h : Nonempty (Set.Iio a)
  case neg =>
    refine ⟨fun _ => 0, fun n => (Set.finite_singleton a).subset ?_, fun b => (h ⟨b⟩).elim⟩
    intro x hx
    exact hx.1.eq_or_lt.resolve_right fun l => h ⟨⟨x,l⟩⟩
  let := small a
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio a)
  have ex (x : I) (hx : x < a) : ∃ n, x ≤ (e n).val := by
    obtain ⟨n, hn⟩ := he ⟨x,hx⟩
    exact ⟨n, by rw [hn]⟩
  let k (x : I) := if hx : x < a then Nat.find (ex x hx) else 0
  have cov (x : I) (hx : x < a) : x ≤ (e (k x)).val := by
    simp only [k, dif_pos hx]
    exact Nat.find_spec (ex x hx)
  let f (x : I) := max (k x) (g (e (k x)) x)
  refine ⟨f, ?_, ?_⟩
  · intro n
    refine ((Set.finite_singleton a).union ((Set.finite_Iic n).biUnion
      (fun i _ => ht (e i) n))).subset ?_
    intro x hx
    rcases hx.1.eq_or_lt with rfl | l
    · exact Or.inl rfl
    have hh := max_le_iff.mp hx.2
    exact Or.inr (Set.mem_biUnion (show k x ∈ Set.Iic n from hh.1) ⟨cov x l, hh.2⟩)
  · intro b
    obtain ⟨n, rfl⟩ := he b
    let D (i : ℕ) := {x | x ≤ (e n).val ∧ x ≤ (e i).val ∧ g (e n) x ≠ g (e i) x}
    have hd (i : ℕ) : (D i).Finite := by
      rcases lt_trichotomy (e n) (e i) with l | q | l
      · exact (hc _ _ l).subset fun x hx => ⟨hx.1,hx.2.2⟩
      · exact Set.finite_empty.subset fun x hx => (hx.2.2 (by rw [q])).elim
      · exact (hc _ _ l).subset fun x hx => ⟨hx.2.1,Ne.symm hx.2.2⟩
    refine ((ht (e n) n).union ((Set.finite_Iic n).biUnion
      (fun i _ => hd i))).subset ?_
    intro x hx
    have l := lt_of_le_of_lt hx.1 (e n).property
    have kn : k x ≤ n := by
      simp only [k, dif_pos l]
      exact Nat.find_min' (ex x l) hx.1
    by_cases sm : g (e n) x ≤ n
    · exact Or.inl ⟨hx.1, sm⟩
    refine Or.inr (Set.mem_biUnion (show k x ∈ Set.Iic n from kn) ⟨hx.1,cov x l,?_⟩)
    intro eq
    apply hx.2
    unfold f
    rw [← eq, max_eq_right (kn.trans (le_of_not_ge sm))]

noncomputable def F : I → I → ℕ :=
  wellFounded_lt.fix fun a r =>
    Classical.epsilon (Good a (fun b => r b.val b.property))

lemma goodF (a : I) : Good a (fun b => F b.val) (F a) := by
  apply wellFounded_lt.induction a
  intro a ih
  have step : F a = Classical.epsilon (Good a (fun b => F b.val)) := by
    unfold F
    rw [WellFounded.fix_eq]
  rw [step]
  exact Classical.epsilon_spec (glue a (fun b => F b.val) (fun b => (ih b.val b.property).1)
    (fun b c l => (ih c.val c.property).2 ⟨b.val,l⟩))

def T : Set Node := {t | {x | x < t.height ∧ t.val x ≠ (F t.height x : ℚ)}.Finite}

lemma down (s t : Node) (ht : t ∈ T) (h : nodeLE s t) : s ∈ T := by
  have ha : Agree s.height (F s.height) (F t.height) := by
    rcases h.1.eq_or_lt with e | l
    · rw [e]
      unfold Agree
      simp
    · exact (goodF t.height).2 ⟨s.height,l⟩
  unfold T at *
  simp only [Set.mem_ofPred_eq] at *
  unfold Agree at ha
  refine (ht.union ha).subset ?_
  intro x hx
  by_cases e : F s.height x = F t.height x
  · exact Or.inl ⟨lt_of_lt_of_le hx.1 h.1, by
      rw [← h.2 x hx.1, ← e]
      exact hx.2⟩
  exact Or.inr ⟨hx.1.le,e⟩

lemma level (a : I) : {t ∈ T | t.height = a}.Countable := by
  classical
  let := small a
  let L := {t ∈ T | t.height = a}
  let D (t : L) := {p : Set.Iio a × ℚ |
    t.val.val p.1.val ≠ (F a p.1.val : ℚ) ∧ t.val.val p.1.val = p.2}
  have hd (t : L) : (D t).Finite := by
    have ht : {x | x < a ∧ t.val.val x ≠ (F a x : ℚ)}.Finite := by
      rw [← t.property.2]
      exact t.property.1
    refine Set.Finite.of_injOn (t := {x | x < a ∧ t.val.val x ≠ (F a x : ℚ)})
      (f := fun p => p.1.val) (fun p hp => ⟨p.1.property,hp.1⟩) ?_ ht
    intro p hp q hq e
    exact Prod.ext (Subtype.ext e) (hp.2.symm.trans ((congrArg t.val.val e).trans hq.2))
  rw [Set.countable_coe_iff.symm]
  refine Function.Injective.countable (f := fun t : L => (hd t).toFinset) ?_
  intro s t e
  have eq : D s = D t := by
    simpa using congrArg (fun u : Finset (Set.Iio a × ℚ) => (u : Set (Set.Iio a × ℚ))) e
  have ev : s.val.val = t.val.val := by
    funext x
    by_cases hx : x < a
    · by_cases hs : s.val.val x = (F a x : ℚ)
      · by_cases ht : t.val.val x = (F a x : ℚ)
        · exact hs.trans ht.symm
        have m : (⟨x,hx⟩, t.val.val x) ∈ D t := ⟨ht,rfl⟩
        rw [← eq] at m
        exact m.2
      have m : (⟨x,hx⟩, s.val.val x) ∈ D s := ⟨hs,rfl⟩
      rw [eq] at m
      exact m.2.symm
    rw [s.val.zero_of_ge x (by rw [s.property.2]; exact le_of_not_gt hx),
        t.val.zero_of_ge x (by rw [t.property.2]; exact le_of_not_gt hx)]
  have eh := s.property.2.trans t.property.2.symm
  apply Subtype.ext
  generalize s.val = u at eh ev ⊢
  generalize t.val = v at eh ev ⊢
  cases u
  cases v
  congr

lemma fiber (t : Node) (ht : t ∈ T) (q : ℚ) :
    {x | x < t.height ∧ t.val x = q}.Finite := by
  change {x | x < t.height ∧ t.val x ≠ (F t.height x : ℚ)}.Finite at ht
  by_cases h : ∃ n : ℕ, (n : ℚ) = q
  · obtain ⟨n,rfl⟩ := h
    refine (ht.union ((goodF t.height).1 n)).subset ?_
    intro x hx
    by_cases e : t.val x = (F t.height x : ℚ)
    · have eq : (F t.height x : ℚ) = (n : ℚ) := e.symm.trans hx.2
      exact Or.inr ⟨hx.1.le, (show F t.height x = n by exact_mod_cast eq).le⟩
    exact Or.inl ⟨hx.1,e⟩
  exact ht.subset fun x hx => ⟨hx.1,fun e => h ⟨_, e.symm.trans hx.2⟩⟩

noncomputable def up (x : I) : I :=
  ⟨Order.succ x.val, (isSuccLimit_omega 1).succ_lt x.property⟩

lemma below (x : I) : x < up x := Order.lt_succ x.val

lemma noBranch (b : I → Node) (hb : ∀ a, b a ∈ T ∧ (b a).height = a)
    (hc : ∀ a c, a ≤ c → nodeLE (b a) (b c)) : False := by
  let f (x : I) := (b (up x)).val x
  have hf (q : ℚ) : {x | f x = q}.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding _ hinf
    let g (n : ℕ) := (up (e n).val).val
    let a : I := ⟨⨆ n, g n, Ordinal.iSup_lt_omega_one (f := g) (fun n => (up (e n).val).property)⟩
    let u (n : ℕ) := (e n).val
    have hu : Function.Injective u := fun _ _ h => e.injective (Subtype.ext h)
    have fin : (Set.range u).Finite := by
      refine (fiber (b a) (hb a).1 q).subset ?_
      rintro _ ⟨n,rfl⟩
      have ha : up (u n) ≤ a := Ordinal.le_iSup g n
      refine ⟨by rw [(hb a).2]; exact lt_of_lt_of_le (below _) ha, ?_⟩
      rw [← (hc _ _ ha).2 (u n) (by rw [(hb _).2]; exact below _)]
      exact (e n).property
    exact (Set.infinite_range_of_injective hu) fin
  apply big
  have h := Set.countable_iUnion (fun q => (hf q).countable)
  exact Set.countable_univ_iff.mp (h.mono fun x _ => Set.mem_iUnion.mpr ⟨f x,rfl⟩)

lemma inhabitedLevel (a : I) : {t ∈ T | t.height = a}.Nonempty := by
  let t : Node := ⟨a, fun x => if x < a then (F a x : ℚ) else 0,
    fun x hx => if_neg (not_lt_of_ge hx)⟩
  refine ⟨t, ?_, rfl⟩
  change {x | x < a ∧ t.val x ≠ (F a x : ℚ)}.Finite
  refine Set.finite_empty.subset fun x hx => ?_
  exact (hx.2 (if_pos hx.1)).elim

end TreeAux

open TreeAux

theorem OMA.solution : type_of% @OMA.S_mo_255435.main := by
  refine ⟨T, down, fun a => ⟨inhabitedLevel a, level a⟩, ?_⟩
  rintro ⟨b,hb,hc⟩
  exact noBranch b hb hc
