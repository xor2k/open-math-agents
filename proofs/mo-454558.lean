import OMAStatements.S_mo_454558
import Mathlib

open OMA.S_mo_454558
namespace FanProof
noncomputable section
variable {d r n : ℕ}

abbrev V (n : ℕ) := Fin n → ℤ
abbrev X (m : V n) : LaurentRing n := AddMonoidAlgebra.single m (1 : ℤ)

lemma Xzero : X (0 : V n) = 1 := rfl
lemma Xadd (a b : V n) : X (a + b) = X a * X b := by
  simp [X, AddMonoidAlgebra.single_mul_single]

lemma mono_ext {A : Type} [Ring A] (f g : LaurentRing n →+* A)
    (h : ∀ m, f (X m) = g (X m)) (x : LaurentRing n) : f x = g x := by
  refine AddMonoidAlgebra.induction_on (motive := fun z => f z = g z) x h ?_ ?_
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro k a ha
    rw [map_zsmul, map_zsmul, ha]

def liftV (f : V n →+ V r) := AddMonoidAlgebra.mapDomainRingHom ℤ f
lemma liftX (f : V n →+ V r) (m : V n) : liftV f (X m) = X (f m) :=
  AddMonoidAlgebra.mapDomain_single

lemma multiples {A : Type} [Ring A] (f : V n →+ V r) (q : LaurentRing r →+* A)
    (a : Fin n) (h : q (X (f (Pi.single a 1))) = 1) (k : ℤ) :
    q (X (f (Pi.single a k))) = 1 := by
  induction k using Int.induction_on with
  | zero => simp [Xzero]
  | succ i ih => rw [Pi.single_add, map_add, Xadd, map_mul, ih, h, one_mul]
  | pred i ih =>
    rw [← mul_one (q _), ← h, ← map_mul, ← Xadd, ← map_add, ← Pi.single_add,
      sub_add_cancel]
    rw [ih, h]

def mask (s : Finset (Fin n)) : V n →+ V n where
  toFun m i := if i ∈ s then m i else 0
  map_zero' := by ext; simp
  map_add' x y := by ext i; by_cases h : i ∈ s <;> simp [h]

abbrev P (s : Finset (Fin n)) := liftV (mask s)

lemma splitX (s : Finset (Fin n)) (m : V n) :
    (∏ i ∈ s, X (Pi.single i (m i) : V n)) = X (mask s m) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show mask ∅ m = 0 by ext; simp [mask], Xzero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, ← Xadd]
    congr 1
    ext j
    by_cases h : j = i
    · subst j; simp [mask, hi]
    · simp [mask, h]

variable (F : SmoothFan d r)

lemma diffMem (s : Finset (Fin r)) (hs : s ∉ F.cones) (x : LaurentRing r) :
    (∑ t ∈ s.powerset, (-1 : LaurentRing r) ^ t.card * P t x) ∈
      kStanleyReisnerIdeal F := by
  let I := kStanleyReisnerIdeal F
  refine AddMonoidAlgebra.induction_on (motive := fun z =>
    (∑ t ∈ s.powerset, (-1 : LaurentRing r) ^ t.card * P t z) ∈ I) x ?_ ?_ ?_
  · intro m
    change (∑ t ∈ s.powerset, (-1 : LaurentRing r) ^ t.card * P t (X m)) ∈ I
    have e : (∏ i ∈ s, (1 - X (Pi.single i (m i) : V r))) =
        ∑ t ∈ s.powerset, (-1 : LaurentRing r) ^ t.card * P t (X m) := by
      rw [Finset.prod_sub (fun _ => (1 : LaurentRing r)) (fun i => X (Pi.single i (m i) : V r))]
      simp only [Finset.prod_const_one, mul_one, splitX, P, liftX]
    rw [← e]
    have dv : (∏ i ∈ s, (1 - laurentGen r i)) ∣
        ∏ i ∈ s, (1 - X (Pi.single i (m i) : V r)) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
      let J : Ideal (LaurentRing r) := Ideal.span {1 - laurentGen r i}
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq (I := J)).mp
      rw [map_one]
      symm
      apply multiples (AddMonoidHom.id (V r)) (Ideal.Quotient.mk J) i
      rw [← map_one (Ideal.Quotient.mk J)]
      exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
    obtain ⟨y, hy⟩ := dv
    rw [hy]
    exact I.mul_mem_right y (Ideal.subset_span ⟨s, hs, rfl⟩)
  · intro a b ha hb
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact I.add_mem ha hb
  · intro k a ha
    simp only [map_zsmul, mul_smul_comm, ← Finset.smul_sum]
    exact I.toAddSubgroup.zsmul_mem ha k

lemma kernel (x : LaurentRing r)
    (hx : ∀ s ∈ F.cones, P s x = 0) : x ∈ kStanleyReisnerIdeal F := by
  let I := kStanleyReisnerIdeal F
  have aux (s : Finset (Fin r)) : P s x ∈ I := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases h : s ∈ F.cones
      · rw [hx s h]; exact I.zero_mem
      have hd := diffMem F s h x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl s))] at hd
      have hs : (∑ t ∈ s.powerset.erase s, (-1 : LaurentRing r) ^ t.card * P t x) ∈ I := by
          apply I.sum_mem
          intro t ht
          obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
          exact I.mul_mem_left _ (ih t (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.mem_powerset.mp ht, hne⟩))
      have hh := I.sub_mem hd hs
      rw [add_sub_cancel_right] at hh
      have hm := I.mul_mem_left ((-1 : LaurentRing r) ^ s.card) hh
      rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hm
  have he : P Finset.univ x = x := by
    refine mono_ext _ (RingHom.id _) ?_ x
    intro m
    rw [P, liftX, show mask Finset.univ m = m by ext; simp [mask]]
    rfl
  rw [← he]
  exact aux _

abbrev Cone (F : SmoothFan d r) := {s // s ∈ F.cones}
abbrev Q (s : Finset (Fin r)) := Ideal.Quotient.mk (conePerpIdeal F s)

def pairV : V d →+ V r where
  toFun m i := ∑ a, m a * F.rays i a
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_mul, Finset.sum_add_distrib]

lemma same (s : Finset (Fin r)) (a b : V d)
    (h : ∀ i ∈ s, pairV F a i = pairV F b i) :
    Q F s (X a) = Q F s (X b) := by
  have e : Q F s (X (a - b)) = Q F s 1 := by
    apply Ideal.Quotient.eq.mpr
    refine Ideal.subset_span ⟨a - b, ?_, rfl⟩
    intro i hi
    change pairV F (a - b) i = 0
    rw [map_sub, Pi.sub_apply, h i hi, sub_self]
  calc
    _ = Q F s (X (a - b + b)) := by rw [sub_add_cancel]
    _ = _ := by rw [Xadd, map_mul, e, map_one, one_mul]

def dual (s : Cone F) (i : Fin r) : V d :=
  if hi : i ∈ s.val then (F.smooth s.property).choose ⟨i, hi⟩ else 0

def sectionV (s : Cone F) : V r →+ V d where
  toFun m := ∑ i, m i • dual F s i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

lemma dual_spec (s : Cone F) (m : V r) (j : Fin r) (hj : j ∈ s.val) :
    pairV F (sectionV F s m) j = m j := by
  change pairV F (∑ i, m i • dual F s i) j = _
  rw [map_sum, Finset.sum_apply]
  have e (i : Fin r) : pairV F (dual F s i) j = if i = j then 1 else 0 := by
    by_cases hi : i ∈ s.val
    · rw [dual, dif_pos hi]
      simpa only [pairV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Subtype.mk.injEq] using
        (F.smooth s.property).choose_spec ⟨i, hi⟩ ⟨j, hj⟩
    · have h : i ≠ j := by rintro rfl; contradiction
      simp [dual, hi, h]
  simp only [map_zsmul, Pi.smul_apply, e]
  simp

def chart (s : Cone F) := (Q F s.val).comp (liftV (sectionV F s))

lemma chartX (s : Cone F) (m : V r) :
    chart F s (X m) = Q F s.val (X (sectionV F s m)) := by
  rw [chart, RingHom.comp_apply, liftX]

def back (s : Finset (Fin r)) : (CharRing d ⧸ conePerpIdeal F s) →+* LaurentRing r :=
  Ideal.Quotient.lift _ ((P s).comp (liftV (pairV F))) (by
    intro x hx
    suffices h : conePerpIdeal F s ≤ RingHom.ker ((P s).comp (liftV (pairV F))) from h hx
    apply Ideal.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    change ((P s).comp (liftV (pairV F))) (X m - 1) = 0
    rw [map_sub, map_one, RingHom.comp_apply, liftX, P, liftX]
    have he : mask s (pairV F m) = 0 := by
      ext i
      by_cases hi : i ∈ s <;> simp [mask, hi, pairV, hm]
    rw [he, Xzero, sub_self])

lemma backQ (s : Finset (Fin r)) (c : CharRing d) :
    back F s (Q F s c) = P s (liftV (pairV F) c) := rfl

lemma back_chart (s : Cone F) (x : LaurentRing r) :
    back F s.val (chart F s x) = P s.val x := by
  refine mono_ext ((back F s.val).comp (chart F s)) _ ?_ x
  intro m
  rw [RingHom.comp_apply, chartX, backQ, liftX, P, liftX, liftX]
  congr 1
  ext i
  by_cases hi : i ∈ s.val <;> simp [mask, hi, dual_spec]

lemma chart_pair (s : Cone F) (c : CharRing d) :
    chart F s (liftV (pairV F) c) = Q F s.val c := by
  refine mono_ext ((chart F s).comp (liftV (pairV F))) _ ?_ c
  intro m
  rw [RingHom.comp_apply, liftX, chartX]
  exact same F _ _ _ (dual_spec F s _)

lemma res_chart (s t : Cone F) (h : t.val ⊆ s.val) (x : LaurentRing r) :
    coneRes F h (chart F s x) = chart F t x := by
  refine mono_ext ((coneRes F h).comp (chart F s)) _ ?_ x
  intro m
  rw [RingHom.comp_apply, chartX, chartX]
  change Q F t.val (X (sectionV F s m)) = _
  apply same
  intro i hi
  rw [dual_spec F s m i (h hi), dual_spec F t m i hi]

lemma chart_mask (s : Cone F) (u : Finset (Fin r)) (h : s.val ⊆ u)
    (x : LaurentRing r) : chart F s (P u x) = chart F s x := by
  refine mono_ext ((chart F s).comp (P u)) _ ?_ x
  intro m
  rw [RingHom.comp_apply, P, liftX, chartX, chartX]
  apply same
  intro i hi
  rw [dual_spec F s _ i hi, dual_spec F s _ i hi]
  simp [mask, h hi]

lemma glue (y : PE F) (l : Finset (Cone F)) :
    ∃ x : LaurentRing r, ∀ s ∈ l, chart F s x = y.val s := by
  induction l using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert s l _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (y.val s)
    let z := liftV (pairV F) c - x
    have hz : chart F s z = y.val s - chart F s x := by
      unfold z
      rw [map_sub, chart_pair]
      exact congrArg (· - chart F s x) hc
    refine ⟨x + P s.val z, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [map_add, chart_mask F t _ (Finset.Subset.refl _), hz, add_sub_cancel]
    let u : Cone F := ⟨s.val ∩ t.val, F.down_closed s.property Finset.inter_subset_left⟩
    have us : u.val ⊆ s.val := Finset.inter_subset_left
    have ut : u.val ⊆ t.val := Finset.inter_subset_right
    have hu : chart F u z = 0 := by
      rw [← res_chart F s u us, hz, map_sub, y.property s u us, res_chart,
        ← res_chart F t u ut, hx t ht, y.property t u ut, sub_self]
    have hp : P t.val (P s.val z) = P u.val z := by
      refine mono_ext ((P t.val).comp (P s.val)) _ ?_ z
      intro m
      simp only [RingHom.comp_apply, P, liftX]
      congr 1
      ext i
      by_cases hi : i ∈ t.val <;> simp [mask, u, hi]
    rw [map_add, hx t ht, ← chart_mask F t t.val (Finset.Subset.refl _) (P s.val z),
      hp, ← back_chart F u, hu, map_zero, map_zero, add_zero]

def globalMap : LaurentRing r →+* PE F where
  toFun x := ⟨fun s => chart F s x, fun s t h => res_chart F s t h x⟩
  map_zero' := Subtype.ext (funext fun s => map_zero (chart F s))
  map_one' := Subtype.ext (funext fun s => map_one (chart F s))
  map_add' x y := Subtype.ext (funext fun s => map_add (chart F s) x y)
  map_mul' x y := Subtype.ext (funext fun s => map_mul (chart F s) x y)

lemma onto : Function.Surjective (globalMap F) := by
  intro y
  obtain ⟨x, hx⟩ := glue F y Finset.univ
  exact ⟨x, Subtype.ext (funext fun s => hx s (Finset.mem_univ _))⟩

lemma ker_eq : kStanleyReisnerIdeal F = RingHom.ker (globalMap F) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    apply RingHom.mem_ker.mpr
    apply Subtype.ext
    funext t
    change chart F t (∏ i ∈ s, (1 - laurentGen r i)) = 0
    rw [map_prod]
    have hn : ¬ s ⊆ t.val := fun h => hs (F.down_closed t.property h)
    obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp hn
    apply Finset.prod_eq_zero hi
    rw [map_sub, map_one]
    change 1 - chart F t (X (Pi.single i 1)) = 0
    rw [← chart_mask F t t.val (Finset.Subset.refl _), P, liftX]
    have he : mask t.val (Pi.single i 1) = 0 := by
      ext j
      by_cases hj : j = i
      · subst j; simp [mask, hit]
      · simp [mask, hj]
    rw [he, Xzero, map_one, sub_self]
  · intro x hx
    apply kernel F x
    intro s hs
    let t : Cone F := ⟨s, hs⟩
    have h : chart F t x = 0 := congrArg (fun y : PE F => y.val t) (RingHom.mem_ker.mp hx)
    change P t.val x = 0
    rw [← back_chart, h, map_zero]

lemma character (m : V d) : globalMap F (charMonomial F m) = rtMap F (X m) := by
  apply Subtype.ext
  funext s
  change chart F s (X (pairV F m)) = Q F s.val (X m)
  rw [← liftX, chart_pair]

lemma mapped : Ideal.map (globalMap F) (multLinearIdeal F) =
    Ideal.map (rtMap F) (augIdeal d) := by
  rw [multLinearIdeal, augIdeal, Ideal.map_span, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨X m - 1, ⟨m, rfl⟩, by rw [map_sub, map_sub, character, map_one, map_one]⟩
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨charMonomial F m - 1, ⟨m, rfl⟩, by rw [map_sub, map_sub, character, map_one, map_one]⟩

lemma ordinary : Nonempty (KPres F ≃+* K0Toric F) := by
  let q := Ideal.Quotient.mk (Ideal.map (rtMap F) (augIdeal d))
  let f := q.comp (globalMap F)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := onto F z
    exact ⟨x, rfl⟩
  have he : kStanleyReisnerIdeal F ⊔ multLinearIdeal F = RingHom.ker f := by
    have h : RingHom.ker f = Ideal.comap (globalMap F) (Ideal.map (rtMap F) (augIdeal d)) := by
      ext x
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [h, ← mapped, Ideal.comap_map_of_surjective _ (onto F), sup_comm, ker_eq]
    rfl
  exact ⟨(Ideal.quotEquivOfEq he).trans (RingHom.quotientKerEquivOfSurjective hf)⟩

lemma finiteRel : multLinearIdeal F =
    Ideal.span {p : LaurentRing r | ∃ a : Fin d, p = charMonomial F (Pi.single a 1) - 1} := by
  let J := Ideal.span {p : LaurentRing r | ∃ a : Fin d, p = charMonomial F (Pi.single a 1) - 1}
  let q := Ideal.Quotient.mk J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨m, rfl⟩
    apply (Ideal.Quotient.eq (I := J)).mp
    change q (X (pairV F m)) = q 1
    rw [map_one, ← liftX]
    have hm : mask Finset.univ m = m := by ext; simp [mask]
    rw [← hm, ← splitX, map_prod, map_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [liftX]
    apply multiples
    rw [← map_one q]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
  · apply Ideal.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, rfl⟩

end
end FanProof

open FanProof

theorem OMA.solution : type_of% @OMA.S_mo_454558.main := by
  intro d r F
  refine ⟨?_, ordinary F, finiteRel F⟩
  refine ⟨(Ideal.quotEquivOfEq (ker_eq F)).trans
    (RingHom.quotientKerEquivOfSurjective (onto F)), ?_⟩
  intro m
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact character F m
