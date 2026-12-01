import OMAStatements.S_mo_110122

open Finset
open scoped BigOperators

namespace TorusCover

section Cubes

-- A cube is specified by its initial vertex and its set of coordinate directions.
private abbrev CubicalCochain (G ι : Type*) := G → Finset ι → ZMod 2
private abbrev EdgeCochain (G ι : Type*) := G → ι → ZMod 2

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
variable (step : ι → G)

private def coboundary (B : CubicalCochain G ι) : CubicalCochain G ι := fun x s =>
  ∑ d ∈ s, (B (x + step d) (s.erase d) + B x (s.erase d))

private def prepend (a : EdgeCochain G ι) (B : CubicalCochain G ι) : CubicalCochain G ι :=
  fun x s => ∑ d ∈ s, a x d * B (x + step d) (s.erase d)

private def gradient (f : G → ZMod 2) : EdgeCochain G ι := fun x d => f (x + step d) + f x

private def Closed (a : EdgeCochain G ι) : Prop :=
  ∀ x d e, a x d + a (x + step d) e = a x e + a (x + step e) d

private theorem double_sum_swap {R : Type*} [AddCommMonoid R] (s : Finset ι)
    (F : ι → ι → R) :
    (∑ d ∈ s, ∑ e ∈ s.erase d, F d e) = ∑ d ∈ s, ∑ e ∈ s.erase d, F e d := by
  classical
  simp only [← filter_ne', sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : d = e
  · subst d
    rfl
  · simp [h, Ne.symm h]

private theorem self_add (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

private theorem sum_pair_zero (s : Finset ι) (F : ι → ι → ZMod 2)
    (h : ∀ i j, F i j = F j i) :
    (∑ d ∈ s, ∑ e ∈ s.erase d, F d e) = 0 := by
  calc
    (∑ d ∈ s, ∑ e ∈ s.erase d, F d e) =
        ∑ p ∈ s.sigma (fun d => s.erase d), F p.1 p.2 :=
      Finset.sum_sigma' s (fun d => s.erase d) F
    _ = 0 := ?_
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    change F p.1 p.2 + F p.2 p.1 = 0
    rw [← h, self_add]
  · intro p hp _
    have hn := (mem_erase.mp (mem_sigma.mp hp).2).1
    exact fun he => hn (congrArg Sigma.fst he)
  · intro p hp
    obtain ⟨hd, he⟩ := mem_sigma.mp hp
    obtain ⟨hne, he⟩ := mem_erase.mp he
    exact mem_sigma.mpr ⟨he, mem_erase.mpr ⟨Ne.symm hne, hd⟩⟩
  · intro p hp
    rfl

-- Taking the cup product with a closed edge cochain commutes with the coboundary.
private theorem coboundary_prepend {a : EdgeCochain G ι} (ha : Closed step a)
    (B : CubicalCochain G ι) :
    coboundary step (prepend step a B) = prepend step a (coboundary step B) := by
  funext x s
  simp only [coboundary, prepend, sum_add_distrib, mul_add, mul_sum]
  rw [double_sum_swap s (fun d e =>
    a x e * B (x + step e) ((s.erase d).erase e))]
  simp only [erase_right_comm]
  congr 1
  apply eq_of_sub_eq_zero
  rw [← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  apply sum_pair_zero
  intro d e
  have hh := ha x d e
  have hh' : a (x + step d) e - a x d = a (x + step e) d - a x e := by
    have h₁ := self_add (a x d)
    have h₂ := self_add (a x e)
    linear_combination hh - h₁ + h₂
  rw [← sub_mul, ← sub_mul, hh']
  congr 2
  · abel
  · exact erase_right_comm

private theorem coboundary_mul (f : G → ZMod 2) (B : CubicalCochain G ι) :
    coboundary step (fun x s => f x * B x s) =
      fun x s => prepend step (gradient step f) B x s + f x * coboundary step B x s := by
  funext x s
  simp only [coboundary, prepend, gradient, mul_sum, ← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have h := self_add (f x * B (x + step d) (s.erase d))
  linear_combination -h

private theorem prepend_add (a : EdgeCochain G ι) (B C : CubicalCochain G ι) :
    prepend step a (B + C) = prepend step a B + prepend step a C := by
  funext x s
  simp [prepend, mul_add, sum_add_distrib]

private theorem prepend_edge_add (a b : EdgeCochain G ι) (B : CubicalCochain G ι) :
    prepend step (a + b) B = prepend step a B + prepend step b B := by
  funext x s
  simp [prepend, add_mul, sum_add_distrib]

private theorem coboundary_add (B C : CubicalCochain G ι) :
    coboundary step (B + C) = coboundary step B + coboundary step C := by
  funext x s
  simp [coboundary, sum_add_distrib, add_add_add_comm]

private def cupList (a : ι → EdgeCochain G ι) : List ι → CubicalCochain G ι
  | [] => fun _ s => if s = ∅ then 1 else 0
  | i :: l => prepend step (a i) (cupList a l)

private theorem coboundary_cupList (a : ι → EdgeCochain G ι) (ha : ∀ i, Closed step (a i))
    (l : List ι) :
    coboundary step (cupList step a l) = 0 := by
  induction l with
  | nil =>
    funext x s
    simp only [coboundary, cupList, self_add, sum_const_zero, Pi.zero_apply]
  | cons i l ih =>
    rw [cupList, coboundary_prepend step (ha i), ih]
    ext x s
    simp [prepend]

-- Changing the factors by coboundaries changes the cup product by a coboundary.
private theorem cupList_difference (a b : ι → EdgeCochain G ι) (f : ι → G → ZMod 2)
    (ha : ∀ i, Closed step (a i)) (hb : ∀ i, Closed step (b i))
    (hab : ∀ i, a i = b i + gradient step (f i)) (l : List ι) :
    ∃ B : CubicalCochain G ι, coboundary step B = cupList step a l + cupList step b l := by
  induction l with
  | nil =>
    refine ⟨0, ?_⟩
    ext x s
    simp [coboundary, cupList, self_add]
  | cons i l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨prepend step (a i) B + fun x s => f i x * cupList step b l x s, ?_⟩
    rw [coboundary_add, coboundary_prepend step (ha i), hB, prepend_add, coboundary_mul,
      coboundary_cupList step b hb]
    have he : prepend step (a i) (cupList step b l) =
        prepend step (b i) (cupList step b l) +
          prepend step (gradient step (f i)) (cupList step b l) := by
      conv_lhs => rw [hab]
      rw [prepend_edge_add]
    rw [cupList, cupList, he]
    funext x s
    simp only [Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
    have h := self_add (prepend step (gradient step (f i)) (cupList step b l) x s)
    linear_combination h

private theorem total_coboundary [Fintype G] (B : CubicalCochain G ι) (s : Finset ι) :
    (∑ x : G, coboundary step B x s) = 0 := by
  simp only [coboundary]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d hd
  rw [sum_add_distrib]
  have h : (∑ x : G, B (x + step d) (s.erase d)) = ∑ x : G, B x (s.erase d) :=
    Equiv.sum_comp (Equiv.addRight (step d)) (fun x => B x (s.erase d))
  rw [h, self_add]

private theorem cupList_standard (l : List ι) (hl : l.Nodup) (x : G) (s : Finset ι) :
    cupList step (fun i _ d => if d = i then 1 else 0) l x s =
      if s = l.toFinset then 1 else 0 := by
  induction l generalizing x s with
  | nil =>
    simp only [cupList, List.toFinset_nil]
    by_cases h : s = ∅ <;> simp [h]
  | cons i l ih =>
    have hi : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
    simp only [cupList, prepend, List.toFinset_cons]
    by_cases hs : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hs (by intro d _ hd; simp [hd])]
      simp only [if_true, one_mul, ih (List.nodup_cons.mp hl).2]
      have h : s.erase i = l.toFinset ↔ s = insert i l.toFinset := by
        constructor
        · intro he
          rw [← he, insert_erase hs]
        · intro he
          rw [he, erase_insert hi]
      simp only [h]
    · have hne : s ≠ insert i l.toFinset := fun h => hs (h ▸ mem_insert_self _ _)
      rw [if_neg hne]
      exact sum_eq_zero fun d hd => by
        have hdi : d ≠ i := fun h => hs (h ▸ hd)
        simp [hdi]

private theorem cupList_zero_of_local (a : ι → EdgeCochain G ι) (l : List ι) (x : G)
    (s : Finset ι) (i : ι) (hi : i ∈ l)
    (h : ∀ t ⊆ s, ∀ d ∈ s \ t, a i (x + ∑ e ∈ t, step e) d = 0) :
    cupList step a l x s = 0 := by
  induction l generalizing x s with
  | nil => simp at hi
  | cons j l ih =>
    rw [cupList, prepend]
    apply sum_eq_zero
    intro d hd
    rcases List.mem_cons.mp hi with rfl | hi
    · have hz := h ∅ (empty_subset _) d (by simpa using hd)
      simpa using congrArg (fun z => z * cupList step a l (x + step d) (s.erase d)) hz
    · suffices hh : cupList step a l (x + step d) (s.erase d) = 0 by simp [hh]
      apply ih _ _ hi
      intro t ht e he
      have hdt : d ∉ t := fun ht' => notMem_erase d s (ht ht')
      have hsub : insert d t ⊆ s := insert_subset hd (ht.trans (erase_subset _ _))
      have he' : e ∈ s \ insert d t := by
        obtain ⟨hes, het⟩ := mem_sdiff.mp he
        obtain ⟨hed, hes⟩ := mem_erase.mp hes
        exact mem_sdiff.mpr ⟨hes, by simp [hed, het]⟩
      simpa only [sum_insert hdt, add_assoc] using h (insert d t) hsub e he'

end Cubes

open Set
open scoped unitInterval

private theorem coordinate_lift {n : ℕ} (U : Set (UnitAddTorus (Fin n))) (hU : IsOpen U)
    [SimplyConnectedSpace U] (i : Fin n) :
    ∃ L : C(U, ℝ), ∀ z : U, (L z : UnitAddCircle) = z.val i := by
  let : LocallyPathConnectedSpace UnitAddCircle :=
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap
      QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  let a : U := Classical.choice inferInstance
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f : C(U, UnitAddCircle) :=
    ⟨fun z => z.val i, (continuous_apply i).comp continuous_subtype_val⟩
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (f a)
  obtain ⟨L, ⟨_, hL⟩, _⟩ := cov.existsUnique_continuousMap_lifts f a r hr
  exact ⟨L, fun z => congrFun hL z⟩

private abbrev Grid (n m : ℕ) := Fin n → ZMod m

private def gridStep {n m : ℕ} (d : Fin n) : Grid n m := Pi.single d 1

private noncomputable def gridPoint {n m : ℕ} [NeZero m] (x : Grid n m) :
    UnitAddTorus (Fin n) := fun i => ZMod.toAddCircle (x i)

private noncomputable def segment {n m : ℕ} [NeZero m] (y : Grid n m) (d : Fin n)
    (u : I) : UnitAddTorus (Fin n) :=
  fun i => gridPoint y i + ((if i = d then (u : ℝ) / m else 0 : ℝ) : UnitAddCircle)

private theorem segment_continuous {n m : ℕ} [NeZero m] (y : Grid n m) (d : Fin n) :
    Continuous (segment y d) := by
  apply continuous_pi
  intro i
  have hc : Continuous fun u : I => if i = d then (u : ℝ) / m else 0 := by
    split_ifs <;> fun_prop
  exact continuous_const.add ((AddCircle.continuous_mk' (1 : ℝ)).comp hc)

private theorem segment_zero {n m : ℕ} [NeZero m] (y : Grid n m) (d : Fin n) :
    segment y d 0 = gridPoint y := by
  funext i
  by_cases h : i = d <;> simp [segment, h]

private theorem segment_one {n m : ℕ} [NeZero m] (y : Grid n m) (d : Fin n) :
    segment y d 1 = gridPoint (y + gridStep d) := by
  funext i
  by_cases h : i = d
  · subst i
    have hc : ZMod.toAddCircle (1 : ZMod m) = (↑(1 / (m : ℝ)) : UnitAddCircle) := by
      simpa using ZMod.toAddCircle_natCast (N := m) 1
    simp [segment, gridPoint, gridStep, hc]
  · simp [segment, gridPoint, gridStep, h, Pi.single_eq_of_ne]

private theorem segment_dist {n m : ℕ} [NeZero m] (x : Grid n m) (t : Finset (Fin n))
    (d : Fin n) (hd : d ∉ t) (u : I) :
    dist (segment (x + ∑ e ∈ t, gridStep e) d u) (gridPoint x) ≤ 1 / (m : ℝ) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  have hsum : (∑ e ∈ t, gridStep (m := m) e) i = if i ∈ t then 1 else 0 := by
    simp only [gridStep, Finset.sum_apply, Finset.sum_pi_single]
  have hone : ZMod.toAddCircle (1 : ZMod m) = (↑(1 / (m : ℝ)) : UnitAddCircle) := by
    simpa using ZMod.toAddCircle_natCast (N := m) 1
  have habs (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      ‖(↑(r / (m : ℝ)) : UnitAddCircle)‖ ≤ 1 / (m : ℝ) :=
    (QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)).trans
      (by rw [abs_of_nonneg (div_nonneg hr hm.le)]; exact div_le_div_of_nonneg_right hr' hm.le)
  change dist (segment (x + ∑ e ∈ t, gridStep e) d u i) (gridPoint x i) ≤ _
  simp only [segment, gridPoint, Pi.add_apply, map_add, hsum, dist_eq_norm]
  rw [add_assoc, add_sub_cancel_left]
  by_cases hi : i ∈ t
  · have hid : i ≠ d := fun he => hd (he ▸ hi)
    simpa [hi, hid, hone] using habs 1 zero_le_one le_rfl
  · by_cases hid : i = d
    · simpa [hi, hid, hd] using habs u u.2.1 u.2.2
    · simp [hi, hid, hm.le]

private theorem lift_segment {n m : ℕ} [NeZero m] {U : Set (UnitAddTorus (Fin n))}
    (i : Fin n) (L : C(U, ℝ)) (hL : ∀ z : U, (L z : UnitAddCircle) = z.val i)
    (y : Grid n m) (d : Fin n) (h : ∀ u, segment y d u ∈ U) :
    L ⟨gridPoint (y + gridStep d), segment_one y d ▸ h 1⟩ =
      L ⟨gridPoint y, segment_zero y d ▸ h 0⟩ + if i = d then 1 / (m : ℝ) else 0 := by
  let p : C(I, U) := ⟨fun u => ⟨segment y d u, h u⟩, (segment_continuous y d).subtype_mk _⟩
  let r (u : I) : ℝ := if i = d then (u : ℝ) / m else 0
  have hr : Continuous r := by
    unfold r
    split_ifs <;> fun_prop
  have h0 : L (p 0) = L ⟨gridPoint y, segment_zero y d ▸ h 0⟩ :=
    congrArg L (Subtype.ext (segment_zero y d))
  have h1 : L (p 1) = L ⟨gridPoint (y + gridStep d), segment_one y d ▸ h 1⟩ :=
    congrArg L (Subtype.ext (segment_one y d))
  have hcomp :
      ((↑) : ℝ → UnitAddCircle) ∘ (L ∘ p) =
        ((↑) : ℝ → UnitAddCircle) ∘ (fun u => L (p 0) + r u) := by
    funext u
    change (↑(L (p u)) : UnitAddCircle) = ↑(L (p 0) + r u)
    rw [AddCircle.coe_add, hL, hL]
    change segment y d u i = segment y d 0 i + (r u : UnitAddCircle)
    rw [segment_zero]
    rfl
  have he := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    (L.continuous.comp p.continuous) (continuous_const.add hr) hcomp 0
      (by change L (p 0) = L (p 0) + r 0; simp [r])
  have he1 := congrFun he 1
  change L (p 1) = L (p 0) + r 1 at he1
  change L (p 1) = L (p 0) + (if i = d then 1 / (m : ℝ) else 0) at he1
  rwa [h1, h0] at he1

-- Along an edge inside the open set, the scaled lift increases by one in its
-- coordinate direction and is constant in all other directions.
private noncomputable def potential {n m : ℕ} [NeZero m] {U : Set (UnitAddTorus (Fin n))}
    (L : C(U, ℝ)) (y : Grid n m) : ZMod 2 := by
  classical
  exact if h : gridPoint y ∈ U then
    ((⌊(m : ℝ) * L ⟨gridPoint y, h⟩⌋ : ℤ) : ZMod 2) else 0

private theorem corrected_zero {n m : ℕ} [NeZero m] {U : Set (UnitAddTorus (Fin n))}
    (i : Fin n) (L : C(U, ℝ)) (hL : ∀ z : U, (L z : UnitAddCircle) = z.val i)
    (y : Grid n m) (d : Fin n) (h : ∀ u, segment y d u ∈ U) :
    (if d = i then 1 else 0) + gradient gridStep (potential L) y d = 0 := by
  have hy : gridPoint y ∈ U := segment_zero y d ▸ h 0
  have hy' : gridPoint (y + gridStep d) ∈ U := segment_one y d ▸ h 1
  have he := lift_segment i L hL y d h
  simp only [gradient, potential, dif_pos hy, dif_pos hy', he]
  by_cases hh : d = i
  · subst d
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    simp only [if_true, mul_add, mul_one_div, div_self hm, Int.floor_add_one,
      Int.cast_add, Int.cast_one]
    have hf := self_add ((⌊(m : ℝ) * L ⟨gridPoint y, hy⟩⌋ : ℤ) : ZMod 2)
    have htwo := self_add (1 : ZMod 2)
    linear_combination hf + htwo
  · simp [hh, Ne.symm hh, self_add]

private theorem torus_lower (n : ℕ)
    (U : Fin n → Set (UnitAddTorus (Fin n)))
    (hU : ∀ i, IsOpen (U i) ∧ SimplyConnectedSpace (U i))
    (hcover : ⋃ i, U i = univ) : False := by
  classical
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (hU i).1) (by rw [hcover])
  -- The grid has odd cardinality, and each cube lies in a single cover member.
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  let m := 2 * k + 1
  have hm : 0 < m := by dsimp [m]; omega
  let : NeZero m := ⟨hm.ne'⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsmall : 1 / (m : ℝ) < δ := by
    apply (div_lt_iff₀ hm').2
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by dsimp [m]; omega)
    have h := (div_lt_iff₀ hδ).1 (hk.trans_le hkm)
    rwa [mul_comm] at h
  have hLift (i : Fin n) : ∃ L : C(U i, ℝ), ∀ z : U i, (L z : UnitAddCircle) = z.val i := by
    let := (hU i).2
    exact coordinate_lift (U i) (hU i).1 i
  choose L hL using hLift
  let b (i : Fin n) (_ : Grid n m) (d : Fin n) : ZMod 2 := if d = i then 1 else 0
  let a (i : Fin n) := b i + gradient gridStep (potential (L i))
  have hb (i : Fin n) : Closed gridStep (b i) := by
    intro x d e
    exact add_comm _ _
  have ha (i : Fin n) : Closed gridStep (a i) := by
    intro x d e
    simp only [a, Pi.add_apply, gradient]
    have hde : x + gridStep d + gridStep e = x + gridStep e + gridStep d := add_right_comm _ _ _
    rw [hde]
    have hd := self_add (potential (L i) (x + gridStep d))
    have he := self_add (potential (L i) (x + gridStep e))
    linear_combination hd - he
  let l := List.ofFn (fun i : Fin n => i)
  have hl : l.Nodup := List.nodup_ofFn_ofInjective Function.injective_id
  have hl' : l.toFinset = Finset.univ := by ext i; simp [l]
  -- Each cube has one corrected factor that vanishes on all its edges.
  have haz (x : Grid n m) : cupList gridStep a l x Finset.univ = 0 := by
    obtain ⟨i, hi⟩ := hball (gridPoint x) (mem_univ _)
    apply cupList_zero_of_local _ _ _ _ _ i (by simp [l])
    intro t ht d hd
    have hdt := (mem_sdiff.mp hd).2
    apply corrected_zero i (L i) (hL i)
    intro u
    exact hi ((segment_dist x t d hdt u).trans_lt hsmall)
  have hbo (x : Grid n m) : cupList gridStep b l x Finset.univ = 1 := by
    simpa [b, hl'] using cupList_standard (gridStep (m := m)) l hl x Finset.univ
  obtain ⟨B, hB⟩ :=
    cupList_difference gridStep a b (fun i => potential (L i)) ha hb (fun _ => rfl) l
  have hsum := total_coboundary gridStep B Finset.univ
  simp only [hB, Pi.add_apply, haz, hbo, zero_add, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] at hsum
  have hodd : Odd m := ⟨k, rfl⟩
  rw [hodd.natCast_zmod_two, one_pow] at hsum
  exact one_ne_zero hsum

open OMA.S_mo_110122

private def subtypePiHomeomorph {ι X : Type*} [TopologicalSpace X] (S : ι → Set X) :
    {x : ι → X // ∀ j, x j ∈ S j} ≃ₜ (∀ j, S j) where
  toEquiv := Equiv.subtypePiEquivPi
  continuous_toFun := continuous_pi fun j =>
    ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).subtype_mk _

-- Each coordinate rules out at most one of the proposed punctures.
private theorem torus_upper (n : ℕ) :
    ∃ U : Fin (n + 1) → Set (UnitAddTorus (Fin n)), IsSimplyConnectedOpenCover U := by
  classical
  let r (i : Fin (n + 1)) : ℝ := (i : ℕ) / (n + 1 : ℝ)
  let p (i : Fin (n + 1)) : UnitAddCircle := ↑(r i)
  have hr (i : Fin (n + 1)) : r i ∈ Ico (0 : ℝ) (0 + 1) := by
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    refine ⟨by dsimp [r]; positivity, ?_⟩
    rw [zero_add]
    exact (div_lt_one hn).2 (by exact_mod_cast i.isLt)
  have hp : Function.Injective p := by
    intro i j h
    have hij := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hr i) (hr j)).1 h
    apply Fin.ext
    have hden : (n + 1 : ℝ) ≠ 0 := by positivity
    have he : (i.val : ℝ) = j.val := (div_left_inj' hden).1 hij
    exact_mod_cast he
  let U (i : Fin (n + 1)) : Set (UnitAddTorus (Fin n)) := {x | ∀ j, x j ≠ p i}
  refine ⟨U, ⟨fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · have he : U i = ⋂ j : Fin n, (fun x : UnitAddTorus (Fin n) => x j) ⁻¹' {p i}ᶜ := by
      ext x
      simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun j => isOpen_compl_singleton.preimage (continuous_apply j)
  · let arc := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (r i)
    let V : Set (Fin n → ℝ) := {x | ∀ j, x j ∈ arc.source}
    have hV : Convex ℝ V := by
      have he : V = Set.univ.pi (fun _ : Fin n => Ioo (r i) (r i + 1)) := by
        ext x
        simp [V, arc]
      rw [he]
      exact convex_pi fun _ _ => convex_Ioo _ _
    have hne : V.Nonempty := ⟨fun _ => r i + 1 / 2, fun _ =>
      ⟨by linarith, by linarith⟩⟩
    let : ContractibleSpace V := hV.contractibleSpace hne
    let e : U i ≃ₜ V :=
      (subtypePiHomeomorph (fun _ : Fin n => arc.target)).trans <|
        (Homeomorph.piCongrRight fun _ : Fin n => arc.toHomeomorphSourceTarget.symm).trans
          (subtypePiHomeomorph (fun _ : Fin n => arc.source)).symm
    exact e.toHomotopyEquiv.simplyConnectedSpace
  · apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have h (i : Fin (n + 1)) : ∃ j : Fin n, x j = p i := by
      have hi : x ∉ U i := fun hi => hx (mem_iUnion_of_mem i hi)
      simpa only [U, mem_ofPred_eq, not_forall, not_not] using hi
    choose j hj using h
    have hj' : Function.Injective j := by
      intro i k he
      apply hp
      rw [← hj i, ← hj k, he]
    have := Fintype.card_le_of_injective j hj'
    simp at this

end TorusCover

theorem OMA.solution : type_of% @OMA.S_mo_110122.main := by
  intro n _
  refine ⟨?_, TorusCover.torus_upper n⟩
  rintro ⟨U, hU, hcover⟩
  exact TorusCover.torus_lower n U hU hcover
