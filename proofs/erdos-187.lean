import OMAStatements.S_erdos_187

open Filter Finset
open scoped Topology

namespace OMA.Erdos187

open OMA.S_erdos_187

private lemma monoAP_mono {c : ℤ → Bool} {d L K : ℕ} (h : HasMonoAP c d L)
    (hk : K ≤ L) : HasMonoAP c d K := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, fun i hi => hab i (hi.trans_le hk)⟩

/-- The Hales–Jewett box argument used in
`Erdos1186.erdos_1186.variants.van_der_waerden`. -/
private lemma uniform_progression (k : ℕ) :
    ∃ B : ℕ, k ≤ B ∧ ∀ c : ℤ → Bool, ∃ d ∈ Icc (k + 1) B, HasMonoAP c d (k + 1) := by
  classical
  obtain ⟨ι, _, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (k + 1)) Bool
  let z : Fin (k + 1) := ⟨0, by omega⟩
  refine ⟨(k + 1) * (Fintype.card ι + 1), ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right (k + 1) (by omega : 0 < Fintype.card ι + 1)
    omega
  · intro c
    obtain ⟨l, b, hb⟩ := hι (fun v => c ((k + 1 : ℕ) * ∑ j, (v j : ℤ)))
    let S : Finset ι := univ.filter (fun j => l.idxFun j = none)
    have hS : 0 < S.card := card_pos.mpr ⟨l.proper.choose, by simp [S, l.proper.choose_spec]⟩
    refine ⟨(k + 1) * S.card, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.le_mul_of_pos_right _ hS
    · exact Nat.mul_le_mul_left _ ((card_le_univ S).trans (Nat.le_succ _))
    · refine ⟨(k + 1 : ℕ) * ∑ j, (l z j : ℤ), b, fun i hi => ?_⟩
      have hterm (j : ι) :
          (l ⟨i, hi⟩ j : ℤ) = (l z j : ℤ) +
            if l.idxFun j = none then (i : ℤ) else 0 := by
        cases h : l.idxFun j <;> simp [h, z]
      have hsum : ∑ j, (l ⟨i, hi⟩ j : ℤ) = (∑ j, (l z j : ℤ)) + S.card * (i : ℤ) := by
        simp only [hterm, sum_add_distrib, ← sum_filter, sum_const, S, nsmul_eq_mul]
      have hc := hb ⟨i, hi⟩
      change c ((↑(k + 1 : ℕ) : ℤ) * ∑ j, (l ⟨i, hi⟩ j : ℤ)) = b at hc
      rw [hsum] at hc
      convert hc using 2
      push_cast
      ring

private lemma divergent_works : ∃ f : ℕ → ℕ, Works f ∧ Tendsto f atTop atTop := by
  classical
  choose B hB hAP using uniform_progression
  have hex (d : ℕ) : ∃ k, d ≤ B k := ⟨d, hB d⟩
  let f (d : ℕ) := Nat.find (hex d)
  have hf (d : ℕ) : d ≤ B (f d) := Nat.find_spec (hex d)
  refine ⟨f, ?_, tendsto_atTop.2 fun k => ?_⟩
  · intro c
    apply Set.infinite_of_forall_exists_gt
    intro k
    obtain ⟨d, hd, hap⟩ := hAP k c
    obtain ⟨hkd, hdB⟩ := mem_Icc.mp hd
    exact ⟨d, ⟨by omega, monoAP_mono hap
      ((Nat.find_min' (hex d) hdB).trans (Nat.le_succ _))⟩, by omega⟩
  · refine eventually_atTop.2 ⟨(range k).sup B + 1, fun d hd => ?_⟩
    by_contra! h
    have := le_sup (f := B) (mem_range.mpr h : f d ∈ range k)
    have := hf d
    omega

section FiniteColorings

variable {α ι : Type} [DecidableEq α]

/-- A subset represents the vertices of one colour. Only edges contained in the
current vertex set constrain the colouring. -/
private noncomputable def good (I : Finset ι) (E : ι → Finset α) (V : Finset α) :
    Finset (Finset α) := by
  classical
  exact V.powerset.filter fun s =>
    ∀ i ∈ I, E i ⊆ V → ¬ (E i ⊆ s ∨ Disjoint (E i) s)

private lemma mem_good {I : Finset ι} {E : ι → Finset α} {V s : Finset α} :
    s ∈ good I E V ↔ s ⊆ V ∧ ∀ i ∈ I, E i ⊆ V → ¬ (E i ⊆ s ∨ Disjoint (E i) s) := by
  classical
  simp [good]

private lemma good_restrict {I : Finset ι} {E : ι → Finset α} {U V s t : Finset α}
    (hU : U ⊆ V) (hs : s ∈ good I E V) (ht : t ⊆ U)
    (hst : ∀ a ∈ U, a ∈ t ↔ a ∈ s) : t ∈ good I E U := by
  refine mem_good.mpr ⟨ht, ?_⟩
  intro i hi he hbad
  apply (mem_good.mp hs).2 i hi (he.trans hU)
  rcases hbad with h | h
  · exact Or.inl (fun a ha => (hst a (he ha)).mp (h ha))
  · exact Or.inr (Finset.disjoint_left.mpr fun a ha has =>
      Finset.disjoint_left.mp h ha ((hst a (he ha)).mpr has))

private lemma count_extensions [DecidableEq ι] (I : Finset ι) (E : ι → Finset α)
    (V : Finset α) {v : α} (hv : v ∈ V) :
    2 * (good I E (V.erase v)).card ≤ (good I E V).card +
      ∑ i ∈ I.filter (fun i => v ∈ E i ∧ E i ⊆ V), 2 * (good I E (V \ E i)).card := by
  classical
  let T := V.erase v
  let J := I.filter (fun i => v ∈ E i ∧ E i ⊆ V)
  let extend (p : Finset α × Bool) := if p.2 then insert v p.1 else p.1
  let C := ((good I E T) ×ˢ (univ : Finset Bool)).image extend
  let Bad (i : ι) := C.filter fun s => E i ⊆ s ∨ Disjoint (E i) s
  have hC {s : Finset α} (hs : s ∈ C) : s ⊆ V ∧ s.erase v ∈ good I E T := by
    rcases mem_image.mp hs with ⟨⟨t, b⟩, hp, rfl⟩
    have ht := (mem_product.mp hp).1
    have htT := (mem_good.mp ht).1
    have hvt : v ∉ t := fun h => (mem_erase.mp (htT h)).1 rfl
    cases b
    · simpa [extend, erase_eq_of_notMem hvt] using
        (show t ⊆ V ∧ t ∈ good I E T from ⟨htT.trans (erase_subset _ _), ht⟩)
    · have hsub : insert v t ⊆ V := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hv
        · exact erase_subset _ _ (htT ha)
      simpa [extend, erase_insert hvt] using And.intro hsub ht
  have hc : C.card = 2 * (good I E T).card := by
    have hinj : Set.InjOn extend ↑(good I E T ×ˢ (univ : Finset Bool)) := by
      intro ⟨s, b⟩ hs ⟨t, b'⟩ ht heq
      have hvs : v ∉ s := fun h => (mem_erase.mp ((mem_good.mp (mem_product.mp hs).1).1 h)).1 rfl
      have hvt : v ∉ t := fun h => (mem_erase.mp ((mem_good.mp (mem_product.mp ht).1).1 h)).1 rfl
      have her := congrArg (fun u : Finset α => u.erase v) heq
      have hvEq := congrArg (fun u : Finset α => v ∈ u) heq
      cases b <;> cases b' <;>
        simp [extend, erase_eq_of_notMem, hvs, hvt] at her hvEq ⊢ <;>
        assumption
    rw [show C.card = _ from card_image_iff.mpr hinj, card_product]
    simp [mul_comm]
  have hcover : C ⊆ good I E V ∪ J.biUnion Bad := by
    intro s hs
    by_cases h : s ∈ good I E V
    · exact mem_union_left _ h
    · apply mem_union_right
      rw [mem_good] at h
      push Not at h
      obtain ⟨i, hi, he, hbad⟩ := h (hC hs).1
      have hvE : v ∈ E i := by
        by_contra hn
        have hET : E i ⊆ T := fun a ha =>
          mem_erase.mpr ⟨fun e => hn (e ▸ ha), he ha⟩
        apply (mem_good.mp (hC hs).2).2 i hi hET
        rcases hbad with hsub | hdis
        · exact Or.inl (fun a ha => mem_erase.mpr ⟨(mem_erase.mp (hET ha)).1, hsub ha⟩)
        · exact Or.inr (hdis.mono_right (erase_subset _ _))
      exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, hvE, he⟩, mem_filter.mpr ⟨hs, hbad⟩⟩
  have hbadcard (i : ι) (hi : i ∈ J) : (Bad i).card ≤ 2 * (good I E (V \ E i)).card := by
    have hvE := (mem_filter.mp hi).2.1
    have hwt : V \ E i ⊆ T := fun a ha =>
      mem_erase.mpr ⟨fun h => (mem_sdiff.mp ha).2 (h ▸ hvE), (mem_sdiff.mp ha).1⟩
    let enc (s : Finset α) : Finset α × Bool := (s \ E i, if E i ⊆ s then true else false)
    have hmap : Set.MapsTo enc ↑(Bad i) ↑(good I E (V \ E i) ×ˢ (univ : Finset Bool)) := by
      intro s hs
      have hc' := hC (mem_filter.mp hs).1
      refine mem_product.mpr ⟨good_restrict hwt hc'.2 ?_ ?_, mem_univ _⟩
      · intro a ha
        obtain ⟨has, hae⟩ := mem_sdiff.mp ha
        exact mem_sdiff.mpr ⟨hc'.1 has, hae⟩
      · intro a ha
        have hne := (mem_erase.mp (hwt ha)).1
        simp [enc, (mem_sdiff.mp ha).2, hne]
    have hinj : Set.InjOn enc ↑(Bad i) := by
      intro s hs t ht heq
      have hdiff : s \ E i = t \ E i := congrArg Prod.fst heq
      have hbit : E i ⊆ s ↔ E i ⊆ t := by
        have h' := congrArg Prod.snd heq
        change (if E i ⊆ s then true else false) = (if E i ⊆ t then true else false) at h'
        by_cases h₁ : E i ⊆ s <;> by_cases h₂ : E i ⊆ t <;> simp_all
      ext a
      by_cases ha : a ∈ E i
      · by_cases hsub : E i ⊆ s
        · exact iff_of_true (hsub ha) (hbit.mp hsub ha)
        · have hs' := (mem_filter.mp hs).2.resolve_left hsub
          have ht' := (mem_filter.mp ht).2.resolve_left (fun h => hsub (hbit.mpr h))
          exact iff_of_false (Finset.disjoint_left.mp hs' ha) (Finset.disjoint_left.mp ht' ha)
      · have := congrArg (fun w : Finset α => a ∈ w) hdiff
        simpa [ha] using this
    simpa [card_product, mul_comm] using card_le_card_of_injOn enc hmap hinj
  calc
    2 * (good I E T).card = C.card := hc.symm
    _ ≤ (good I E V ∪ J.biUnion Bad).card := card_le_card hcover
    _ ≤ (good I E V).card + (J.biUnion Bad).card := card_union_le _ _
    _ ≤ (good I E V).card + ∑ i ∈ J, (Bad i).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum hbadcard) _

/-- Deleting a vertex leaves at least two extensions per surviving colouring
before subtracting the extensions that complete a monochromatic edge. -/
private lemma count_growth [DecidableEq ι] (I : Finset ι) (E : ι → Finset α)
    {x : ℝ} (hx : 0 < x)
    (hweight : ∀ v, ∑ i ∈ I.filter (fun i => v ∈ E i), 2 / x ^ ((E i).card - 1) ≤ 2 - x)
    (V : Finset α) : ∀ U ⊆ V,
      x ^ (V.card - U.card) * ((good I E U).card : ℝ) ≤ (good I E V).card := by
  classical
  induction V using Finset.strongInduction with
  | H V ih =>
    intro U hU
    by_cases h : U = V
    · simp [h]
    obtain ⟨v, hv, hnv⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hU h)
    let T := V.erase v
    have hTV : T ⊂ V := erase_ssubset hv
    have hUT : U ⊆ T := fun a ha => mem_erase.mpr ⟨fun e => hnv (e ▸ ha), hU ha⟩
    let J := I.filter (fun i => v ∈ E i ∧ E i ⊆ V)
    have hcount : 2 * ((good I E T).card : ℝ) ≤ (good I E V).card +
        ∑ i ∈ J, 2 * ((good I E (V \ E i)).card : ℝ) := by
      exact_mod_cast count_extensions I E V hv
    have hterm (i : ι) (hi : i ∈ J) : 2 * ((good I E (V \ E i)).card : ℝ) ≤
        (2 / x ^ ((E i).card - 1)) * (good I E T).card := by
      obtain ⟨hvi, hEi⟩ := (mem_filter.mp hi).2
      have hsub : V \ E i ⊆ T := fun a ha =>
        mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e ▸ hvi), (mem_sdiff.mp ha).1⟩
      have hcard : T.card - (V \ E i).card = (E i).card - 1 := by
        have hle := card_le_card hEi
        rw [card_sdiff, inter_eq_left.mpr hEi, card_erase_of_mem hv]
        omega
      have hih := ih T hTV (V \ E i) hsub
      rw [hcard] at hih
      calc
        _ = (2 / x ^ ((E i).card - 1)) *
            (x ^ ((E i).card - 1) * ((good I E (V \ E i)).card : ℝ)) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hih (by positivity)
    have hsum : ∑ i ∈ J, 2 * ((good I E (V \ E i)).card : ℝ) ≤
        (2 - x) * ((good I E T).card : ℝ) := by
      calc
        _ ≤ ∑ i ∈ J, (2 / x ^ ((E i).card - 1)) * ((good I E T).card : ℝ) :=
          sum_le_sum hterm
        _ = (∑ i ∈ J, 2 / x ^ ((E i).card - 1)) * ((good I E T).card : ℝ) := by
          rw [sum_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
            (hweight v)
          intro i hi
          exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.1⟩
    have hstep : x * ((good I E T).card : ℝ) ≤ (good I E V).card := by linarith
    have hcard : V.card - U.card = T.card - U.card + 1 := by
      have := card_le_card hUT
      rw [card_erase_of_mem hv] at this ⊢
      have := card_pos.mpr ⟨v, hv⟩
      omega
    rw [hcard, pow_succ']
    calc
      _ = x * (x ^ (T.card - U.card) * ((good I E U).card : ℝ)) := mul_assoc _ _ _
      _ ≤ x * ((good I E T).card : ℝ) := mul_le_mul_of_nonneg_left (ih T hTV U hUT) hx.le
      _ ≤ _ := hstep

/-- The vertex weight bound gives a valid colouring on every finite union of edges.
The product of the discrete two-point spaces then gives a single global colouring. -/
private lemma color_hypergraph [DecidableEq ι] (E : ι → Finset α)
    {x : ℝ} (hx : 0 < x) (hE : ∀ i, (E i).Nonempty)
    (hw : ∀ (I : Finset ι) v,
      ∑ i ∈ I.filter (fun i => v ∈ E i), 2 / x ^ ((E i).card - 1) ≤ 2 - x) :
    ∃ c : α → Bool, ∀ i b, ¬ ∀ a ∈ E i, c a = b := by
  classical
  let Q (i : ι) : Set (α → Bool) :=
    (⋃ b : Bool, ⋂ a ∈ E i, {c : α → Bool | c a = b})ᶜ
  have hclosed (i : ι) : IsClosed (Q i) := by
    apply isClosed_compl_iff.mpr
    refine isOpen_iUnion fun b => isOpen_biInter_finset fun a _ => ?_
    change IsOpen ((fun c : α → Bool => c a) ⁻¹' ({b} : Set Bool))
    exact (isOpen_discrete ({b} : Set Bool)).preimage (continuous_apply a)
  have hfin (I : Finset ι) : (Set.univ ∩ ⋂ i ∈ I, Q i).Nonempty := by
    let V := I.biUnion E
    have h₀ : (good I E ∅).Nonempty := by
      refine ⟨∅, mem_good.mpr ⟨empty_subset _, fun i _ h => ?_⟩⟩
      obtain ⟨a, ha⟩ := hE i
      exact (notMem_empty a (h ha)).elim
    have hg := count_growth I E hx (hw I) V ∅ (empty_subset _)
    have hp : (0 : ℝ) < x ^ (V.card - (∅ : Finset α).card) * (good I E ∅).card :=
      mul_pos (pow_pos hx _) (by exact_mod_cast card_pos.mpr h₀)
    have hcard : 0 < (good I E V).card := by exact_mod_cast hp.trans_le hg
    obtain ⟨s, hs⟩ := card_pos.mp hcard
    let c (a : α) : Bool := decide (a ∈ s)
    refine ⟨c, Set.mem_univ _, ?_⟩
    simp only [Set.mem_iInter, Q, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    rintro i hi ⟨b, hb⟩
    apply (mem_good.mp hs).2 i hi (fun a ha => mem_biUnion.mpr ⟨i, hi, ha⟩)
    cases b
    · exact Or.inr (Finset.disjoint_left.mpr fun a ha => by simpa [c] using hb a ha)
    · exact Or.inl (fun a ha => by simpa [c] using hb a ha)
  obtain ⟨c, -, hc⟩ := isCompact_univ.inter_iInter_nonempty Q hclosed hfin
  refine ⟨c, fun i b hb => ?_⟩
  have hi := Set.mem_iInter.mp hc i
  simp only [Q, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq] at hi
  exact hi ⟨b, hb⟩

end FiniteColorings

/-- A geometric series controls the total weight of the logarithmic size classes. -/
private lemma weight_tail (B r : ℕ) {x : ℝ} (hx : 0 < x) (hx₂ : x < 2)
    (hBx : (B : ℝ) < x ^ r) :
    ∃ K : ℕ, ∀ S : Finset ℕ, (∀ k ∈ S, K ≤ k) →
      (∑ k ∈ S, (B : ℝ) ^ (k + 1) * ((r * k + 1 : ℕ) : ℝ) * (2 / x ^ (r * k)))
        ≤ 2 - x := by
  let w (k : ℕ) : ℝ := (B : ℝ) ^ (k + 1) * ((r * k + 1 : ℕ) : ℝ) * (2 / x ^ (r * k))
  let q : ℝ := B / x ^ r
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq₀]
    exact (div_lt_one (pow_pos hx _)).mpr hBx
  have hw (k : ℕ) : w k = (2 * B) * ((r : ℝ) * ((k : ℝ) ^ 1 * q ^ k) + q ^ k) := by
    dsimp [w, q]
    rw [pow_one, div_pow, pow_succ, pow_mul]
    push_cast
    ring
  have hsum : Summable w := by
    rw [funext hw]
    exact (((summable_pow_mul_geometric_of_norm_lt_one 1 hq₁).mul_left (r : ℝ)).add
      (summable_geometric_of_norm_lt_one hq₁)).mul_left (2 * (B : ℝ))
  have htend := tendsto_sum_nat_add w
  obtain ⟨K, hK⟩ := (htend.eventually (eventually_lt_nhds (sub_pos.mpr hx₂))).exists
  refine ⟨K, fun S hS => ?_⟩
  let T := S.image (fun k => k - K)
  have hinj : Set.InjOn (fun k : ℕ => k - K) ↑S := by
    intro a ha b hb hab
    change a - K = b - K at hab
    have := hS a ha
    have := hS b hb
    omega
  calc
    ∑ k ∈ S, w k = ∑ j ∈ T, w (j + K) := by
      rw [sum_image hinj]
      exact sum_congr rfl fun k hk => by rw [Nat.sub_add_cancel (hS k hk)]
    _ ≤ ∑' j : ℕ, w (j + K) :=
      ((summable_nat_add_iff K).mpr hsum).sum_le_tsum T (fun j _ => by dsimp [w]; positivity)
    _ ≤ 2 - x := hK.le

private def apEdge (B r : ℕ) (p : ℤ × ℕ) : Finset ℤ :=
  (range (r * Nat.log B p.2 + 1)).image (fun j : ℕ => p.1 + (j : ℤ) * (p.2 : ℤ))

private lemma mem_apEdge {B r : ℕ} {p : ℤ × ℕ} {v : ℤ} :
    v ∈ apEdge B r p ↔
      ∃ j < r * Nat.log B p.2 + 1, p.1 + (j : ℤ) * (p.2 : ℤ) = v := by
  simp [apEdge]

private lemma card_apEdge {B r : ℕ} {p : ℤ × ℕ} (h : 0 < p.2) :
    (apEdge B r p).card = r * Nat.log B p.2 + 1 := by
  have hp : (p.2 : ℤ) ≠ 0 := by exact_mod_cast h.ne'
  rw [apEdge, card_image_of_injective, card_range]
  intro i j hij
  exact_mod_cast mul_right_cancel₀ hp (add_left_cancel hij)

/-- In class `k` a progression through a specified vertex is determined by its
step and the index of the vertex in that progression. -/
private lemma weight_apEdges {B r K : ℕ} (hB : 1 < B)
    {x : ℝ} (hx : 0 < x)
    (hK : ∀ S : Finset ℕ, (∀ k ∈ S, K ≤ k) →
      (∑ k ∈ S, (B : ℝ) ^ (k + 1) * ((r * k + 1 : ℕ) : ℝ) * (2 / x ^ (r * k))) ≤ 2 - x)
    (I : Finset {p : ℤ × ℕ // B ^ K ≤ p.2}) (v : ℤ) :
    ∑ p ∈ I.filter (fun p => v ∈ apEdge B r p.1),
      2 / x ^ ((apEdge B r p.1).card - 1) ≤ 2 - x := by
  classical
  let J := I.filter (fun p => v ∈ apEdge B r p.1)
  let index (p : {p : ℤ × ℕ // B ^ K ≤ p.2}) := Nat.log B p.1.2
  let S := J.image index
  let w (p : {p : ℤ × ℕ // B ^ K ≤ p.2}) : ℝ := 2 / x ^ ((apEdge B r p.1).card - 1)
  have hd (p : {p : ℤ × ℕ // B ^ K ≤ p.2}) : 0 < p.1.2 :=
    (pow_pos (by omega : 0 < B) K).trans_le p.2
  have hcount (k : ℕ) :
      (J.filter fun p => index p = k).card ≤ B ^ (k + 1) * (r * k + 1) := by
    let F := J.filter (fun p => index p = k)
    have hpt (p : F) : ∃ j < r * k + 1, p.1.1.1 + (j : ℤ) * (p.1.1.2 : ℤ) = v := by
      obtain ⟨hp, hk⟩ := mem_filter.mp p.2
      have h := mem_apEdge.mp (mem_filter.mp hp).2
      simpa only [show Nat.log B p.1.1.2 = k from hk] using h
    let T := range (B ^ (k + 1)) ×ˢ range (r * k + 1)
    let encode (p : F) : T := ⟨(p.1.1.2, (hpt p).choose), by
      have hk : Nat.log B p.1.1.2 = k := (mem_filter.mp p.2).2
      have hlt := Nat.lt_pow_succ_log_self hB p.1.1.2
      rw [hk] at hlt
      exact mem_product.mpr ⟨mem_range.mpr hlt, mem_range.mpr (hpt p).choose_spec.1⟩⟩
    have hinj : Function.Injective encode := by
      intro p q hpq
      have hd' := congrArg (fun z : T => z.1.1) hpq
      have hj' := congrArg (fun z : T => z.1.2) hpq
      change p.1.1.2 = q.1.1.2 at hd'
      change (hpt p).choose = (hpt q).choose at hj'
      have hp := (hpt p).choose_spec.2
      have hq := (hpt q).choose_spec.2
      have hmul := congrArg₂ (fun j d : ℕ => (j : ℤ) * (d : ℤ)) hj' hd'
      have ha : p.1.1.1 = q.1.1.1 := add_right_cancel
        ((congrArg (p.1.1.1 + ·) hmul.symm).trans (hp.trans hq.symm))
      exact Subtype.ext (Subtype.ext (Prod.ext ha hd'))
    simpa [T, card_product] using card_le_card_of_injective hinj
  have hclass (k : ℕ) : ∑ p ∈ J.filter (fun p => index p = k), w p ≤
      (B : ℝ) ^ (k + 1) * ((r * k + 1 : ℕ) : ℝ) * (2 / x ^ (r * k)) := by
    have heq : ∑ p ∈ J.filter (fun p => index p = k), w p =
        ∑ _p ∈ J.filter (fun p => index p = k), (2 : ℝ) / x ^ (r * k) := by
      apply sum_congr rfl
      intro p hp
      have hk : Nat.log B p.1.2 = k := (mem_filter.mp hp).2
      simp [w, card_apEdge (hd p), hk]
    rw [heq, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hcount k
  change ∑ p ∈ J, w p ≤ _
  rw [← sum_fiberwise_of_maps_to (s := J) (t := S) (fun p hp => mem_image.mpr ⟨p, hp, rfl⟩) w]
  refine (sum_le_sum (fun k _ => hclass k)).trans (hK S ?_)
  intro k hk
  obtain ⟨p, -, rfl⟩ := mem_image.mp hk
  exact Nat.le_log_of_pow_le hB p.2

/-- For each positive slack there is a colouring avoiding all progressions longer
than the logarithmic bound once the difference is large enough. -/
private lemma beck_coloring (ε : ℝ) (hε : 0 < ε) :
    ∃ (c : ℤ → Bool) (D : ℕ), ∀ d ≥ D, ∀ L : ℕ,
      (1 + ε) * Real.logb 2 d < (L : ℝ) → ¬ HasMonoAP c d L := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm₂ : (2 : ℝ) < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have hmpos : 0 < m := by
    exact_mod_cast (show (0 : ℝ) < m from (by positivity : 0 < 2 / ε).trans hm)
  let B : ℕ := 2 ^ m
  let r : ℕ := m + 1
  have hB : 1 < B := Nat.one_lt_pow hmpos.ne' (by decide)
  have hr : 0 < (r : ℝ) := by dsimp [r]; positivity
  let t : ℝ := ((m : ℝ) + 1 / 2) / r
  have ht : t < 1 := by
    apply (div_lt_iff₀ hr).mpr
    dsimp [r]
    push_cast
    linarith
  let x : ℝ := (2 : ℝ) ^ t
  have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx₂ : x < 2 := by
    simpa [x, Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht
  have hBx : (B : ℝ) < x ^ r := by
    dsimp [B, x]
    push_cast
    rw [← Real.rpow_natCast (2 ^ t) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast 2 m]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    dsimp [t]
    rw [div_mul_cancel₀ _ hr.ne']
    linarith
  obtain ⟨K, hK⟩ := weight_tail B r hx hx₂ hBx
  obtain ⟨c, hc⟩ := color_hypergraph (fun p : {p : ℤ × ℕ // B ^ K ≤ p.2} => apEdge B r p.1)
    hx (fun p => ⟨p.1.1, mem_apEdge.mpr ⟨0, by omega, by simp⟩⟩)
    (weight_apEdges hB hx hK)
  refine ⟨c, B ^ max K 1, fun d hd L hL hap => ?_⟩
  have hKd : B ^ K ≤ d := (pow_le_pow_right' hB.le (le_max_left K 1)).trans hd
  have hdpos : 0 < d := (pow_pos (by omega : 0 < B) K).trans_le hKd
  let k := Nat.log B d
  have hk : 1 ≤ k := (le_max_right K 1).trans (Nat.le_log_of_pow_le hB hd)
  have hpow : (2 : ℝ) ^ (m * k) ≤ (d : ℝ) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_log_le_self B hdpos.ne'
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hlen : ((r * k + 1 : ℕ) : ℝ) ≤ (1 + ε) * Real.logb 2 d := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc
      _ ≤ (1 + ε) * (((m * k : ℕ) : ℝ)) := by
        dsimp [r]
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hm₂.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hlen_nat : r * k + 1 ≤ L := by exact_mod_cast hlen.trans hL.le
  obtain ⟨a, b, hab⟩ := monoAP_mono hap hlen_nat
  apply hc ⟨(a, d), hKd⟩ b
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_apEdge.mp hv
  exact hab j hj

private lemma beck_bound (f : ℕ → ℕ) (hf : Works f) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ d : ℕ in atTop, (f d : ℝ) ≤ (1 + ε) * Real.logb 2 d := by
  obtain ⟨c, D, hc⟩ := beck_coloring ε hε
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨d, hd, hn⟩ := (hf c).exists_gt (max D N)
  refine ⟨d, (le_max_right D N).trans hn.le, le_of_not_gt fun h => ?_⟩
  exact hc d ((le_max_left D N).trans hn.le) (f d) h hd.2

end OMA.Erdos187

theorem OMA.solution : type_of% @OMA.S_erdos_187.main := by
  exact ⟨OMA.Erdos187.beck_bound, OMA.Erdos187.divergent_works⟩
