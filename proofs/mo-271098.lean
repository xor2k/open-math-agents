import OMAStatements.S_mo_271098
open OMA.S_mo_271098
open Set Filter
open scoped Pointwise BigOperators

namespace Mo271098

abbrev B := Multiplicative (ZMod 2)
abbrev P := Option ℝ × ℕ
abbrev A := P → B

def H : Subgroup A where
  carrier := {x | ∃ s : Finset ℝ,
    (∀ i ∉ s, ∀ n : ℕ, x (some i, n) = 1) ∧
    ∀ᶠ n in atTop, x (none, n) = ∏ i ∈ s, x (some i, n)}
  one_mem' := by
    refine ⟨∅, ?_, ?_⟩
    · simp
    · exact Eventually.of_forall (by simp)
  mul_mem' := by
    classical
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro i hi n
      simp only [Finset.mem_union, not_or] at hi
      simp [Pi.mul_apply, hs i hi.1 n, ht i hi.2 n]
    · filter_upwards [hx, hy] with n hn hm
      change x (none, n) * y (none, n) =
        ∏ i ∈ s ∪ t, (x (some i, n) * y (some i, n))
      rw [hn, hm, Finset.prod_mul_distrib]
      congr 1
      · exact Finset.prod_subset Finset.subset_union_left (fun i _ hi => hs i hi n)
      · exact Finset.prod_subset Finset.subset_union_right (fun i _ hi => ht i hi n)
  inv_mem' := by
    rintro x ⟨s, hs, hx⟩
    refine ⟨s, ?_, ?_⟩
    · intro i hi n
      simp [Pi.inv_apply, hs i hi n]
    · filter_upwards [hx] with n hn
      change (x (none, n))⁻¹ = ∏ i ∈ s, (x (some i, n))⁻¹
      rw [Finset.prod_inv_distrib, hn]

abbrev G := ↥H

noncomputable def spike (p : P) (b : B) : A := by
  classical
  exact fun q => if q = p then b else 1

@[simp] lemma spike_same (p : P) (b : B) : spike p b p = b := by
  simp [spike]

lemma spike_ne {p q : P} (b : B) (h : q ≠ p) : spike p b q = 1 := by
  simp [spike, h]

lemma spike_mem (p : P) (b : B) : spike p b ∈ H := by
  classical
  rcases p with ⟨r, m⟩
  have far (q : Option ℝ) (n : ℕ) (hn : m + 1 ≤ n) :
      spike (r, m) b (q, n) = 1 := by
    apply spike_ne
    intro he
    have := congrArg Prod.snd he
    omega
  cases r with
  | none =>
    refine ⟨∅, ?_, eventually_atTop.2 ⟨m + 1, ?_⟩⟩
    · intro i hi n
      exact spike_ne b (by simp)
    · intro n hn
      simp [far none n hn]
  | some i =>
    refine ⟨{i}, ?_, eventually_atTop.2 ⟨m + 1, ?_⟩⟩
    · intro j hj n
      have hji : j ≠ i := by simpa using hj
      exact spike_ne b (by simp [hji])
    · intro n hn
      simp [far none n hn, far (some i) n hn]

noncomputable def atom (p : P) (b : B) : G := ⟨spike p b, spike_mem p b⟩

def sparse : Set A := {x | ∀ p q : P, p ≠ q → x p = 1 ∨ x q = 1}

def pieces : Set G := Subtype.val ⁻¹' sparse

lemma isClosed_sparse : IsClosed sparse := by
  have he : sparse = ⋂ (p : P) (q : P) (_ : p ≠ q),
      ({x : A | x p = 1} ∪ {x : A | x q = 1}) := by
    ext x
    simp [sparse]
  rw [he]
  refine isClosed_iInter (fun p => isClosed_iInter (fun q => isClosed_iInter (fun _ => ?_)))
  exact (isClosed_singleton.preimage (continuous_apply p)).union
    (isClosed_singleton.preimage (continuous_apply q))

lemma sparse_mem (x : A) (hx : x ∈ sparse) : x ∈ H := by
  classical
  by_cases h : ∃ p, x p ≠ 1
  · obtain ⟨p, hp⟩ := h
    have he : x = spike p (x p) := by
      funext q
      by_cases hqp : q = p
      · subst q
        simp
      · rw [spike_ne _ hqp]
        exact (hx q p hqp).resolve_right hp
    rw [he]
    exact spike_mem _ _
  · have he : x = 1 := by
      funext p
      by_contra hp
      exact h ⟨p, hp⟩
    rw [he]
    exact H.one_mem

lemma compact_pieces : IsCompact pieces := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' pieces = sparse := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, sparse_mem x hx⟩, hx, rfl⟩
  rw [he]
  exact isCompact_univ.of_isClosed_subset isClosed_sparse (subset_univ _)

lemma atom_mem_pieces (p : P) (b : B) : atom p b ∈ pieces := by
  change ∀ q r : P, q ≠ r → spike p b q = 1 ∨ spike p b r = 1
  intro q r h
  by_cases hqp : q = p
  · exact Or.inr (spike_ne b (fun hrp => h (hqp.trans hrp.symm)))
  · exact Or.inl (spike_ne b hqp)

def kernel : Set G := ⋃ n : ℕ, pieces ^ n

lemma lindelof_kernel : IsLindelof kernel := by
  have h : ∀ n : ℕ, IsCompact (pieces ^ n) := by
    intro n
    induction n with
    | zero => simp [pow_zero, ← Set.singleton_one]
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul compact_pieces
  exact isLindelof_iUnion (fun n => (h n).isLindelof)

lemma kernel_mul_atom {y : G} (hy : y ∈ kernel) (p : P) (b : B) :
    y * atom p b ∈ kernel := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  apply mem_iUnion.mpr
  refine ⟨n + 1, ?_⟩
  rw [pow_succ]
  exact Set.mul_mem_mul hn (atom_mem_pieces p b)

lemma match_finset (x : A) (s : Finset P) :
    ∃ y ∈ kernel, ∀ p ∈ s, y.val p = x p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, mem_iUnion.mpr ⟨0, ?_⟩, by simp⟩
    rw [pow_zero]
    exact Set.one_mem_one
  | @insert p s hp ih =>
    obtain ⟨y, hy, he⟩ := ih
    let b := (y.val p)⁻¹ * x p
    refine ⟨y * atom p b, kernel_mul_atom hy p b, ?_⟩
    intro q hq
    change y.val q * spike p b q = x q
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [b]
    · have hqp : q ≠ p := by
        intro h
        subst q
        exact hp hq
      rw [spike_ne _ hqp, mul_one, he q hq]

lemma dense_kernel : Dense kernel := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨s, v, hv, hsub⟩ := isOpen_pi_iff.mp hV x.val hx
  obtain ⟨y, hy, he⟩ := match_finset x.val s
  refine ⟨y, hsub (Set.mem_pi.mpr ?_), hy⟩
  intro p hp
  rw [he p hp]
  exact (hv p hp).2

def tag : B := Multiplicative.ofAdd (1 : ZMod 2)

lemma tag_ne : tag ≠ 1 := by
  decide

noncomputable def marked (i : ℝ) : G := by
  classical
  refine ⟨fun p => if p.1 = none ∨ p.1 = some i then tag else 1, ?_⟩
  refine ⟨{i}, ?_, Eventually.of_forall ?_⟩
  · intro j hj n
    have hji : j ≠ i := by simpa using hj
    simp [hji]
  · intro n
    simp

lemma marked_none (i : ℝ) (n : ℕ) : (marked i).val (none, n) = tag := by
  classical
  simp [marked]

lemma marked_some (i j : ℝ) (n : ℕ) :
    (marked i).val (some j, n) = if j = i then tag else 1 := by
  classical
  simp [marked]

lemma eval_cont (p : P) : Continuous (fun x : G => x.val p) :=
  (continuous_apply p).comp continuous_subtype_val

def marker (i : ℝ) : Set G := {x | x.val (some i, 0) ≠ 1}

lemma isOpen_marker (i : ℝ) : IsOpen (marker i) :=
  (isOpen_discrete ({1}ᶜ : Set B)).preimage (eval_cont (some i, 0))

lemma marked_mem_marker (i j : ℝ) : marked i ∈ marker j ↔ i = j := by
  classical
  change (marked i).val (some j, 0) ≠ 1 ↔ i = j
  rw [marked_some]
  by_cases h : j = i
  · simp [h, tag_ne]
  · simp [h, Ne.symm h]

lemma isOpen_outside : IsOpen (range marked)ᶜ := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases h : ∃ i n, x.val (some i, n) ≠ 1
  · obtain ⟨i, n, hn⟩ := h
    have ho : IsOpen ({y : G | y.val (some i, n) ≠ 1} ∩ ({marked i} : Set G)ᶜ) :=
      ((isOpen_discrete ({1}ᶜ : Set B)).preimage (eval_cont (some i, n))).inter
        isClosed_singleton.isOpen_compl
    refine mem_of_superset (ho.mem_nhds ⟨hn, ?_⟩) ?_
    · intro hxi
      exact hx ⟨i, hxi.symm⟩
    · rintro y ⟨hy, hyi⟩ ⟨j, rfl⟩
      classical
      by_cases h : i = j
      · subst j
        exact hyi rfl
      · exact hy (by simp [marked_some, h])
  · obtain ⟨s, _, hs⟩ := x.property
    obtain ⟨n, hn⟩ := eventually_atTop.mp hs
    have hxn : x.val (none, n) = 1 := by
      rw [hn n le_rfl]
      exact Finset.prod_eq_one (fun i _ => not_ne_iff.mp (fun hi => h ⟨i, n, hi⟩))
    have ho : IsOpen {y : G | y.val (none, n) = 1} :=
      (isOpen_discrete ({1} : Set B)).preimage (eval_cont (none, n))
    refine mem_of_superset (ho.mem_nhds hxn) ?_
    rintro y hy ⟨i, rfl⟩
    exact tag_ne ((marked_none i n).symm.trans hy)

def cover : Set (Set G) := insert (range marked)ᶜ (range marker)

lemma cover_open : ∀ U ∈ cover, IsOpen U := by
  intro U hU
  rcases mem_insert_iff.mp hU with rfl | ⟨i, rfl⟩
  · exact isOpen_outside
  · exact isOpen_marker i

lemma cover_univ : ⋃₀ cover = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ range marked
  · obtain ⟨i, rfl⟩ := hx
    exact mem_sUnion.mpr ⟨marker i, mem_insert_of_mem _ ⟨i, rfl⟩,
      (marked_mem_marker i i).2 rfl⟩
  · exact mem_sUnion.mpr ⟨(range marked)ᶜ, mem_insert _ _, hx⟩

lemma countable_hits (K : Set G) (hK : K.Countable) :
    {i : ℝ | (marker i ∩ K).Nonempty}.Countable := by
  have : Countable K := hK.to_subtype
  have hf (x : K) : {i : ℝ | x.val ∈ marker i}.Finite := by
    obtain ⟨s, hs, _⟩ := x.val.property
    apply s.finite_toSet.subset
    intro i hi
    by_contra h
    exact hi (hs i h 0)
  apply (countable_iUnion (fun x : K => (hf x).countable)).mono
  rintro i ⟨x, hx, hxK⟩
  exact mem_iUnion.mpr ⟨⟨x, hxK⟩, hx⟩

lemma group_star_lindelof : StarLindelof G := by
  intro U hU hcov
  refine ⟨kernel, lindelof_kernel, eq_univ_of_forall ?_⟩
  intro x
  have hx : x ∈ ⋃₀ U := by rw [hcov]; exact mem_univ x
  obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
  exact mem_sUnion.mpr ⟨V, ⟨hV, dense_kernel.inter_open_nonempty V (hU V hV) ⟨x, hxV⟩⟩, hxV⟩

lemma group_not_star_countable : ¬ StarCountable G := by
  intro h
  obtain ⟨K, hK, hs⟩ := h cover cover_open cover_univ
  have hc := countable_hits K hK
  obtain ⟨i, hi⟩ : ∃ i : ℝ, ¬ (marker i ∩ K).Nonempty := by
    by_contra hn
    push Not at hn
    have he : {i : ℝ | (marker i ∩ K).Nonempty} = univ := eq_univ_of_forall hn
    exact Set.not_countable_univ (he ▸ hc)
  have hm : marked i ∈ star K cover := by rw [hs]; exact mem_univ _
  obtain ⟨V, ⟨hV, hVK⟩, hmV⟩ := mem_sUnion.mp hm
  rcases mem_insert_iff.mp hV with rfl | ⟨j, rfl⟩
  · exact hmV ⟨i, rfl⟩
  · obtain rfl := (marked_mem_marker i j).mp hmV
    exact hi hVK

end Mo271098

theorem OMA.solution : type_of% @OMA.S_mo_271098.main := by
  exact ⟨Mo271098.G, inferInstance, inferInstance, inferInstance,
    Mo271098.group_star_lindelof, Mo271098.group_not_star_countable⟩
