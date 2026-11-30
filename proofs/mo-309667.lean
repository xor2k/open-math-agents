import OMAStatements.S_mo_309667
import Mathlib

namespace P309667

open ContinuousMap

lemma contractible_of_retract {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1)
    (y₀ : Fin (n + 1) → ℝ) (hy₀ : y₀ ∈ Y)
    (r : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) (hr : ContinuousOn r (Set.Icc 0 1))
    (hrY : ∀ z ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, r z ∈ Y) (hrid : ∀ y ∈ Y, r y = y) :
    ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  have hmem : ∀ p : unitInterval × Y,
      (1 - (p.1 : ℝ)) • (p.2 : Fin (n + 1) → ℝ) + (p.1 : ℝ) • y₀ ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1 := by
    intro p
    apply (convex_Icc (0 : Fin (n + 1) → ℝ) 1) (hY p.2.2) (hY hy₀)
    · linarith [p.1.2.2]
    · exact p.1.2.1
    · ring
  refine ⟨⟨y₀, hy₀⟩, ⟨{
    toFun := fun p => ⟨r ((1 - (p.1 : ℝ)) • (p.2 : Fin (n + 1) → ℝ) + (p.1 : ℝ) • y₀), hrY _ (hmem p)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      refine hr.comp_continuous ?_ hmem
      fun_prop
    map_zero_left := by
      intro y
      apply Subtype.ext
      simp [hrid _ y.2]
    map_one_left := by
      intro y
      apply Subtype.ext
      simp [hrid _ hy₀] }⟩⟩

/-- step 1 of PLAN.md: the set of points lying strictly above Y in direction i is open -/
lemma above_open {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1) (hcl : IsClosed Y)
    (i : Fin (n + 1)) :
    IsOpen {z : Fin (n + 1) → ℝ | ∀ t, Function.update z i t ∈ Y → t < z i} := by
  have hC : IsClosed {p : (Fin (n + 1) → ℝ) × Set.Icc (0 : ℝ) 1 |
      Function.update p.1 i p.2 ∈ Y ∧ p.1 i ≤ p.2} := by
    apply IsClosed.inter
    · exact hcl.preimage (by fun_prop)
    · exact isClosed_le (f := fun p : (Fin (n + 1) → ℝ) × Set.Icc (0 : ℝ) 1 => p.1 i)
        (g := fun p => (p.2 : ℝ)) (by fun_prop) (by fun_prop)
  have h2 := isClosedMap_fst_of_compactSpace _ hC
  rw [← isClosed_compl_iff]
  convert h2 using 1
  ext z
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, Set.mem_image,
    Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨t, ht, hzt⟩
    have h01 := hY ht
    have : t ∈ Set.Icc (0 : ℝ) 1 := by
      have := h01.1 i; have h1 := h01.2 i
      simp at this h1
      exact ⟨this, h1⟩
    exact ⟨⟨t, this⟩, ht, hzt⟩
  · rintro ⟨⟨t, _⟩, ht, hzt⟩
    exact ⟨t, ht, hzt⟩

/-- step 1 of PLAN.md: the set of points lying strictly below Y in direction i is open -/
lemma below_open {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1) (hcl : IsClosed Y)
    (i : Fin (n + 1)) :
    IsOpen {z : Fin (n + 1) → ℝ | ∀ t, Function.update z i t ∈ Y → z i < t} := by
  have hC : IsClosed {p : (Fin (n + 1) → ℝ) × Set.Icc (0 : ℝ) 1 |
      Function.update p.1 i p.2 ∈ Y ∧ p.2 ≤ p.1 i} := by
    apply IsClosed.inter
    · exact hcl.preimage (by fun_prop)
    · exact isClosed_le (f := fun p : (Fin (n + 1) → ℝ) × Set.Icc (0 : ℝ) 1 => (p.2 : ℝ))
        (g := fun p => p.1 i) (by fun_prop) (by fun_prop)
  have h2 := isClosedMap_fst_of_compactSpace _ hC
  rw [← isClosed_compl_iff]
  convert h2 using 1
  ext z
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, Set.mem_image,
    Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨t, ht, hzt⟩
    have h01 := hY ht
    have : t ∈ Set.Icc (0 : ℝ) 1 := by
      have := h01.1 i; have h1 := h01.2 i
      simp at this h1
      exact ⟨this, h1⟩
    exact ⟨⟨t, this⟩, ht, hzt⟩
  · rintro ⟨⟨t, _⟩, ht, hzt⟩
    exact ⟨t, ht, hzt⟩

lemma upd_mem {m : ℕ} {b : Fin m → ℝ} (hb : b ∈ Set.Icc (0 : Fin m → ℝ) 1) (i : Fin m) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : Function.update b i c ∈ Set.Icc (0 : Fin m → ℝ) 1 := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases hk : k = i
    · subst hk; simpa using hc.1
    · rw [Function.update_of_ne hk]; exact hb.1 k
  · by_cases hk : k = i
    · subst hk; simpa using hc.2
    · rw [Function.update_of_ne hk]; exact hb.2 k

def slice {m : ℕ} (Y : Set (Fin m → ℝ)) (b : Fin m → ℝ) (D : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {x | x ∈ Y ∧ ∀ j ∉ D, x j = b j}

/-- step 4 of PLAN.md: slices are preconnected -/
lemma slice_preconnected {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1)
    (hc : IsCompact Y)
    (hs : ∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, ∀ i : Fin (n + 1),
      ({t : ℝ | Function.update x i t ∈ Y}).Nonempty ∧ Convex ℝ {t : ℝ | Function.update x i t ∈ Y})
    (D : Finset (Fin (n + 1))) :
    ∀ b ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, IsPreconnected (slice Y b D) := by
  induction D using Finset.induction_on with
  | empty =>
    intro b _
    apply Set.Subsingleton.isPreconnected
    intro x hx y hy
    funext j
    rw [hx.2 j (Finset.notMem_empty j), hy.2 j (Finset.notMem_empty j)]
  | insert i D' hi ih =>
    intro b hb
    rcases D'.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · have e : slice Y b (insert i ∅) =
          (fun t => Function.update b i t) '' {t : ℝ | Function.update b i t ∈ Y} := by
        ext x
        simp only [slice, Set.mem_ofPred_eq, Set.mem_image, insert_empty_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hxj⟩
          refine ⟨x i, ?_, ?_⟩
          · have : Function.update b i (x i) = x := by
              funext k
              by_cases hk : k = i
              · subst hk; simp
              · rw [Function.update_of_ne hk, hxj k hk]
            rw [this]; exact hx
          · funext k
            by_cases hk : k = i
            · subst hk; simp
            · rw [Function.update_of_ne hk, hxj k hk]
        · rintro ⟨t, ht, rfl⟩
          refine ⟨ht, fun k hk => Function.update_of_ne hk _ _⟩
      rw [e]
      exact (hs b hb i).2.isPreconnected.image _ (by fun_prop)
    · have hjne : j ≠ i := fun h => hi (h ▸ hj)
      rw [isPreconnected_closed_iff]
      rintro u v hu hv hsub ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩
      by_contra hne
      have hcl : IsClosed {z : Fin (n + 1) → ℝ | ∀ k ∉ insert i D', z k = b k} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun k => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply k) continuous_const
      have hScomp : IsCompact (slice Y b (insert i D')) := hc.inter_right hcl
      have hPu : IsClosed ((fun z : Fin (n + 1) → ℝ => z i) '' (slice Y b (insert i D') ∩ u)) :=
        ((hScomp.inter_right hu).image (continuous_apply i)).isClosed
      have hPv : IsClosed ((fun z : Fin (n + 1) → ℝ => z i) '' (slice Y b (insert i D') ∩ v)) :=
        ((hScomp.inter_right hv).image (continuous_apply i)).isClosed
      have hxi : x i ∈ Set.Icc (0 : ℝ) 1 := ⟨(hY hxS.1).1 i, (hY hxS.1).2 i⟩
      have hyi : y i ∈ Set.Icc (0 : ℝ) 1 := ⟨(hY hyS.1).1 i, (hY hyS.1).2 i⟩
      obtain ⟨c, hcI, ⟨x', ⟨hx'S, hx'u⟩, hx'c⟩, ⟨y', ⟨hy'S, hy'v⟩, hy'c⟩⟩ :=
        isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hPu hPv
          (by
            intro c hc
            have hb' := upd_mem hb i hc
            obtain ⟨t, ht⟩ := (hs _ hb' j).1
            have hwS : Function.update (Function.update b i c) j t ∈ slice Y b (insert i D') := by
              refine ⟨ht, fun k hk => ?_⟩
              have hki : k ≠ i := fun h => hk (h ▸ Finset.mem_insert_self _ _)
              have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_insert_of_mem hj)
              rw [Function.update_of_ne hkj, Function.update_of_ne hki]
            have hwi : Function.update (Function.update b i c) j t i = c := by
              rw [Function.update_of_ne hjne.symm]; simp
            rcases hsub hwS with h | h
            · exact Or.inl ⟨_, ⟨hwS, h⟩, hwi⟩
            · exact Or.inr ⟨_, ⟨hwS, h⟩, hwi⟩)
          ⟨x i, hxi, x, ⟨hxS, hxu⟩, rfl⟩ ⟨y i, hyi, y, ⟨hyS, hyv⟩, rfl⟩
      have hb' := upd_mem hb i hcI
      have hFS : slice Y (Function.update b i c) D' ⊆ slice Y b (insert i D') := by
        intro z hz
        refine ⟨hz.1, fun k hk => ?_⟩
        have hki : k ≠ i := fun h => hk (h ▸ Finset.mem_insert_self _ _)
        have hkD : k ∉ D' := fun h => hk (Finset.mem_insert_of_mem h)
        rw [hz.2 k hkD, Function.update_of_ne hki]
      have hmemF : ∀ z ∈ slice Y b (insert i D'), z i = c → z ∈ slice Y (Function.update b i c) D' := by
        intro z hz hzc
        refine ⟨hz.1, fun k hk => ?_⟩
        by_cases hki : k = i
        · subst hki; simp [hzc]
        · rw [Function.update_of_ne hki]
          exact hz.2 k (by simp [hki, hk])
      obtain ⟨z, hzF, hzuv⟩ := isPreconnected_closed_iff.1 (ih _ hb') u v hu hv
        (hFS.trans hsub) ⟨x', hmemF _ hx'S hx'c, hx'u⟩ ⟨y', hmemF _ hy'S hy'c, hy'v⟩
      exact hne ⟨z, hFS hzF, hzuv⟩

/-- step 3 of PLAN.md (Lemma M) -/
lemma orthant_empty {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1)
    (hc : IsCompact Y)
    (hs : ∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, ∀ i : Fin (n + 1),
      ({t : ℝ | Function.update x i t ∈ Y}).Nonempty ∧ Convex ℝ {t : ℝ | Function.update x i t ∈ Y})
    (σ : Fin (n + 1) → ℝ) (hσ : ∀ i, σ i ≠ 0)
    (p : Fin (n + 1) → ℝ) (hp : p ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1) (hpY : p ∉ Y)
    (D : Finset (Fin (n + 1)))
    (hdir : ∀ i ∈ D, ∀ t, Function.update p i t ∈ Y → σ i * (t - p i) < 0) :
    ∀ x ∈ slice Y p D, ¬ (∀ i ∈ D, 0 ≤ σ i * (x i - p i)) := by
  induction D using Finset.strongInduction with
  | H D ih =>
  intro x hxS hxQ
  rcases D.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · apply hpY
    have : x = p := funext fun j => hxS.2 j (Finset.notMem_empty j)
    exact this ▸ hxS.1
  have hQ : IsClosed {z : Fin (n + 1) → ℝ | ∀ i ∈ D, 0 ≤ σ i * (z i - p i)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have hQo : IsClosed {z : Fin (n + 1) → ℝ | ∀ i ∈ D, 0 < σ i * (z i - p i)}ᶜ := by
    rw [isClosed_compl_iff]
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨t, ht⟩ := (hs p hp k).1
  have hwS : Function.update p k t ∈ slice Y p D := by
    refine ⟨ht, fun j hj => ?_⟩
    have : j ≠ k := fun h => hj (h ▸ hk)
    rw [Function.update_of_ne this]
  obtain ⟨z, hzS, hzQ, hzQo⟩ := isPreconnected_closed_iff.1
    (slice_preconnected Y hY hc hs D p hp) _ _ hQ hQo
    (by
      intro z _
      by_cases h : ∀ i ∈ D, 0 < σ i * (z i - p i)
      · exact Or.inl fun i hi => (h i hi).le
      · exact Or.inr h)
    ⟨x, hxS, hxQ⟩
    ⟨_, hwS, fun h => by
      have := h k hk
      have h2 := hdir k hk t ht
      simp at this
      linarith⟩
  apply hzQo
  intro i hi
  rcases (hzQ i hi).lt_or_eq with h | h
  · exact h
  · exfalso
    have hzi : z i = p i := by
      rcases mul_eq_zero.mp h.symm with h' | h'
      · exact absurd h' (hσ i)
      · linarith
    apply ih (D.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hdir j (Finset.mem_of_mem_erase hj)) z
    · refine ⟨hzS.1, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; exact hzi
      · exact hzS.2 j (fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩))
    · exact fun j hj => hzQ j (Finset.mem_of_mem_erase hj)

lemma above_or_below {n : ℕ} (Y : Set (Fin (n + 1) → ℝ))
    (hs : ∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, ∀ i : Fin (n + 1),
      ({t : ℝ | Function.update x i t ∈ Y}).Nonempty ∧ Convex ℝ {t : ℝ | Function.update x i t ∈ Y})
    (z : Fin (n + 1) → ℝ) (hz : z ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1) (hzY : z ∉ Y) (i : Fin (n + 1)) :
    (∀ t, Function.update z i t ∈ Y → t < z i) ∨ (∀ t, Function.update z i t ∈ Y → z i < t) := by
  by_contra h
  push Not at h
  obtain ⟨⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩ := h
  have hzi : z i ∈ {t : ℝ | Function.update z i t ∈ Y} := by
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact (hs z hz i).2.ordConnected.out ht2 ht1 ⟨h2.le, h1.le⟩
      · rw [← h2]; exact ht2
    · rw [h1]; exact ht1
  apply hzY
  simpa using hzi

def good {m : ℕ} (Y : Set (Fin m → ℝ)) (σ : Fin m → ℝ) (x : Fin m → ℝ) : Prop :=
  ∀ i, (σ i = 1 ∧ (∀ t, Function.update x i t ∈ Y → t < x i) ∧ 0 < x i) ∨
    (σ i = -1 ∧ (∀ t, Function.update x i t ∈ Y → x i < t) ∧ x i < 1)

def bad {m : ℕ} (Y : Set (Fin m → ℝ)) (σ : Fin m → ℝ) (x : Fin m → ℝ) : Prop :=
  ∃ i, (σ i = 1 ∧ ((∀ t, Function.update x i t ∈ Y → x i < t) ∨ x i < 0)) ∨
    (σ i = -1 ∧ ((∀ t, Function.update x i t ∈ Y → t < x i) ∨ 1 < x i))

lemma good_open {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1) (hcl : IsClosed Y)
    (σ : Fin (n + 1) → ℝ) : IsOpen {x | good Y σ x} := by
  simp only [good, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [Set.ofPred_or]
  apply IsOpen.union
  · by_cases hc : σ i = 1
    · simp only [hc, true_and]
      exact (above_open Y hY hcl i).inter (isOpen_lt continuous_const (continuous_apply i))
    · simp [hc]
  · by_cases hc : σ i = -1
    · simp only [hc, true_and]
      exact (below_open Y hY hcl i).inter (isOpen_lt (continuous_apply i) continuous_const)
    · simp [hc]

lemma bad_open {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1) (hcl : IsClosed Y)
    (σ : Fin (n + 1) → ℝ) : IsOpen {x | bad Y σ x} := by
  simp only [bad, Set.ofPred_exists]
  refine isOpen_iUnion fun i => ?_
  rw [Set.ofPred_or]
  apply IsOpen.union
  · by_cases hc : σ i = 1
    · simp only [hc, true_and, Set.ofPred_or]
      exact (below_open Y hY hcl i).union (isOpen_lt (continuous_apply i) continuous_const)
    · simp [hc]
  · by_cases hc : σ i = -1
    · simp only [hc, true_and, Set.ofPred_or]
      exact (above_open Y hY hcl i).union (isOpen_lt continuous_const (continuous_apply i))
    · simp [hc]

lemma ray_bounds {m : ℕ} {σ z : Fin m → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hz : z ∈ Set.Icc (0 : Fin m → ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (i : Fin m) :
    (σ i = 1 → (z - t • σ) i ≤ 1) ∧ (σ i = -1 → 0 ≤ (z - t • σ) i) := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h0 := hz.1 i; have h1 := hz.2 i
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] <;> nlinarith

lemma good_mem {m : ℕ} {Y : Set (Fin m → ℝ)} {σ x : Fin m → ℝ} (hg : good Y σ x)
    (hb : ∀ i, (σ i = 1 → x i ≤ 1) ∧ (σ i = -1 → 0 ≤ x i)) : x ∈ Set.Icc (0 : Fin m → ℝ) 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases hg i with ⟨h1, _, h2⟩ | ⟨h1, _, _⟩
    · exact h2.le
    · exact (hb i).2 h1
  · rcases hg i with ⟨h1, _, _⟩ | ⟨h1, _, h2⟩
    · exact (hb i).1 h1
    · exact h2.le

lemma not_good_bad {n : ℕ} (Y : Set (Fin (n + 1) → ℝ))
    (hs : ∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, ∀ i : Fin (n + 1),
      ({t : ℝ | Function.update x i t ∈ Y}).Nonempty ∧ Convex ℝ {t : ℝ | Function.update x i t ∈ Y})
    {σ x : Fin (n + 1) → ℝ} (hx : x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1)
    (hg : good Y σ x) (hbad : bad Y σ x) : False := by
  obtain ⟨i, hi⟩ := hbad
  obtain ⟨t, ht⟩ := (hs x hx i).1
  have hx0 := hx.1 i; have hx1 := hx.2 i
  simp only [Pi.zero_apply, Pi.one_apply] at hx0 hx1
  rcases hg i with ⟨h1, hA, _⟩ | ⟨h1, hB, _⟩
  · rcases hi with ⟨_, hB | hlt⟩ | ⟨h2, _⟩
    · have := hA t ht; have := hB t ht; linarith
    · linarith
    · rw [h1] at h2; norm_num at h2
  · rcases hi with ⟨h2, _⟩ | ⟨_, hA | hlt⟩
    · rw [h1] at h2; norm_num at h2
    · have := hA t ht; have := hB t ht; linarith
    · linarith

lemma good_or_bad {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1)
    (hs : ∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, ∀ i : Fin (n + 1),
      ({t : ℝ | Function.update x i t ∈ Y}).Nonempty ∧ Convex ℝ {t : ℝ | Function.update x i t ∈ Y})
    {σ x : Fin (n + 1) → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hxY : x ∉ Y)
    (hb : ∀ i, (σ i = 1 → x i ≤ 1) ∧ (σ i = -1 → 0 ≤ x i)) : good Y σ x ∨ bad Y σ x := by
  by_cases hK : x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1
  · by_contra hc
    push Not at hc
    obtain ⟨hng, hnb⟩ := hc
    apply hng
    intro i
    obtain ⟨t, ht⟩ := (hs x hK i).1
    have ht01 := hY ht
    have ht0 : 0 ≤ t := by simpa using ht01.1 i
    have ht1 : t ≤ 1 := by simpa using ht01.2 i
    rcases above_or_below Y hs x hK hxY i with hA | hB
    · rcases hσ i with h | h
      · exact Or.inl ⟨h, hA, by linarith [hA t ht]⟩
      · exact absurd ⟨i, Or.inr ⟨h, Or.inl hA⟩⟩ hnb
    · rcases hσ i with h | h
      · exact absurd ⟨i, Or.inl ⟨h, Or.inl hB⟩⟩ hnb
      · exact Or.inr ⟨h, hB, by linarith [hB t ht]⟩
  · right
    simp only [Set.mem_Icc, not_and_or, Pi.le_def, not_forall, not_le] at hK
    rcases hK with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨i, ?_⟩
      rcases hσ i with h | h
      · exact Or.inl ⟨h, Or.inr (by simpa using hi)⟩
      · have := (hb i).2 h; simp at hi; linarith
    · refine ⟨i, ?_⟩
      rcases hσ i with h | h
      · have := (hb i).1 h; simp at hi; linarith
      · exact Or.inr ⟨h, Or.inr (by simpa using hi)⟩

lemma stay {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1) (hcl : IsClosed Y)
    (hs : ∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, ∀ i : Fin (n + 1),
      ({t : ℝ | Function.update x i t ∈ Y}).Nonempty ∧ Convex ℝ {t : ℝ | Function.update x i t ∈ Y})
    {σ z : Fin (n + 1) → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hz : z ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1)
    (hg : good Y σ z) {s : ℝ} (hnY : ∀ t ∈ Set.Icc 0 s, z - t • σ ∉ Y) :
    ∀ t ∈ Set.Icc 0 s, good Y σ (z - t • σ) := by
  intro t0 ht0
  by_contra hng
  have hγ : Continuous fun t : ℝ => z - t • σ := by fun_prop
  have hb0 := (good_or_bad Y hY hs hσ (hnY t0 ht0) (ray_bounds hσ hz ht0.1)).resolve_left hng
  obtain ⟨t, ht, htg, htb⟩ := isPreconnected_Icc (a := (0 : ℝ)) (b := s) _ _
    ((good_open Y hY hcl σ).preimage hγ) ((bad_open Y hY hcl σ).preimage hγ)
    (fun t ht => good_or_bad Y hY hs hσ (hnY t ht) (ray_bounds hσ hz ht.1))
    ⟨0, ⟨le_rfl, ht0.1.trans ht0.2⟩, by simpa using hg⟩ ⟨t0, ht0, hb0⟩
  exact not_good_bad Y hs (good_mem htg (ray_bounds hσ hz ht.1)) htg htb

lemma key {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1) (hc : IsCompact Y)
    (hs : ∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, ∀ i : Fin (n + 1),
      ({t : ℝ | Function.update x i t ∈ Y}).Nonempty ∧ Convex ℝ {t : ℝ | Function.update x i t ∈ Y})
    {σ z : Fin (n + 1) → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hz : z ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1)
    (hg : good Y σ z) {y : Fin (n + 1) → ℝ} (hy : y ∈ Y) {s : ℝ} (hs0 : 0 ≤ s)
    (hys : ∀ i, 0 < σ i * (y i - z i) + s) : ∃ t ∈ Set.Icc 0 s, z - t • σ ∈ Y := by
  by_contra h
  push Not at h
  have hgp := stay Y hY hc.isClosed hs hσ hz hg h s ⟨hs0, le_rfl⟩
  have hpK := good_mem hgp (ray_bounds hσ hz hs0)
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  refine orthant_empty Y hY hc hs σ hσ0 (z - s • σ) hpK (h s ⟨hs0, le_rfl⟩) Finset.univ ?_ y
    ⟨hy, fun j hj => absurd (Finset.mem_univ j) hj⟩ ?_
  · intro i _ t ht
    rcases hgp i with ⟨h1, hA, _⟩ | ⟨h1, hB, _⟩
    · rw [h1]; linarith [hA t ht]
    · rw [h1]; linarith [hB t ht]
  · intro i _
    have := hys i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases hσ i with h1 | h1 <;> rw [h1] at this ⊢ <;> nlinarith

lemma dist_ray {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (z w : Fin m → ℝ)
    (a b : ℝ) : dist (z - a • σ) (w - b • σ) ≤ dist z w + |a - b| := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have h1 := dist_le_pi_dist z w i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq] at h1 ⊢
  have : |z i - a * σ i - (w i - b * σ i)| ≤ |z i - w i| + |a - b| := by
    have e : z i - a * σ i - (w i - b * σ i) = (z i - w i) - (a - b) * σ i := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    rcases hσ i with h | h <;> rw [h] <;> simp
  linarith

lemma coord_le {m : ℕ} (z w : Fin m → ℝ) (i : Fin m) : |z i - w i| ≤ dist z w := by
  have := dist_le_pi_dist z w i
  rwa [Real.dist_eq] at this

lemma retract_exists {n : ℕ} (Y : Set (Fin (n + 1) → ℝ)) (hY : Y ⊆ Set.Icc 0 1)
    (hc : IsCompact Y)
    (hs : ∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, ∀ i : Fin (n + 1),
      ({t : ℝ | Function.update x i t ∈ Y}).Nonempty ∧ Convex ℝ {t : ℝ | Function.update x i t ∈ Y}) :
    ∃ r : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ), ContinuousOn r (Set.Icc 0 1) ∧
      (∀ z ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, r z ∈ Y) ∧ (∀ y ∈ Y, r y = y) := by
  classical
  let sg : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun z i =>
    if (∀ t, Function.update z i t ∈ Y → t < z i) then 1 else -1
  have hsg : ∀ z i, sg z i = 1 ∨ sg z i = -1 := by
    intro z i; simp only [sg]; split_ifs <;> simp
  have hgood : ∀ z ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, z ∉ Y → good Y (sg z) z := by
    intro z hz hzY i
    obtain ⟨t, ht⟩ := (hs z hz i).1
    have ht0 : 0 ≤ t := by simpa using (hY ht).1 i
    have ht1 : t ≤ 1 := by simpa using (hY ht).2 i
    by_cases hA : ∀ t, Function.update z i t ∈ Y → t < z i
    · left
      exact ⟨by simp only [sg, if_pos hA], hA, by linarith [hA t ht]⟩
    · right
      have hB := (above_or_below Y hs z hz hzY i).resolve_left hA
      exact ⟨by simp only [sg, if_neg hA], hB, by linarith [hB t ht]⟩
  have h0K : (0 : Fin (n + 1) → ℝ) ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1 :=
    ⟨le_rfl, fun _ => zero_le_one⟩
  obtain ⟨t00, ht00⟩ := (hs 0 h0K 0).1
  set y0 := Function.update (0 : Fin (n + 1) → ℝ) 0 t00
  let hit : (Fin (n + 1) → ℝ) → Set ℝ := fun z => {t | 0 ≤ t ∧ z - t • sg z ∈ Y}
  let τ : (Fin (n + 1) → ℝ) → ℝ := fun z => sInf (hit z)
  have hbound : ∀ z ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, z ∉ Y → ∀ y ∈ Y, ∀ s, 0 ≤ s →
      (∀ i, 0 < sg z i * (y i - z i) + s) → τ z ≤ s ∧ τ z ∈ hit z := by
    intro z hz hzY y hy s hs0 hys
    obtain ⟨t, ht, hty⟩ := key Y hY hc hs (hsg z) hz (hgood z hz hzY) hy hs0 hys
    have hbdd : BddBelow (hit z) := ⟨0, fun t ht => ht.1⟩
    have hcl : IsClosed (hit z) := by
      apply IsClosed.inter isClosed_Ici
      exact hc.isClosed.preimage (by fun_prop)
    exact ⟨(csInf_le hbdd ⟨ht.1, hty⟩).trans ht.2, hcl.csInf_mem ⟨t, ht.1, hty⟩ hbdd⟩
  have hτ : ∀ z ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1, z ∉ Y → τ z ∈ hit z := by
    intro z hz hzY
    refine (hbound z hz hzY y0 ht00 2 (by norm_num) fun i => ?_).2
    have h1 := (hY ht00).1 i; have h2 := (hY ht00).2 i
    have h3 := hz.1 i; have h4 := hz.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at h1 h2 h3 h4
    rcases hsg z i with h | h <;> rw [h] <;> linarith
  let r : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z => if z ∈ Y then z else z - τ z • sg z
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro z0 hz0 ε hε
    have hcb : ∀ z i, -dist z z0 ≤ z0 i - z i ∧ z0 i - z i ≤ dist z z0 := by
      intro z i
      have := coord_le z0 z i
      rw [dist_comm] at this
      exact abs_le.mp this
    by_cases hz0Y : z0 ∈ Y
    · refine ⟨ε / 3, by positivity, fun z hz hd => ?_⟩
      by_cases hzz : z = z0
      · subst hzz; simp [hε]
      have hdpos : 0 < dist z z0 := dist_pos.mpr hzz
      by_cases hzY : z ∈ Y
      · simp only [r, hzY, hz0Y, if_true]; linarith
      · have hpos : ∀ i, 0 < sg z i * (z0 i - z i) + 2 * dist z z0 := by
          intro i
          have := hcb z i
          rcases hsg z i with h | h <;> rw [h] <;> linarith
        have hb := (hbound z hz hzY z0 hz0Y (2 * dist z z0) (by positivity) hpos).1
        have ht0 := (hτ z hz hzY).1
        simp only [r, hzY, hz0Y, if_false, if_true]
        have := dist_ray (hsg z) z z0 (τ z) 0
        rw [zero_smul, sub_zero, sub_zero, abs_of_nonneg ht0] at this
        linarith
    · have hg0 := hgood z0 hz0 hz0Y
      have hO : IsOpen ({x | good Y (sg z0) x} ∩ Yᶜ) :=
        (good_open Y hY hc.isClosed (sg z0)).inter hc.isClosed.isOpen_compl
      obtain ⟨δ1, hδ1, hball⟩ := Metric.isOpen_iff.1 hO z0 ⟨hg0, hz0Y⟩
      refine ⟨min δ1 (ε / 3), by positivity, fun z hz hd => ?_⟩
      by_cases hzz : z = z0
      · subst hzz; simp [hε]
      have hdpos : 0 < dist z z0 := dist_pos.mpr hzz
      have hd1 : dist z z0 < δ1 := lt_of_lt_of_le hd (min_le_left _ _)
      have hd2 : dist z z0 < ε / 3 := lt_of_lt_of_le hd (min_le_right _ _)
      have hzO := hball (Metric.mem_ball.2 hd1)
      have hzY : z ∉ Y := hzO.2
      have hgz : good Y (sg z0) z := hzO.1
      have hsgz : sg z = sg z0 := by
        funext i
        rcases hgz i with ⟨h1, hA, _⟩ | ⟨h1, hB, _⟩
        · simp only [sg, if_pos hA]; exact h1.symm
        · obtain ⟨t, ht⟩ := (hs z hz i).1
          have hnA : ¬ (∀ t, Function.update z i t ∈ Y → t < z i) := fun hA => by
            linarith [hA t ht, hB t ht]
          simp only [sg, if_neg hnA]; exact h1.symm
      have hτz := hτ z hz hzY
      have hτ0 := hτ z0 hz0 hz0Y
      have le1 : τ z ≤ τ z0 + 2 * dist z z0 := by
        refine (hbound z hz hzY _ hτ0.2 _ (by linarith [hτ0.1]) fun i => ?_).1
        rw [hsgz]
        have := hcb z i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases hsg z0 i with h | h <;> rw [h] <;> linarith
      have le2 : τ z0 ≤ τ z + 2 * dist z z0 := by
        refine (hbound z0 hz0 hz0Y _ hτz.2 _ (by linarith [hτz.1]) fun i => ?_).1
        rw [hsgz]
        have := hcb z i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases hsg z0 i with h | h <;> rw [h] <;> linarith
      simp only [r, hzY, hz0Y, if_false]
      rw [hsgz]
      have := dist_ray (hsg z0) z z0 (τ z) (τ z0)
      have habs : |τ z - τ z0| ≤ 2 * dist z z0 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  · intro z hz
    by_cases hzY : z ∈ Y
    · simp [r, hzY]
    · simp only [r, hzY, if_false]
      exact (hτ z hz hzY).2
  · intro y hy
    simp [r, hy]

end P309667

open P309667 in
theorem OMA.solution : type_of% @OMA.S_mo_309667.main := by
  intro n Y hY hc hs
  obtain ⟨r, hr, hrY, hrid⟩ := retract_exists Y hY hc hs
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1 :=
    ⟨le_rfl, fun _ => zero_le_one⟩
  exact contractible_of_retract Y hY _ (hrY 0 h0) r hr hrY hrid
