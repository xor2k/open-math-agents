import OMAStatements.S_mo_403318
open OMA.S_mo_403318
open Set Topology
open Filter

namespace D403318

abbrev Ix := ℕ × ℕ
abbrev V := Ix → ℝ

def cut (n : ℕ) (x : V) : V := fun i => if i.1 < n then x i else 0
def arms (n : ℕ) := max 1 n

def Good (a : ℕ → V) (x : V) : Prop :=
  (∀ i, x i ∈ Icc 0 1) ∧
  ∀ i, 0 < x i →
    i.2 < arms i.1 ∧ cut i.1 x = a i.1 ∧
      ∀ j : Ix, j.1 = i.1 → j ≠ i → x j = 0

abbrev K (a : ℕ → V) := {x : V // Good a x}

lemma zero_good (a : ℕ → V) : Good a 0 := by
  constructor
  · intro i
    exact ⟨le_rfl, zero_le_one⟩
  · intro i h
    exact (lt_irrefl _ h).elim

lemma good_cut {a : ℕ → V} {x : V} (hx : Good a x) (n : ℕ) :
    Good a (cut n x) := by
  constructor
  · intro i
    by_cases h : i.1 < n
    · simpa [cut, h] using hx.1 i
    · simp [cut, h]
  · intro i hi
    have hn : i.1 < n := by by_contra! h; simpa [cut, not_lt.mpr h] using hi
    have hh := hx.2 i (by simpa [cut, hn] using hi)
    refine ⟨hh.1, ?_, ?_⟩
    · rw [← hh.2.1]
      funext j
      by_cases hj : j.1 < i.1
      · simp [cut, hj, hj.trans hn]
      · simp [cut, hj]
    · intro j hj hji
      simp [cut, hj, hn, hh.2.2 j hj hji]

def tip (a : ℕ → V) (i : Ix) (t : ℝ) : V := Function.update (a i.1) i t

lemma tip_same (a : ℕ → V) (i : Ix) (t : ℝ) : tip a i t i = t := by simp [tip]
lemma tip_other (a : ℕ → V) {i j : Ix} (t : ℝ) (h : j ≠ i) :
    tip a i t j = a i.1 j := by simp [tip, h]

lemma tip_good {a : ℕ → V} {i : Ix} (ha : Good a (a i.1))
    (hz : ∀ j : Ix, i.1 ≤ j.1 → a i.1 j = 0)
    (hi : i.2 < arms i.1) {t : ℝ} (ht : t ∈ Icc 0 1) : Good a (tip a i t) := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      simpa [tip_same] using ht
    · simpa [tip_other a t h] using ha.1 j
  · intro j hj
    by_cases h : j = i
    · subst j
      refine ⟨hi, ?_, fun k hk hki => ?_⟩
      · funext k
        by_cases hk : k.1 < i.1
        · have hki : k ≠ i := fun e => (ne_of_lt hk) (congrArg Prod.fst e)
          simp [cut, hk, tip_other a t hki]
        · simp [cut, hk, hz k (Nat.le_of_not_gt hk)]
      · rw [tip_other a t hki, hz k (by omega)]
    · have hpos : 0 < a i.1 j := by simpa [tip_other a t h] using hj
      have hlt : j.1 < i.1 := by
        by_contra! hh
        simpa [hz j hh] using hpos
      have hh := ha.2 j hpos
      refine ⟨hh.1, ?_, fun k hk hkj => ?_⟩
      · rw [← hh.2.1]
        funext k
        by_cases hk : k.1 < j.1
        · have hki : k ≠ i := fun e => (ne_of_lt (hk.trans hlt)) (congrArg Prod.fst e)
          simp [cut, hk, tip_other a t hki]
        · simp [cut, hk]
      · have hki : k ≠ i := fun e => (ne_of_lt (hk.trans_lt hlt)) (congrArg Prod.fst e)
        rw [tip_other a t hki, hh.2.2 k hk hkj]

lemma good_min {a : ℕ → V} {x y : V} (hx : Good a x) (hy : Good a y) :
    Good a (fun i => min (x i) (y i)) := by
  constructor
  · intro i
    exact ⟨le_min (hx.1 i).1 (hy.1 i).1, (min_le_left ..).trans (hx.1 i).2⟩
  · intro i hi
    have h := hx.2 i (lt_of_lt_of_le hi (min_le_left ..))
    have h' := hy.2 i (lt_of_lt_of_le hi (min_le_right ..))
    refine ⟨h.1, ?_, fun j hj hji => ?_⟩
    · funext j
      by_cases hj : j.1 < i.1
      · have e := congrFun h.2.1 j
        have e' := congrFun h'.2.1 j
        simp [cut, hj] at e e' ⊢
        simp [e, e']
      · have e := congrFun h.2.1 j
        simp [cut, hj] at e ⊢
        exact e
    · simp [h.2.2 j hj hji, h'.2.2 j hj hji]

def ramp (x y : V) (t : ℝ) : V := fun i =>
  min (y i) (max (x i) (t - i.1))

lemma ramp_bounds {x y : V} (h : x ≤ y) (t : ℝ) (i : Ix) :
    x i ≤ ramp x y t i ∧ ramp x y t i ≤ y i :=
  ⟨le_min (h i) (le_max_left ..), min_le_left ..⟩

lemma good_ramp {a : ℕ → V} {x y : V} (hx : Good a x) (hy : Good a y)
    (h : x ≤ y) (t : ℝ) : Good a (ramp x y t) := by
  constructor
  · intro i
    exact ⟨(hx.1 i).1.trans (ramp_bounds h t i).1, (ramp_bounds h t i).2.trans (hy.1 i).2⟩
  · intro i hi
    have hp := hy.2 i (hi.trans_le (ramp_bounds h t i).2)
    refine ⟨hp.1, ?_, fun j hj hji => ?_⟩
    · rw [← hp.2.1]
      funext j
      by_cases hj : j.1 < i.1
      · simp only [cut, if_pos hj]
        by_cases hxi : 0 < x i
        · have e := congrFun (hx.2 i hxi).2.1 j
          have e' := congrFun hp.2.1 j
          simp [cut, hj] at e e'
          exact le_antisymm (ramp_bounds h t j).2 (by rw [e', ← e]; exact (ramp_bounds h t j).1)
        · have ht : (i.1 : ℝ) < t := by
            by_contra! ht
            have hh : max (x i) (t - ↑i.1) ≤ 0 := max_le (le_of_not_gt hxi) (sub_nonpos.mpr ht)
            exact (not_lt_of_ge ((min_le_right ..).trans hh)) hi
          have hj' : (j.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast hj
          exact min_eq_left (le_max_of_le_right (by linarith [(hy.1 j).2]))
      · simp [cut, hj]
    · exact le_antisymm ((ramp_bounds h t j).2.trans (hp.2.2 j hj hji).le)
        ((hx.1 j).1.trans (ramp_bounds h t j).1)

lemma ord_box {a : ℕ → V} (s : Ix → Set ℝ) (hs : ∀ i, (s i).OrdConnected) :
    IsPreconnected {x : K a | ∀ i, x.val i ∈ s i} := by
  let B : Set (K a) := {x | ∀ i, x.val i ∈ s i}
  have arc (x y : K a) (hx : x ∈ B) (hy : y ∈ B) (h : x.val ≤ y.val) :
      ∃ S ⊆ B, x ∈ S ∧ y ∈ S ∧ IsPreconnected S := by
    let f : ℝ → K a := fun t => ⟨ramp x.val y.val t, good_ramp x.property y.property h t⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      exact continuous_pi fun i => (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const)))
    have hlim : Tendsto f atTop (𝓝 y) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ((i.1 : ℝ) + 1)] with t ht
      show y.val i = ramp x.val y.val t i
      exact (min_eq_left (le_max_of_le_right (by linarith [(y.property.1 i).2]))).symm
    refine ⟨range f ∪ {y}, ?_, Or.inl ⟨0, ?_⟩, Or.inr rfl, ?_⟩
    · rintro z (⟨t, rfl⟩ | rfl)
      · exact fun i => (hs i).out (hx i) (hy i) (ramp_bounds h t i)
      · exact hy
    · apply Subtype.ext
      funext i
      change min (y.val i) (max (x.val i) (0 - ↑i.1)) = x.val i
      rw [max_eq_left (by linarith [(x.property.1 i).1, Nat.cast_nonneg (α := ℝ) i.1]), min_eq_right (h i)]
    · apply (isPreconnected_range hf).subset_closure subset_union_left
      exact union_subset subset_closure (singleton_subset_iff.mpr
        (mem_closure_of_tendsto hlim (Eventually.of_forall fun t => mem_range_self t)))
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let z : K a := ⟨fun i => min (x.val i) (y.val i), good_min x.property y.property⟩
  have hz : z ∈ B := fun i => min_rec' (· ∈ s i) (hx i) (hy i)
  obtain ⟨S, hS, hzs, hxs, hs'⟩ := arc z x hz hx (fun i => min_le_left ..)
  obtain ⟨T, hT, hzt, hyt, ht'⟩ := arc z y hz hy (fun i => min_le_right ..)
  exact ⟨S ∪ T, union_subset hS hT, Or.inl hxs, Or.inr hyt, hs'.union z hzs hzt ht'⟩


lemma closed_good (a : ℕ → V) : IsClosed {x | Good a x} := by
  have hc (n : ℕ) : Continuous (cut n) := by
    apply continuous_pi
    intro i
    by_cases h : i.1 < n
    · simpa [cut, h] using (continuous_apply i : Continuous fun x : V => x i)
    · simpa [cut, h] using (continuous_const : Continuous fun _ : V => (0 : ℝ))
  have eqs (i : Ix) : IsClosed {x : V | i.2 < arms i.1 ∧ cut i.1 x = a i.1 ∧
        ∀ j : Ix, j.1 = i.1 → j ≠ i → x j = 0} := by
    simp only [Set.setOf_and, Set.setOf_forall]
    refine (isClosed_const).inter ((isClosed_eq (hc _) continuous_const).inter ?_)
    apply isClosed_iInter
    intro j
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const
  unfold Good
  simp only [Set.setOf_and, Set.setOf_forall]
  refine (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter ?_
  apply isClosed_iInter
  intro i
  have e : {x : V | 0 < x i → i.2 < arms i.1 ∧ cut i.1 x = a i.1 ∧
      ∀ j : Ix, j.1 = i.1 → j ≠ i → x j = 0} =
      {x : V | x i ≤ 0} ∪ {x : V | i.2 < arms i.1 ∧ cut i.1 x = a i.1 ∧
      ∀ j : Ix, j.1 = i.1 → j ≠ i → x j = 0} := by
    ext x
    simp [imp_iff_not_or, not_lt]
  rw [e]
  exact (isClosed_le (continuous_apply i) continuous_const).union (eqs i)

lemma compact_K (a : ℕ → V) : CompactSpace (K a) := by
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_pi_infinite fun _ => isCompact_Icc).of_isClosed_subset (closed_good a) (fun _ hx => hx.1)

lemma connected_K (a : ℕ → V) : ConnectedSpace (K a) := by
  have h := ord_box (a := a) (fun _ => (univ : Set ℝ)) (fun _ => ordConnected_univ)
  have he : {x : K a | ∀ i, x.val i ∈ (univ : Set ℝ)} = univ := by ext; simp
  rw [he] at h
  letI : Nonempty (K a) := ⟨⟨0, zero_good a⟩⟩
  exact { isPreconnected_univ := h, toNonempty := inferInstance }

lemma local_K (a : ℕ → V) : LocallyConnectedSpace (K a) := by
  rw [locallyConnectedSpace_iff_connectedComponentIn_open]
  intro F hF x hx
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hF
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hyU := connectedComponentIn_subset _ _ hy
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU y.val hyU
  have H (i : Ix) (hi : i ∈ I) :
      ∃ l r : ℝ, y.val i ∈ Ioo l r ∧ Ioo l r ⊆ u i := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hu i hi).1 _ (hu i hi).2
    exact ⟨y.val i - ε, y.val i + ε, ⟨by linarith, by linarith⟩,
      by simpa [Real.ball_eq_Ioo] using hb⟩
  classical
  let s (i : Ix) : Set ℝ := if hi : i ∈ I then
    Ioo (H i hi).choose (H i hi).choose_spec.choose else univ
  let B : Set (K a) := {z | ∀ i, z.val i ∈ s i}
  have hB : IsOpen B := by
    have e : B = Subtype.val ⁻¹' ((↑I : Set Ix).pi s) := by
      ext z
      simp only [B, mem_setOf_eq, mem_preimage, Set.mem_pi, Finset.mem_coe]
      exact ⟨fun h i _ => h i, fun h i => by by_cases hi : i ∈ I; exact h i hi; simp [s, hi]⟩
    rw [e]
    apply IsOpen.preimage continuous_subtype_val
    apply isOpen_set_pi I.finite_toSet
    intro i hi
    simp [s, show i ∈ I from hi, isOpen_Ioo]
  have hyB : y ∈ B := by
    intro i
    by_cases hi : i ∈ I
    · simpa [s, hi] using (H i hi).choose_spec.choose_spec.1
    · simp [s, hi]
  have hBF : B ⊆ Subtype.val ⁻¹' U := by
    intro z hz
    apply hsub
    intro i hi
    have hi' : i ∈ I := hi
    exact (H i hi').choose_spec.choose_spec.2 (by simpa [s, hi'] using hz i)
  have hBc : IsPreconnected B := ord_box s (fun i => by
    by_cases hi : i ∈ I <;> simp [s, hi] <;> infer_instance)
  have hb : B ⊆ connectedComponentIn (Subtype.val ⁻¹' U) y :=
    hBc.subset_connectedComponentIn hyB hBF
  exact Filter.mem_of_superset (hB.mem_nhds hyB) (hb.trans (by
    rw [connectedComponentIn_eq hy]))

def code (i : Ix) (q : ℚ) : ℕ := Nat.pair i.1 (Nat.pair i.2 (Encodable.encode q)) + 1

noncomputable def height (q : ℚ) : ℝ := (q : ℝ) + Real.sqrt 2

def Task (n : ℕ) (u : Ix × ℚ) : Prop :=
  n = code u.1 u.2 ∧ u.1.2 < arms u.1.1 ∧ height u.2 ∈ Ioo 0 1

lemma task_unique {n : ℕ} {u v : Ix × ℚ} (hu : Task n u) (hv : Task n v) : u = v := by
  have e : code u.1 u.2 = code v.1 v.2 := hu.1.symm.trans hv.1
  have e₁ := congrArg Nat.unpair (Nat.add_right_cancel e)
  simp only [code, Nat.unpair_pair] at e₁
  have e₂ := congrArg Nat.unpair (congrArg Prod.snd e₁)
  simp only [Nat.unpair_pair] at e₂
  have h₁ := congrArg (fun z : ℕ × ℕ => z.1) e₁
  have h₂ := congrArg (fun z : ℕ × ℕ => z.1) e₂
  exact Prod.ext (Prod.ext h₁ h₂) (Encodable.encode_injective (congrArg Prod.snd e₂))

noncomputable def plan (n : ℕ) : Ix × ℝ := by
  classical
  exact if h : ∃ u, Task n u then (h.choose.1, height h.choose.2)
    else ((0, 0), 1 / ((n : ℝ) + 2))

lemma plan_task {n : ℕ} {u : Ix × ℚ} (h : Task n u) :
    plan n = (u.1, height u.2) := by
  classical
  have hh : ∃ v, Task n v := ⟨u, h⟩
  simp [plan, hh, task_unique hh.choose_spec h]

lemma plan_lt (n : ℕ) (hn : 0 < n) : (plan n).1.1 < n := by
  classical
  by_cases h : ∃ u, Task n u
  · rw [plan_task h.choose_spec]
    exact (Nat.lt_succ_of_le (Nat.left_le_pair ..)).trans_eq h.choose_spec.1.symm
  · simpa [plan, h] using hn

lemma plan_valid (n : ℕ) : (plan n).1.2 < arms (plan n).1.1 ∧ (plan n).2 ∈ Ioo 0 1 := by
  classical
  by_cases h : ∃ u, Task n u
  · rw [plan_task h.choose_spec]
    exact h.choose_spec.2
  · simp only [plan, dif_neg h]
    refine ⟨by decide, one_div_pos.mpr (by positivity), (div_lt_iff₀ (by positivity)).mpr ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]

lemma height_ne (q r : ℚ) : height q ≠ (r : ℝ) := by
  intro h
  apply irrational_sqrt_two.ne_rat (r - q)
  push_cast
  unfold height at h
  linarith

lemma plan_inj : Function.Injective plan := by
  classical
  intro n m e
  by_cases h : ∃ u, Task n u
  · rw [plan_task h.choose_spec] at e
    by_cases h' : ∃ u, Task m u
    · rw [plan_task h'.choose_spec] at e
      have hh : h.choose.2 = h'.choose.2 := by
        have := congrArg Prod.snd e
        unfold height at this
        exact_mod_cast add_right_cancel this
      exact h.choose_spec.1.trans ((by rw [congrArg Prod.fst e, hh] : code h.choose.1 h.choose.2 = code h'.choose.1 h'.choose.2).trans h'.choose_spec.1.symm)
    · simp only [plan, dif_neg h'] at e
      exact (height_ne h.choose.2 (1 / ((m : ℚ) + 2)) (by push_cast; exact congrArg Prod.snd e)).elim
  · by_cases h' : ∃ u, Task m u
    · rw [plan_task h'.choose_spec] at e
      simp only [plan, dif_neg h] at e
      exact (height_ne h'.choose.2 (1 / ((n : ℚ) + 2)) (by push_cast; exact (congrArg Prod.snd e).symm)).elim
    · simp only [plan, dif_neg h, dif_neg h'] at e
      have ee : 1 / ((n : ℝ) + 2) = 1 / ((m : ℝ) + 2) := congrArg Prod.snd e
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp at ee
      exact_mod_cast (by linarith : (n : ℝ) = m)

noncomputable def anchor (n : ℕ) : V :=
  match n with
  | 0 => 0
  | n+1 => Function.update (anchor (plan (n+1)).1.1) (plan (n+1)).1 (plan (n+1)).2
termination_by n
decreasing_by exact plan_lt _ (Nat.zero_lt_succ _)

lemma anchor_eq (n : ℕ) (hn : 0 < n) :
    anchor n = tip anchor (plan n).1 (plan n).2 := by
  cases n with
  | zero => omega
  | succ n => rw [anchor]; rfl

lemma anchor_zero (n : ℕ) (i : Ix) (h : n ≤ i.1) : anchor n i = 0 := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hn : 0 < n
    · rw [anchor_eq n hn, tip_other]
      · exact ih _ (plan_lt n hn) i ((plan_lt n hn).le.trans h)
      · intro e
        have := congrArg Prod.fst e
        have := plan_lt n hn
        omega
    · have : n = 0 := by omega
      subst n
      simp [anchor]

lemma anchor_good (n : ℕ) : Good anchor (anchor n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 0 < n
    · rw [anchor_eq n hn]
      have h := plan_valid n
      exact tip_good (ih _ (plan_lt n hn)) (anchor_zero _) h.1 ⟨h.2.1.le, h.2.2.le⟩
    · have : n = 0 := by omega
      subst n
      simpa [anchor] using zero_good anchor


abbrev X := K anchor

def root : X := ⟨0, zero_good anchor⟩

def Last (x : V) (i : Ix) : Prop :=
  0 < x i ∧ ∀ j : Ix, i.1 ≤ j.1 → j ≠ i → x j = 0

lemma last_tip (i : Ix) {t : ℝ} (ht : 0 < t) : Last (tip anchor i t) i := by
  refine ⟨by simpa [tip_same] using ht, fun j hj hji => ?_⟩
  rw [tip_other anchor t hji, anchor_zero _ _ hj]

lemma last_unique {x : V} {i j : Ix} (hi : Last x i) (hj : Last x j) : i = j := by
  by_contra h
  rcases le_total i.1 j.1 with h₁ | h₂
  · exact (ne_of_gt hj.1) (hi.2 j h₁ (Ne.symm h))
  · exact (ne_of_gt hi.1) (hj.2 i h₂ h)

lemma last_repr {x : V} {i : Ix} (hx : Good anchor x) (hi : Last x i) :
    x = tip anchor i (x i) := by
  funext j
  by_cases e : j = i
  · subst j
    rw [tip_same]
  · rw [tip_other anchor _ e]
    by_cases h : j.1 < i.1
    · simpa [cut, h] using congrFun (hx.2 i hi.1).2.1 j
    · rw [hi.2 j (by omega) e, anchor_zero _ _ (by omega)]

lemma anchor_last (n : ℕ) (hn : 0 < n) : Last (anchor n) (plan n).1 := by
  rw [anchor_eq n hn]
  exact last_tip _ (plan_valid n).2.1

lemma anchor_ne_zero (n : ℕ) (hn : 0 < n) : anchor n ≠ 0 := by
  intro e
  have hh := (anchor_last n hn).1
  rw [e] at hh
  exact lt_irrefl _ hh

lemma anchor_inj {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (e : anchor n = anchor m) : n = m := by
  have h := anchor_last n hn
  rw [e] at h
  have hp := last_unique h (anchor_last m hm)
  apply plan_inj
  apply Prod.ext hp
  have ee := congrFun e (plan n).1
  rw [anchor_eq n hn, anchor_eq m hm, tip_same, hp, tip_same] at ee
  exact ee

def Dir (x : V) (i : Ix) : Prop :=
  i.2 < arms i.1 ∧ cut i.1 x = anchor i.1 ∧
  (∀ j : Ix, i.1 ≤ j.1 → j ≠ i → x j = 0) ∧ x i < 1

def Down (x : X) : Set X := {y | ¬ x.val ≤ y.val}
def Up (x : X) (i : Ix) : Set X := {y | x.val i < y.val i}

lemma open_down (x : X) : IsOpen (Down x) := by
  have e : Down x = ⋃ i, {y : X | y.val i < x.val i} := by
    ext y
    change (¬ ∀ i, x.val i ≤ y.val i) ↔ _
    simp [not_le]
  rw [e]
  exact isOpen_iUnion fun i => isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const

lemma open_up (x : X) (i : Ix) : IsOpen (Up x i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

lemma pre_up (x : X) (i : Ix) : IsPreconnected (Up x i) := by
  classical
  simpa [Up] using (ord_box (a := anchor)
    (fun j => if j = i then Ioi (x.val i) else univ)
    (fun j => by by_cases h : j = i <;> simp [h] <;> infer_instance))

lemma down_box (x : X) (i : Ix) : IsPreconnected {y : X | y.val i < x.val i} := by
  classical
  simpa using (ord_box (a := anchor)
    (fun j => if j = i then Iio (x.val i) else univ)
    (fun j => by by_cases h : j = i <;> simp [h] <;> infer_instance))

lemma pre_down (x : X) : IsPreconnected (Down x) := by
  apply isPreconnected_of_forall_pair
  intro y hy z hz
  obtain ⟨i, hi⟩ : ∃ i, y.val i < x.val i := by
    change ¬ ∀ i, x.val i ≤ y.val i at hy
    simpa [not_le] using hy
  obtain ⟨j, hj⟩ : ∃ j, z.val j < x.val j := by
    change ¬ ∀ i, x.val i ≤ z.val i at hz
    simpa [not_le] using hz
  refine ⟨{w | w.val i < x.val i} ∪ {w | w.val j < x.val j}, ?_, Or.inl hi, Or.inr hj,
    (down_box x i).union root ((y.property.1 i).1.trans_lt hi)
      ((z.property.1 j).1.trans_lt hj) (down_box x j)⟩
  intro w hw h
  rcases hw with hh | hh
  · exact (not_lt_of_ge (h i)) hh
  · exact (not_lt_of_ge (h j)) hh

lemma dir_up {x y : X} {i : Ix} (h : Dir x.val i) (hy : y ∈ Up x i) :
    x.val ≤ y.val ∧ ∀ j : Ix, j.1 < i.1 → y.val j = x.val j := by
  have hpos := (x.property.1 i).1.trans_lt hy
  have e := (y.property.2 i hpos).2.1.trans h.2.1.symm
  have eq j (hj : j.1 < i.1) : y.val j = x.val j := by simpa [cut, hj] using congrFun e j
  refine ⟨fun j => ?_, eq⟩
  by_cases hj : j.1 < i.1
  · rw [eq j hj]
  · by_cases e : j = i
    · subst j
      exact hy.le
    · rw [h.2.2.1 j (by omega) e]
      exact (y.property.1 j).1

lemma up_unique {x y : X} {i j : Ix} (hi : Dir x.val i) (hj : Dir x.val j)
    (hyi : y ∈ Up x i) (hyj : y ∈ Up x j) : i = j := by
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact ((ne_of_gt hyi) ((dir_up hj hyj).2 i h)).elim
  · by_contra e
    have hh := (y.property.2 i ((x.property.1 i).1.trans_lt hyi)).2.2 j h.symm (Ne.symm e)
    exact (ne_of_gt ((x.property.1 j).1.trans_lt hyj)) hh
  · exact ((ne_of_gt hyj) ((dir_up hi hyi).2 j h)).elim

lemma dir_cover {x y : X} (h : x.val ≤ y.val) (hne : y ≠ x) :
    ∃ i, Dir x.val i ∧ y ∈ Up x i := by
  classical
  have hne' : ∃ n : ℕ, ∃ i : Ix, i.1 = n ∧ x.val i < y.val i := by
    by_contra! hh
    apply hne
    apply Subtype.ext
    funext i
    exact le_antisymm (hh i.1 i rfl) (h i)
  obtain ⟨i, hi, hlt⟩ := Nat.find_spec hne'
  have eq (j : Ix) (hj : j.1 < i.1) : x.val j = y.val j := by
    apply le_antisymm (h j)
    by_contra! he
    exact (Nat.not_lt_of_ge (Nat.find_min' hne' ⟨j, rfl, he⟩)) (hi ▸ hj)
  have hy := y.property.2 i ((x.property.1 i).1.trans_lt hlt)
  refine ⟨i, ⟨hy.1, ?_, ?_, hlt.trans_le (y.property.1 i).2⟩, hlt⟩
  · rw [← hy.2.1]
    funext j
    by_cases hj : j.1 < i.1
    · simp [cut, hj, eq j hj]
    · simp [cut, hj]
  · intro j hj hji
    rcases eq_or_lt_of_le hj with hj | hj
    · exact le_antisymm ((h j).trans (hy.2.2 j hj.symm hji).le) (x.property.1 j).1
    · by_contra he
      have hp : 0 < x.val j := lt_of_le_of_ne (x.property.1 j).1 (Ne.symm he)
      have e := (x.property.2 j hp).2.1.trans (y.property.2 j (hp.trans_le (h j))).2.1.symm
      exact (ne_of_lt hlt) (by simpa [cut, hj] using congrFun e i)

lemma dir_nonempty {x : X} {i : Ix} (hi : Dir x.val i) : (Up x i).Nonempty := by
  let y : X := ⟨tip anchor i 1, tip_good (anchor_good _) (anchor_zero _) hi.1 (by simp)⟩
  exact ⟨y, by simpa [Up, y, tip_same] using hi.2.2.2⟩

lemma down_nonempty {x : X} (hx : x.val ≠ 0) : (Down x).Nonempty := by
  refine ⟨root, fun h => hx ?_⟩
  funext i
  exact le_antisymm (h i) (x.property.1 i).1


lemma partition_components {Y I : Type*} [TopologicalSpace Y] (s : I → Set Y)
    (ho : ∀ i, IsOpen (s i)) (hp : ∀ i, IsPreconnected (s i)) (hn : ∀ i, (s i).Nonempty)
    (hc : ∀ y, ∃ i, y ∈ s i) (hd : ∀ i j y, y ∈ s i → y ∈ s j → i = j) :
    Nonempty (ConnectedComponents Y ≃ I) := by
  classical
  choose p h using hn
  have H (i : I) (y : Y) (hy : y ∈ s i) : connectedComponent y = s i := by
    apply Subset.antisymm _ ((hp i).subset_connectedComponent hy)
    let T := ⋃ j : {j : I // j ≠ i}, s j.val
    apply isPreconnected_connectedComponent.subset_left_of_subset_union (ho i)
      (show IsOpen T from isOpen_iUnion fun j : {j : I // j ≠ i} => ho j.val) ?_ ?_ ⟨y, mem_connectedComponent, hy⟩
    · refine disjoint_left.mpr fun z hz ht => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      exact j.property (hd _ _ z hj hz)
    · intro z hz
      obtain ⟨j, hj⟩ := hc z
      by_cases e : j = i
      · exact Or.inl (e ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, e⟩, hj⟩)
  let f : I → ConnectedComponents Y := fun i => ConnectedComponents.mk (p i)
  refine ⟨(Equiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro i j e
    have ee := ConnectedComponents.coe_eq_coe.mp e
    rw [H i _ (h i), H j _ (h j)] at ee
    exact hd i j _ (h i) (ee ▸ h i)
  · intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := hc y
    exact ⟨i, ConnectedComponents.coe_eq_coe.mpr ((H i _ (h i)).trans (H i _ hi).symm)⟩

abbrev Labels (x : X) := {u : Unit // x.val ≠ 0} ⊕ {i : Ix // Dir x.val i}

lemma degree_labels (x : X) : degree x = ENat.card (Labels x) := by
  let S : Labels x → Set X := Sum.elim (fun _ => Down x) (fun i => Up x i.val)
  have avoid (i : Labels x) : x ∉ S i := by
    cases i
    · change ¬ (¬ x.val ≤ x.val)
      exact fun h => h le_rfl
    · exact lt_irrefl (x.val _)
  have unique (i j : Labels x) (y : X) (hi : y ∈ S i) (hj : y ∈ S j) : i = j := by
    cases i with
    | inl i =>
      cases j with
      | inl j => congr 1; exact Subsingleton.elim _ _
      | inr j => exact (hi (dir_up j.property hj).1).elim
    | inr i =>
      cases j with
      | inl j => exact (hj (dir_up i.property hi).1).elim
      | inr j => exact congrArg Sum.inr (Subtype.ext (up_unique i.property j.property hi hj))
  let P := {y : X | y ≠ x}
  have e (i : Labels x) : Subtype.val '' ((Subtype.val : P → X) ⁻¹' S i) = S i := by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hy
      exact ⟨⟨y, fun h => avoid i (h ▸ hy)⟩, hy, rfl⟩
  obtain ⟨E⟩ := partition_components (fun i => (Subtype.val : P → X) ⁻¹' S i)
    (fun i => (show IsOpen (S i) by cases i; exact open_down _; exact open_up _ _).preimage continuous_subtype_val)
    (fun i => Topology.IsInducing.subtypeVal.isPreconnected_image.mp (by
      rw [e]; cases i; exact pre_down _; exact pre_up _ _))
    (fun i => by
      obtain ⟨y, hy⟩ : (S i).Nonempty := by
        cases i with
        | inl i => exact down_nonempty i.property
        | inr i => exact dir_nonempty i.property
      exact ⟨⟨y, fun h => avoid i (h ▸ hy)⟩, hy⟩)
    (fun y => by
      by_cases h : x.val ≤ y.val.val
      · obtain ⟨i, hi, hy⟩ := dir_cover h y.property
        exact ⟨Sum.inr ⟨i, hi⟩, hy⟩
      · have hx : x.val ≠ 0 := by
          intro e
          apply h
          rw [e]
          exact fun i => (y.val.property.1 i).1
        exact ⟨Sum.inl ⟨(), hx⟩, h⟩)
    (fun i j y hi hj => unique i j y.val hi hj)
  exact ENat.card_congr E

lemma dir_eq_anchor {x : X} {i : Ix} (h : Dir x.val i) (hz : x.val i = 0) :
    x.val = anchor i.1 := by
  rw [← h.2.1]
  funext j
  by_cases hj : j.1 < i.1
  · simp [cut, hj]
  · by_cases e : j = i
    · subst j
      simp [cut, hz]
    · simp [cut, hj, h.2.2.1 j (by omega) e]

lemma dir_at_anchor (n : ℕ) {i : Ix} (hi : i.1 = n) (hj : i.2 < arms n) :
    Dir (anchor n) i := by
  have hh : cut n (anchor n) = anchor n := by
    funext j
    by_cases h : j.1 < n
    · simp [cut, h]
    · simp [cut, h, anchor_zero n j (by omega)]
  exact ⟨hi ▸ hj, hi.symm ▸ hh, fun k hk _ => anchor_zero _ _ (by omega),
    by rw [anchor_zero _ _ (by omega)]; norm_num⟩

lemma anchor_dir_iff {n : ℕ} (hn : 0 < n) (i : Ix) :
    Dir (anchor n) i ↔ i = (plan n).1 ∨ i.1 = n ∧ i.2 < arms n := by
  constructor
  · intro h
    by_cases hi : 0 < anchor n i
    · exact Or.inl (last_unique ⟨hi, h.2.2.1⟩ (anchor_last n hn))
    · have e := dir_eq_anchor (x := ⟨anchor n, anchor_good n⟩) h
        (le_antisymm (le_of_not_gt hi) ((anchor_good n).1 i).1)
      have hp : 0 < i.1 := by
        by_contra! hh
        have h0 : i.1 = 0 := by omega
        exact anchor_ne_zero n hn (by simpa [h0, anchor] using e)
      have he := anchor_inj hn hp e
      exact Or.inr ⟨he.symm, he ▸ h.1⟩
  · rintro (rfl | ⟨hi, hj⟩)
    have h := anchor_last n hn
    refine ⟨(plan_valid n).1, ((anchor_good n).2 _ h.1).2.1, h.2, ?_⟩
    · rw [anchor_eq n hn, tip_same]
      exact (plan_valid n).2.2
    · exact dir_at_anchor n hi hj

lemma degree_anchor (n : ℕ) (hn : 0 < n) :
    degree (⟨anchor n, anchor_good n⟩ : X) = ((n + 2 : ℕ) : ℕ∞) := by
  classical
  let x : X := ⟨anchor n, anchor_good n⟩
  have hne := anchor_ne_zero n hn
  have ha : arms n = n := max_eq_right (by omega)
  let D := {i : Ix // Dir x.val i}
  let encodeDir : Unit ⊕ Fin n → D := Sum.elim
    (fun _ => ⟨(plan n).1, (anchor_dir_iff hn _).mpr (Or.inl rfl)⟩)
    (fun j => ⟨(n, j.val), dir_at_anchor n rfl (by simpa [ha] using j.property)⟩)
  have ht : Function.Bijective encodeDir := by
    constructor
    · intro u v e
      have ee : (encodeDir u).val = (encodeDir v).val := congrArg Subtype.val e
      rcases u with u | u <;> rcases v with v | v
      · cases u; cases v; rfl
      · have h := congrArg Prod.fst ee
        exact ((plan_lt n hn).ne h).elim
      · have h := congrArg Prod.fst ee
        exact ((plan_lt n hn).ne h.symm).elim
      · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd ee))
    · intro i
      rcases (anchor_dir_iff hn i.val).mp i.property with h | ⟨h, hj⟩
      · exact ⟨Sum.inl (), Subtype.ext h.symm⟩
      · exact ⟨Sum.inr ⟨i.val.2, by simpa [ha] using hj⟩, Subtype.ext (Prod.ext h.symm rfl)⟩
  let E : Labels x ≃ Unit ⊕ (Unit ⊕ Fin n) :=
    Equiv.sumCongr
      { toFun := Subtype.val
        invFun := fun u => ⟨u, hne⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (Equiv.ofBijective encodeDir ht).symm
  change degree x = _
  rw [degree_labels, ENat.card_congr E, ENat.card_eq_coe_fintype_card]
  simp [ha, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

lemma degree_other (x : X) (hx : ∀ n : ℕ, 0 < n → x.val ≠ anchor n) :
    degree x ≤ (2 : ℕ∞) := by
  classical
  have hu (i j : Ix) (hi : Dir x.val i) (hj : Dir x.val j) : i = j := by
    by_cases h : x.val = 0
    · rw [h] at hi hj
      have f (i : Ix) (hi : Dir 0 i) : i = (0, 0) := by
        have hz : i.1 = 0 := by
          by_contra hz
          exact (anchor_ne_zero i.1 (by omega)) (dir_eq_anchor (x := root) hi rfl).symm
        exact Prod.ext hz (by have := hi.1; simp [hz, arms] at this; omega)
      exact (f i hi).trans (f j hj).symm
    · have f (i : Ix) (hi : Dir x.val i) : Last x.val i := by
        refine ⟨lt_of_le_of_ne (x.property.1 i).1 ?_, hi.2.2.1⟩
        intro he
        have e := dir_eq_anchor hi he.symm
        by_cases h0 : i.1 = 0
        · exact h (by simpa [h0, anchor] using e)
        · exact hx _ (by omega) e
      exact last_unique (f i hi) (f j hj)
  rw [degree_labels]
  let f : Labels x → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hf : Function.Injective f := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · congr 1; exact Subsingleton.elim _ _
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (hu _ _ i.property j.property))
  simpa [ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective hf


def Branches : Set X := {x | ∃ n : ℕ, 0 < n ∧ x.val = anchor n}

noncomputable def edge (i : Ix) (hi : i.2 < arms i.1) (t : Icc (0 : ℝ) 1) : X :=
  ⟨tip anchor i t.val, tip_good (anchor_good _) (anchor_zero _) hi t.property⟩

lemma continuous_edge (i : Ix) (hi : i.2 < arms i.1) : Continuous (edge i hi) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simpa [tip_same] using (continuous_subtype_val : Continuous (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
  · simpa [tip_other anchor _ h] using
      (continuous_const : Continuous fun _ : Icc (0 : ℝ) 1 => anchor i.1 j)

lemma edge_closure (i : Ix) (hi : i.2 < arms i.1) (t : Icc (0 : ℝ) 1) :
    edge i hi t ∈ closure Branches := by
  apply mem_closure_iff.mpr
  intro U hU h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hU.preimage (continuous_edge i hi)) t h
  let l : ℝ := max 0 (t.val - ε)
  let r : ℝ := min 1 (t.val + ε)
  have hlr : l < r := by
    have hh := t.property
    change 0 ≤ t.val ∧ t.val ≤ 1 at hh
    exact max_lt (lt_min (by norm_num) (by linarith [hh.1]))
      (lt_min (by linarith [hh.2]) (by linarith))
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show l - Real.sqrt 2 < r - Real.sqrt 2 by linarith)
  have h₁ : l < height q := by unfold height; linarith
  have h₂ : height q < r := by unfold height; linarith
  have ht : height q ∈ Ioo 0 1 := ⟨(le_max_left ..).trans_lt h₁, h₂.trans_le (min_le_left ..)⟩
  let u : Icc (0 : ℝ) 1 := ⟨height q, ht.1.le, ht.2.le⟩
  have hu : u ∈ Metric.ball t ε := by
    change dist (height q) t.val < ε
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h₁, le_max_right (0 : ℝ) (t.val - ε)],
      by linarith [h₂, min_le_right (1 : ℝ) (t.val + ε)]⟩
  have hn : 0 < code i q := Nat.succ_pos _
  have hp := plan_task (show Task (code i q) (i, q) from ⟨rfl, hi, ht⟩)
  refine ⟨edge i hi u, hb hu, code i q, hn, ?_⟩
  rw [anchor_eq _ hn, hp]
  rfl

lemma root_closure : root ∈ closure Branches := by
  have h := edge_closure (0, 0) (by decide) ⟨0, by simp⟩
  convert h using 1
  apply Subtype.ext
  funext i
  by_cases hi : i = (0, 0)
  · subst i
    exact (tip_same anchor (0, 0) 0).symm
  · change 0 = tip anchor (0, 0) 0 i
    rw [tip_other anchor 0 hi, anchor]
    rfl

lemma cut_closure (x : X) (n : ℕ) :
    (⟨cut n x.val, good_cut x.property n⟩ : X) ∈ closure Branches := by
  induction n with
  | zero =>
    convert root_closure using 1
    apply Subtype.ext
    funext j
    simp [cut, root]
  | succ n ih =>
    by_cases h : ∃ j : ℕ, 0 < x.val (n, j)
    · obtain ⟨j, hj⟩ := h
      let i : Ix := (n, j)
      have hx := x.property.2 i hj
      let y : X := ⟨cut (n+1) x.val, good_cut x.property (n+1)⟩
      have hy : Last y.val i := by
        refine ⟨by simpa [y, cut, i] using hj, fun k hk hki => ?_⟩
        rcases eq_or_lt_of_le hk with he | he
        · have e := hx.2.2 k he.symm hki
          have hl : k.1 < n + 1 := by dsimp [i] at he; omega
          simp [y, cut, hl, e]
        · have hl : ¬ k.1 < n + 1 := by dsimp [i] at he; omega
          simp [y, cut, hl]
      have e : y = edge i hx.1 ⟨y.val i, y.property.1 i⟩ :=
        Subtype.ext (last_repr y.property hy)
      change y ∈ _
      rw [e]
      exact edge_closure _ _ _
    · have eq : cut (n + 1) x.val = cut n x.val := by
        funext i
        by_cases hi : i.1 = n
        · have hz : x.val i = 0 := by
            apply le_antisymm _ (x.property.1 i).1
            by_contra! hh
            exact h ⟨i.2, by simpa [← hi] using hh⟩
          simp [cut, hi, hz]
        · have he : (i.1 < n + 1) = (i.1 < n) := propext (by omega)
          simp [cut, he]
      convert ih using 1
      exact Subtype.ext eq

lemma dense_branches : Dense Branches := by
  intro x
  let f (n : ℕ) : X := ⟨cut n x.val, good_cut x.property n⟩
  apply isClosed_closure.mem_of_tendsto (f := f) (b := atTop) _ (Eventually.of_forall (cut_closure x))
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i.1] with n hn
  simp [f, cut, hn]

lemma separate {x : X} {i : Ix} (hi : Dir x.val i) {S : Set X}
    (hs : IsPreconnected S) (hx : x ∉ S) {u v : X} (hu : u ∈ S) (hv : v ∈ S)
    (hu' : u ∈ Up x i) (hv' : v ∉ Up x i) : False := by
  let T : Set X := Down x ∪ ⋃ j : {j : Ix // Dir x.val j ∧ j ≠ i}, Up x j.val
  have ho : IsOpen T := (open_down x).union (isOpen_iUnion fun j => open_up x j.val)
  have hd : Disjoint (Up x i) T := by
    refine disjoint_left.mpr fun y hy ht => ?_
    rcases ht with h | h
    · exact h (dir_up hi hy).1
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact j.property.2 (up_unique j.property.1 hi hj hy)
  have hst : S ⊆ Up x i ∪ T := by
    intro y hy
    by_cases h : x.val ≤ y.val
    · obtain ⟨j, hj, hj'⟩ := dir_cover h (fun e => hx (e ▸ hy))
      by_cases e : j = i
      · exact Or.inl (e ▸ hj')
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, hj, e⟩, hj'⟩))
    · exact Or.inr (Or.inl h)
  exact hv' (hs.subset_left_of_subset_union (open_up x i) ho hd hst ⟨u, hu, hu'⟩ hv)

abbrev Circle := ↥(Metric.sphere (0 : ℂ) 1)

lemma circle_puncture (p : Circle) : IsPreconnected ({p}ᶜ : Set Circle) := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let e := stereographic' 1 p
  have hr : e.target = univ := stereographic'_target p
  have hp : IsPreconnected e.target := hr.symm ▸ isPreconnected_univ
  have he := hp.image e.symm e.continuousOn_symm
  rw [← e.symm_source, e.symm.image_source_eq_target] at he
  exact (stereographic'_source (n := 1) p) ▸ he

lemma no_circle : ¬ ∃ f : Circle → X, Continuous f ∧ Function.Injective f := by
  rintro ⟨f, hf, inj⟩
  let p : Circle := ⟨1, by simp [Metric.mem_sphere, dist_eq_norm]⟩
  let q : Circle := ⟨-1, by simp [Metric.mem_sphere, dist_eq_norm]⟩
  have hpq : p ≠ q := by
    intro e
    have h : (1 : ℂ) = -1 := congrArg Subtype.val e
    norm_num at h
  have H (p q : Circle) (i : Ix) (h : (f q).val i < (f p).val i) : False := by
    obtain ⟨t, htq, htp⟩ := exists_between h
    have ht₀ := ((f q).property.1 i).1.trans_lt htq
    have ht₁ := htp.trans_le ((f p).property.1 i).2
    have hj := ((f p).property.2 i (ht₀.trans htp)).1
    let x := edge i hj ⟨t, ht₀.le, ht₁.le⟩
    have hxi : x.val i = t := tip_same anchor i t
    have hd : Dir x.val i := ⟨hj, (x.property.2 i (hxi.symm ▸ ht₀)).2.1,
      (last_tip i ht₀).2, hxi.symm ▸ ht₁⟩
    have hp : f p ∈ Up x i := by change x.val i < _; rw [hxi]; exact htp
    have hq : f q ∉ Up x i := by change ¬ x.val i < _; rw [hxi]; exact not_lt_of_ge htq.le
    have hp' : f p ≠ x := fun e => (lt_irrefl (x.val i)) (e ▸ hp)
    have hq' : f q ≠ x := by
      intro e
      exact (lt_irrefl t) (by simpa [e, hxi] using htq)
    by_cases hpre : ∃ r, f r = x
    · obtain ⟨r, hr⟩ := hpre
      have havoid : x ∉ f '' ({r}ᶜ : Set Circle) := by
        rintro ⟨s, hs, he⟩
        exact hs (inj (he.trans hr.symm))
      exact separate hd ((circle_puncture r).image f hf.continuousOn) havoid
        ⟨p, fun e => hp' (by rw [show p = r from e, hr]), rfl⟩
        ⟨q, fun e => hq' (by rw [show q = r from e, hr]), rfl⟩ hp hq
    · have hrank : 1 < Module.rank ℝ ℂ := by
        rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
        norm_num
      letI : ConnectedSpace Circle :=
        isConnected_iff_connectedSpace.mp (isConnected_sphere hrank _ (by norm_num))
      exact separate hd (isPreconnected_range hf) (fun h => hpre h)
        (mem_range_self _) (mem_range_self _) hp hq
  have hne : (f p).val ≠ (f q).val := fun e => hpq (inj (Subtype.ext e))
  have hn : ∃ i, (f p).val i ≠ (f q).val i := by
    by_contra! hh
    exact hne (funext hh)
  obtain ⟨i, hi⟩ := hn
  rcases lt_or_gt_of_ne hi with h | h
  · exact H q p i h
  · exact H p q i h

end D403318

open D403318

theorem OMA.solution : type_of% @OMA.S_mo_403318.main := by
  classical
  have hm : TopologicalSpace.MetrizableSpace X :=
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : X → V)).metrizableSpace
  refine ⟨X, inferInstance, ⟨compact_K _, inferInstance, connected_K _, local_K _, hm,
    no_circle⟩, ?_, ?_⟩
  · intro n hn
    have hp : 0 < n - 2 := by omega
    refine ⟨⟨anchor (n-2), anchor_good (n-2)⟩, ?_, ?_⟩
    · change degree (⟨anchor (n-2), anchor_good (n-2)⟩ : X) = _
      rw [degree_anchor _ hp, Nat.sub_add_cancel (by omega)]
    · intro x hx
      by_cases h : ∃ m : ℕ, 0 < m ∧ x.val = anchor m
      · obtain ⟨m, hm, he⟩ := h
        have hxe : x = (⟨anchor m, anchor_good m⟩ : X) := Subtype.ext he
        rw [hxe, degree_anchor _ hm] at hx
        have e : m + 2 = n := by exact_mod_cast hx
        exact Subtype.ext (by rw [he, show m = n - 2 by omega])
      · push_neg at h
        have hh := degree_other x h
        rw [hx] at hh
        have hnn : n ≤ 2 := ENat.coe_le_coe.mp hh
        omega
  · apply dense_branches.mono
    rintro x ⟨n, hn, h⟩
    have e : x = (⟨anchor n, anchor_good n⟩ : X) := Subtype.ext h
    exact ⟨n + 2, by omega, e.symm ▸ degree_anchor n hn⟩
