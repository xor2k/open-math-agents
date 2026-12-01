import OMAStatements.S_mo_191347

/-!
# Proof of the centralizer-center characterization in symmetric and alternating groups

We characterize when the center of the centralizer of a permutation `x` equals
`Subgroup.zpowers x`, both in the symmetric group `Equiv.Perm (Fin n)` and for
prime-order elements in `alternatingGroup (Fin n)`.

In the symmetric group, central elements preserve every cycle iff there are not
two fixed points, and act by a uniform cycle-power iff distinct nontrivial cycle
lengths are pairwise coprime (via the Chinese remainder theorem). For prime-order
elements in `alternatingGroup (Fin n)`, parity constraints determine the two
additional exceptions when two cycles have at most one fixed point or one odd-prime
cycle has three fixed points.
-/

namespace OMA.Proof_mo_191347

open scoped BigOperators

/-! ### Block 1: General centralizerCenter characterization -/

private lemma mem_centralizerCenter_iff {G : Type} [Group G] {x g : G} :
    g ∈ OMA.S_mo_191347.centralizerCenter x ↔
      Commute g x ∧ ∀ h : G, Commute h x → Commute h g := by
  rw [OMA.S_mo_191347.centralizerCenter, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨y, hyC⟩, hyZ, rfl⟩
    rw [Subgroup.mem_centralizer_iff] at hyC
    have hyx : Commute y x := (hyC x rfl).symm
    refine ⟨hyx, fun h hh => ?_⟩
    have hhC : h ∈ Subgroup.centralizer ({x} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hh.symm.eq
    rw [Subgroup.mem_center_iff] at hyZ
    exact congrArg Subtype.val (hyZ ⟨h, hhC⟩)
  · rintro ⟨hgx, hcomm⟩
    have hgC : g ∈ Subgroup.centralizer ({x} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hgx.symm.eq
    refine ⟨⟨g, hgC⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨h, hhC⟩
    ext
    rw [Subgroup.mem_centralizer_iff] at hhC
    exact (hcomm h (hhC x rfl).symm).eq

private lemma zpowers_le_centralizerCenter {G : Type} [Group G] (x : G) :
    Subgroup.zpowers x ≤ OMA.S_mo_191347.centralizerCenter x := by
  intro g hg
  rw [Subgroup.mem_zpowers_iff] at hg
  rcases hg with ⟨k, rfl⟩
  rw [mem_centralizerCenter_iff]
  exact ⟨Commute.zpow_self x k, fun h hh => hh.zpow_right k⟩

private lemma centralizerCenter_eq_zpowers_iff {G : Type} [Group G] (x : G) :
    OMA.S_mo_191347.centralizerCenter x = Subgroup.zpowers x ↔
      ∀ g : G, Commute g x → (∀ h : G, Commute h x → Commute h g) → g ∈ Subgroup.zpowers x := by
  constructor
  · intro hEq g hgx hcomm
    rw [← hEq, mem_centralizerCenter_iff]
    exact ⟨hgx, hcomm⟩
  · intro hsub
    refine le_antisymm ?_ (zpowers_le_centralizerCenter x)
    intro g hg
    rw [mem_centralizerCenter_iff] at hg
    exact hsub g hg.1 hg.2

/-! ### Block 2: Basic Equiv.Perm (Fin n) helpers -/

private def fixedSet {n : ℕ} (x : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun a => x a = a)

private lemma mem_fixedSet_iff {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n} :
    a ∈ fixedSet x ↔ x a = a := by
  simp [fixedSet]

private lemma mem_fixedSet_iff_notMem_support {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n} :
    a ∈ fixedSet x ↔ a ∉ x.support := by
  simp [fixedSet, Equiv.Perm.mem_support]

private lemma card_fixedSet {n : ℕ} (x : Equiv.Perm (Fin n)) :
    (fixedSet x).card = OMA.S_mo_191347.fixedCount x := by
  have h : fixedSet x = x.supportᶜ := by
    ext a
    simp [mem_fixedSet_iff_notMem_support]
  rw [h, Finset.card_compl, Fintype.card_fin, OMA.S_mo_191347.fixedCount]

private lemma commute_apply {n : ℕ} {h x : Equiv.Perm (Fin n)} (hcomm : Commute h x) (u : Fin n) :
    h (x u) = x (h u) :=
  Equiv.Perm.ext_iff.mp hcomm.eq u

private lemma commute_pow_apply {n : ℕ} {h x : Equiv.Perm (Fin n)} (hcomm : Commute h x)
    (k : ℕ) (u : Fin n) : h ((x ^ k) u) = (x ^ k) (h u) :=
  Equiv.Perm.ext_iff.mp (hcomm.pow_right k).eq u

private lemma commute_zpow_apply {n : ℕ} {h x : Equiv.Perm (Fin n)} (hcomm : Commute h x)
    (k : ℤ) (u : Fin n) : h ((x ^ k) u) = (x ^ k) (h u) :=
  Equiv.Perm.ext_iff.mp (hcomm.zpow_right k).eq u

private lemma commute_mem_support {n : ℕ} {h x : Equiv.Perm (Fin n)} (hcomm : Commute h x) (u : Fin n) :
    h u ∈ x.support ↔ u ∈ x.support := by
  simp only [Equiv.Perm.mem_support, ne_eq, ← commute_apply hcomm u]
  exact h.injective.eq_iff.not

private lemma commute_mem_fixedSet {n : ℕ} {h x : Equiv.Perm (Fin n)} (hcomm : Commute h x) (u : Fin n) :
    h u ∈ fixedSet x ↔ u ∈ fixedSet x := by
  simp only [mem_fixedSet_iff_notMem_support, commute_mem_support hcomm u]

private lemma sameCycle_pow {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n) (k : ℕ) :
    x.SameCycle a ((x ^ k) a) := by
  induction k with
  | zero => simp [Equiv.Perm.SameCycle.rfl]
  | succ k ih =>
    have hstep : x.SameCycle ((x ^ k) a) (x ((x ^ k) a)) := ⟨1, by simp⟩
    simpa [pow_succ'] using ih.trans hstep

private lemma commute_sameCycle {n : ℕ} {h x : Equiv.Perm (Fin n)} (hcomm : Commute h x)
    (u v : Fin n) : x.SameCycle (h u) (h v) ↔ x.SameCycle u v := by
  constructor
  · intro hsc
    rcases hsc.exists_pow_eq with ⟨i, _, _, hi⟩
    have hi' : (x ^ i) u = v := by
      apply h.injective
      rw [commute_pow_apply hcomm i u]
      exact hi
    rw [← hi']
    exact sameCycle_pow x u i
  · intro hsc
    rcases hsc.exists_pow_eq with ⟨i, _, _, hi⟩
    have hi' : (x ^ i) (h u) = h v := by
      rw [← commute_pow_apply hcomm i u, hi]
    rw [← hi']
    exact sameCycle_pow x (h u) i

private lemma commute_card_support_cycleOf {n : ℕ} {h x : Equiv.Perm (Fin n)} (hcomm : Commute h x)
    (u : Fin n) : (x.cycleOf (h u)).support.card = (x.cycleOf u).support.card := by
  symm
  refine Finset.card_bij (fun v _ => h v) ?_ ?_ ?_
  · intro v hv
    rw [Equiv.Perm.mem_support_cycleOf_iff] at hv ⊢
    exact ⟨(commute_sameCycle hcomm u v).mpr hv.1, (commute_mem_support hcomm u).mpr hv.2⟩
  · intro v₁ _ v₂ _ heq
    exact h.injective heq
  · intro w hw
    rw [Equiv.Perm.mem_support_cycleOf_iff] at hw
    refine ⟨h⁻¹ w, ?_, by simp⟩
    rw [Equiv.Perm.mem_support_cycleOf_iff]
    have h1 : x.SameCycle (h u) (h (h⁻¹ w)) := by simpa using hw.1
    exact ⟨(commute_sameCycle hcomm u (h⁻¹ w)).mp h1, (commute_mem_support hcomm u).mp hw.2⟩

private lemma commute_of_support_subset_fixedSet {n : ℕ} {h x : Equiv.Perm (Fin n)}
    (hsub : ∀ u, u ∈ x.support → h u = u) : Commute h x := by
  ext u
  by_cases hu : u ∈ x.support
  · have hxu : x u ∈ x.support := by
      rw [Equiv.Perm.mem_support] at hu ⊢
      intro heq
      exact hu (x.injective heq)
    simp [hsub u hu, hsub (x u) hxu]
  · have hxu : x u = u := by
      simpa [Equiv.Perm.mem_support] using hu
    have hhu : h u ∉ x.support := by
      intro hmem
      have heq := hsub (h u) hmem
      have : u = h u := h.injective (heq.symm)
      rw [← this] at hmem
      exact hu hmem
    have hxhu : x (h u) = h u := by
      simpa [Equiv.Perm.mem_support] using hhu
    simp [hxu, hxhu]

private lemma swap_commute_of_mem_fixedSet {n : ℕ} {x : Equiv.Perm (Fin n)} {u v : Fin n}
    (hu : x u = u) (hv : x v = v) : Commute (Equiv.swap u v) x := by
  refine commute_of_support_subset_fixedSet fun a ha => ?_
  rw [Equiv.Perm.mem_support] at ha
  have hau : a ≠ u := fun h => ha (by simpa [h] using hu)
  have hav : a ≠ v := fun h => ha (by simpa [h] using hv)
  exact Equiv.swap_apply_of_ne_of_ne hau hav

private lemma cycleOf_commute {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n) :
    Commute (x.cycleOf a) x := by
  ext u
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.cycleOf_apply]
  have hsc : x.SameCycle a (x u) ↔ x.SameCycle a u := by
    constructor
    · intro h
      exact h.trans ⟨-1, by simp⟩
    · intro h
      exact h.trans ⟨1, by simp⟩
  by_cases hu : x.SameCycle a u
  · have hxu : x.SameCycle a (x u) := hsc.mpr hu
    simp [hu, hxu]
  · have hxu : ¬ x.SameCycle a (x u) := fun h => hu (hsc.mp h)
    simp [hu, hxu]

private lemma isCycle_cycleOf_of_mem_support {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n}
    (ha : a ∈ x.support) : (x.cycleOf a).IsCycle :=
  (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (x.cycleOf_mem_cycleFactorsFinset_iff.mpr ha)).1

private lemma zpow_apply_eq_self_of_apply_eq_self {n : ℕ} {c : Equiv.Perm (Fin n)} {b : Fin n}
    (hb : c b = b) (k : ℤ) : (c ^ k) b = b := by
  have hnat : ∀ m : ℕ, (c ^ m) b = b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ', hb, ih]
  have hinv : c⁻¹ b = b := c.injective (by simpa using hb.symm)
  have hnat_inv : ∀ m : ℕ, (c⁻¹ ^ m) b = b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hinv]
  cases k with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact hnat_inv (m + 1)

private lemma cycle_zpow_apply_eq_self_iff {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle)
    {a : Fin n} (ha : a ∈ c.support) (k : ℤ) :
    (c ^ k) a = a ↔ (c.support.card : ℤ) ∣ k := by
  constructor
  · intro hk
    have hpow_one : c ^ k = 1 := by
      refine Equiv.Perm.ext fun b => ?_
      by_cases hb : b ∈ c.support
      · rw [Equiv.Perm.mem_support] at ha hb
        have hsc : c.SameCycle a b := hc.sameCycle ha hb
        rcases hsc.exists_pow_eq with ⟨i, _, _, rfl⟩
        have hcomm : Commute (c ^ k) (c ^ i) := ((Commute.refl c).pow_right i).zpow_left k
        calc
          (c ^ k) ((c ^ i) a) = (c ^ i) ((c ^ k) a) := Equiv.Perm.ext_iff.mp hcomm.eq a
          _ = (c ^ i) a := by rw [hk]
          _ = (1 : Equiv.Perm (Fin n)) ((c ^ i) a) := rfl
      · have hcb : c b = b := by simpa [Equiv.Perm.mem_support] using hb
        simpa using zpow_apply_eq_self_of_apply_eq_self hcb k
    rw [← hc.orderOf, orderOf_dvd_iff_zpow_eq_one]
    exact hpow_one
  · intro hdvd
    rw [← hc.orderOf, orderOf_dvd_iff_zpow_eq_one] at hdvd
    simp [hdvd]

private lemma pow_apply_eq_of_modEq {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n}
    (ha : a ∈ x.support) {k₁ k₂ : ℕ} (hmod : k₁ ≡ k₂ [MOD (x.cycleOf a).support.card]) :
    (x ^ k₁) a = (x ^ k₂) a := by
  have hc : (x.cycleOf a).IsCycle := isCycle_cycleOf_of_mem_support ha
  rw [← Equiv.Perm.cycleOf_pow_apply_self x a k₁, ← Equiv.Perm.cycleOf_pow_apply_self x a k₂]
  have h1 : (x.cycleOf a) ^ k₁ = (x.cycleOf a) ^ (k₁ % (x.cycleOf a).support.card) := by
    rw [← hc.orderOf, pow_mod_orderOf]
  have h2 : (x.cycleOf a) ^ k₂ = (x.cycleOf a) ^ (k₂ % (x.cycleOf a).support.card) := by
    rw [← hc.orderOf, pow_mod_orderOf]
  rw [h1, h2, hmod]

private lemma sameCycle_of_commute_cycleOf {n : ℕ} {g x : Equiv.Perm (Fin n)} (hgx : Commute g x)
    {a : Fin n} (ha : a ∈ x.support) (hgc : Commute g (x.cycleOf a)) :
    x.SameCycle a (g a) := by
  have hga_sup : g a ∈ x.support := (commute_mem_support hgx a).mpr ha
  rw [Equiv.Perm.mem_support] at ha hga_sup
  have hstep : (x.cycleOf a) (g a) = x (g a) := by
    calc
      (x.cycleOf a) (g a) = g ((x.cycleOf a) a) := (commute_apply hgc a).symm
      _ = g (x a) := by rw [Equiv.Perm.SameCycle.cycleOf_apply Equiv.Perm.SameCycle.rfl]
      _ = x (g a) := commute_apply hgx a
  have hmem : g a ∈ (x.cycleOf a).support := by
    rw [Equiv.Perm.mem_support, hstep]
    exact hga_sup
  exact (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1

private lemma exists_nat_pow_on_cycle {n : ℕ} {g x : Equiv.Perm (Fin n)} (hgx : Commute g x)
    {a : Fin n} (hsc : x.SameCycle a (g a)) :
    ∃ k : ℕ, ∀ b, x.SameCycle a b → g b = (x ^ k) b := by
  rcases hsc.exists_pow_eq with ⟨k, _, _, hk⟩
  refine ⟨k, fun b hb => ?_⟩
  rcases hb.exists_pow_eq with ⟨r, _, _, rfl⟩
  calc
    g ((x ^ r) a) = (x ^ r) (g a) := commute_pow_apply hgx r a
    _ = (x ^ r) ((x ^ k) a) := by rw [hk]
    _ = (x ^ k) ((x ^ r) a) := by
      have hcomm : Commute (x ^ r) (x ^ k) := (Commute.refl x).pow_pow r k
      exact Equiv.Perm.ext_iff.mp hcomm.eq a

private lemma pow_apply_inj_lt_card {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n}
    (ha : a ∈ x.support) {i j : ℕ}
    (hi : i < (x.cycleOf a).support.card) (hj : j < (x.cycleOf a).support.card)
    (heq : (x ^ i) a = (x ^ j) a) : i = j := by
  have hc := isCycle_cycleOf_of_mem_support ha
  have ha_cyc : a ∈ (x.cycleOf a).support := by
    rw [Equiv.Perm.mem_support_cycleOf_iff]
    exact ⟨Equiv.Perm.SameCycle.rfl, ha⟩
  rw [← Equiv.Perm.cycleOf_pow_apply_self x a i, ← Equiv.Perm.cycleOf_pow_apply_self x a j] at heq
  have hzpow : ((x.cycleOf a) ^ (-(j : ℤ) + (i : ℤ))) a = a := by
    rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Equiv.Perm.coe_mul, Function.comp_apply, heq]
    change (((x.cycleOf a ^ j)⁻¹ * (x.cycleOf a ^ j)) a) = a
    rw [inv_mul_cancel, Equiv.Perm.one_apply]
  rw [cycle_zpow_apply_eq_self_iff hc ha_cyc] at hzpow
  obtain ⟨q, hq⟩ := hzpow
  have h1 : -((x.cycleOf a).support.card : ℤ) < -(j : ℤ) + (i : ℤ) := by omega
  have h2 : -(j : ℤ) + (i : ℤ) < (x.cycleOf a).support.card := by omega
  have hq0 : q = 0 := by nlinarith
  subst hq0
  simp at hq
  omega

private lemma mem_support_cycleOf_iff_exists_lt {n : ℕ} {x : Equiv.Perm (Fin n)} {a u : Fin n}
    (ha : a ∈ x.support) :
    u ∈ (x.cycleOf a).support ↔ ∃ i < (x.cycleOf a).support.card, (x ^ i) a = u := by
  constructor
  · intro hu
    rw [Equiv.Perm.mem_support_cycleOf_iff] at hu
    rcases hu.1.exists_pow_eq with ⟨k, _, _, hk⟩
    have hc := isCycle_cycleOf_of_mem_support ha
    have hLpos : 0 < (x.cycleOf a).support.card := by
      have := hc.two_le_card_support
      omega
    refine ⟨k % (x.cycleOf a).support.card, Nat.mod_lt k hLpos, ?_⟩
    rw [← hk]
    exact pow_apply_eq_of_modEq ha (Nat.mod_modEq k _)
  · rintro ⟨i, _, rfl⟩
    rw [Equiv.Perm.mem_support_cycleOf_iff]
    exact ⟨sameCycle_pow x a i, ha⟩

/-! ### Block 3: Cycle-swapper cycleSwap -/

private noncomputable def swapList {n : ℕ} (x : Equiv.Perm (Fin n)) (a b : Fin n) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  ((List.range k).map (fun i => Equiv.swap ((x ^ i) a) ((x ^ i) b))).prod

private lemma swapList_succ {n : ℕ} (x : Equiv.Perm (Fin n)) (a b : Fin n) (k : ℕ) :
    swapList x a b (k + 1) = swapList x a b k * Equiv.swap ((x ^ k) a) ((x ^ k) b) := by
  simp [swapList, List.range_succ]

private lemma pow_ne_of_not_sameCycle {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hdisj : ¬ x.SameCycle a b) (i j : ℕ) : (x ^ i) a ≠ (x ^ j) b := by
  intro heq
  apply hdisj
  have h1 := sameCycle_pow x a i
  have h2 := sameCycle_pow x b j
  rw [heq] at h1
  exact h1.trans h2.symm

private lemma swapList_sign {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hdisj : ¬ x.SameCycle a b) (k : ℕ) :
    Equiv.Perm.sign (swapList x a b k) = (-1 : ℤˣ) ^ k := by
  induction k with
  | zero => simp [swapList]
  | succ k ih =>
    rw [swapList_succ, map_mul, ih, Equiv.Perm.sign_swap (pow_ne_of_not_sameCycle hdisj k k),
      pow_succ]

private lemma swapList_apply_other {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} (k : ℕ)
    (u : Fin n) (hu1 : ∀ i < k, u ≠ (x ^ i) a) (hu2 : ∀ i < k, u ≠ (x ^ i) b) :
    swapList x a b k u = u := by
  induction k with
  | zero => simp [swapList]
  | succ k ih =>
    rw [swapList_succ, Equiv.Perm.coe_mul, Function.comp_apply]
    have h1 : u ≠ (x ^ k) a := hu1 k (Nat.lt_succ_self k)
    have h2 : u ≠ (x ^ k) b := hu2 k (Nat.lt_succ_self k)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ih (fun i hi => hu1 i (Nat.lt_succ_of_lt hi)) (fun i hi => hu2 i (Nat.lt_succ_of_lt hi))

private lemma swapList_apply_left {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} {L : ℕ}
    (ha : a ∈ x.support) (hb : b ∈ x.support) (hdisj : ¬ x.SameCycle a b)
    (hLa : (x.cycleOf a).support.card = L) (hLb : (x.cycleOf b).support.card = L)
    {k : ℕ} (hk : k ≤ L) {i : ℕ} (hi : i < k) :
    swapList x a b k ((x ^ i) a) = (x ^ i) b := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [swapList_succ, Equiv.Perm.coe_mul, Function.comp_apply]
    have hka : k < (x.cycleOf a).support.card := by omega
    have hkb : k < (x.cycleOf b).support.card := by omega
    by_cases hik : i = k
    · rw [hik, Equiv.swap_apply_left]
      refine swapList_apply_other k ((x ^ k) b) ?_ ?_
      · intro j hj
        exact (pow_ne_of_not_sameCycle hdisj j k).symm
      · intro j hj heq
        have hj_lt : j < (x.cycleOf b).support.card := by omega
        have hij := pow_apply_inj_lt_card hb hkb hj_lt heq
        omega
    · have hik_lt : i < k := by omega
      have hne1 : (x ^ i) a ≠ (x ^ k) a := by
        intro heq
        have hi_lt : i < (x.cycleOf a).support.card := by omega
        exact hik (pow_apply_inj_lt_card ha hi_lt hka heq)
      have hne2 : (x ^ i) a ≠ (x ^ k) b := pow_ne_of_not_sameCycle hdisj i k
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (Nat.le_of_lt hk) hik_lt

private lemma swapList_apply_right {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} {L : ℕ}
    (ha : a ∈ x.support) (hb : b ∈ x.support) (hdisj : ¬ x.SameCycle a b)
    (hLa : (x.cycleOf a).support.card = L) (hLb : (x.cycleOf b).support.card = L)
    {k : ℕ} (hk : k ≤ L) {i : ℕ} (hi : i < k) :
    swapList x a b k ((x ^ i) b) = (x ^ i) a := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [swapList_succ, Equiv.Perm.coe_mul, Function.comp_apply]
    have hka : k < (x.cycleOf a).support.card := by omega
    have hkb : k < (x.cycleOf b).support.card := by omega
    by_cases hik : i = k
    · rw [hik, Equiv.swap_apply_right]
      refine swapList_apply_other k ((x ^ k) a) ?_ ?_
      · intro j hj heq
        have hj_lt : j < (x.cycleOf a).support.card := by omega
        have hij := pow_apply_inj_lt_card ha hka hj_lt heq
        omega
      · intro j hj
        exact pow_ne_of_not_sameCycle hdisj k j
    · have hik_lt : i < k := by omega
      have hne1 : (x ^ i) b ≠ (x ^ k) a := (pow_ne_of_not_sameCycle hdisj k i).symm
      have hne2 : (x ^ i) b ≠ (x ^ k) b := by
        intro heq
        have hi_lt : i < (x.cycleOf b).support.card := by omega
        exact hik (pow_apply_inj_lt_card hb hi_lt hkb heq)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (Nat.le_of_lt hk) hik_lt

private noncomputable def cycleSwap {n : ℕ} (x : Equiv.Perm (Fin n)) (a b : Fin n) (L : ℕ) :
    Equiv.Perm (Fin n) :=
  swapList x a b L

private lemma cycleSwap_sign {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} (L : ℕ)
    (hdisj : ¬ x.SameCycle a b) :
    Equiv.Perm.sign (cycleSwap x a b L) = (-1 : ℤˣ) ^ L :=
  swapList_sign hdisj L

private lemma cycleSwap_apply_left {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} {L : ℕ}
    (ha : a ∈ x.support) (hb : b ∈ x.support) (hdisj : ¬ x.SameCycle a b)
    (hLa : (x.cycleOf a).support.card = L) (hLb : (x.cycleOf b).support.card = L)
    {i : ℕ} (hi : i < L) :
    cycleSwap x a b L ((x ^ i) a) = (x ^ i) b :=
  swapList_apply_left ha hb hdisj hLa hLb le_rfl hi

private lemma cycleSwap_apply_right {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} {L : ℕ}
    (ha : a ∈ x.support) (hb : b ∈ x.support) (hdisj : ¬ x.SameCycle a b)
    (hLa : (x.cycleOf a).support.card = L) (hLb : (x.cycleOf b).support.card = L)
    {i : ℕ} (hi : i < L) :
    cycleSwap x a b L ((x ^ i) b) = (x ^ i) a :=
  swapList_apply_right ha hb hdisj hLa hLb le_rfl hi

private lemma cycleSwap_apply_other {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} (L : ℕ)
    {u : Fin n} (hu1 : ¬ x.SameCycle a u) (hu2 : ¬ x.SameCycle b u) :
    cycleSwap x a b L u = u := by
  refine swapList_apply_other L u ?_ ?_
  · intro i _ heq
    apply hu1
    rw [heq]
    exact sameCycle_pow x a i
  · intro i _ heq
    apply hu2
    rw [heq]
    exact sameCycle_pow x b i

private lemma cycleSwap_commute {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} {L : ℕ}
    (ha : a ∈ x.support) (hb : b ∈ x.support) (hdisj : ¬ x.SameCycle a b)
    (hLa : (x.cycleOf a).support.card = L) (hLb : (x.cycleOf b).support.card = L) :
    Commute (cycleSwap x a b L) x := by
  refine Equiv.Perm.ext fun u => ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have hmod_a : (x ^ L) a = a := by
    have h0 := pow_apply_eq_of_modEq (k₁ := L) (k₂ := 0) ha (Nat.modEq_zero_iff_dvd.mpr (dvd_of_eq hLa))
    simpa only [pow_zero, Equiv.Perm.one_apply] using h0
  have hmod_b : (x ^ L) b = b := by
    have h0 := pow_apply_eq_of_modEq (k₁ := L) (k₂ := 0) hb (Nat.modEq_zero_iff_dvd.mpr (dvd_of_eq hLb))
    simpa only [pow_zero, Equiv.Perm.one_apply] using h0
  by_cases hua : x.SameCycle a u
  · have hu_sup : u ∈ (x.cycleOf a).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨hua, ha⟩
    rw [mem_support_cycleOf_iff_exists_lt ha, hLa] at hu_sup
    rcases hu_sup with ⟨i, hi, rfl⟩
    rw [cycleSwap_apply_left ha hb hdisj hLa hLb hi]
    have hstep1 : x ((x ^ i) a) = (x ^ (i + 1)) a := by simp [pow_succ']
    have hstep2 : x ((x ^ i) b) = (x ^ (i + 1)) b := by simp [pow_succ']
    rw [hstep1, hstep2]
    by_cases hi1 : i + 1 < L
    · rw [cycleSwap_apply_left ha hb hdisj hLa hLb hi1]
    · have heqL : i + 1 = L := by omega
      rw [heqL, hmod_a, hmod_b]
      have h0 : 0 < L := by omega
      have hsw := cycleSwap_apply_left ha hb hdisj hLa hLb h0
      simp only [pow_zero, Equiv.Perm.one_apply] at hsw
      exact hsw
  · by_cases hub : x.SameCycle b u
    · have hu_sup : u ∈ (x.cycleOf b).support :=
        Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨hub, hb⟩
      rw [mem_support_cycleOf_iff_exists_lt hb, hLb] at hu_sup
      rcases hu_sup with ⟨i, hi, rfl⟩
      rw [cycleSwap_apply_right ha hb hdisj hLa hLb hi]
      have hstep1 : x ((x ^ i) b) = (x ^ (i + 1)) b := by simp [pow_succ']
      have hstep2 : x ((x ^ i) a) = (x ^ (i + 1)) a := by simp [pow_succ']
      rw [hstep1, hstep2]
      by_cases hi1 : i + 1 < L
      · rw [cycleSwap_apply_right ha hb hdisj hLa hLb hi1]
      · have heqL : i + 1 = L := by omega
        rw [heqL, hmod_a, hmod_b]
        have h0 : 0 < L := by omega
        have hsw := cycleSwap_apply_right ha hb hdisj hLa hLb h0
        simp only [pow_zero, Equiv.Perm.one_apply] at hsw
        exact hsw
    · have hxua : ¬ x.SameCycle a (x u) := fun h => hua (h.trans ⟨-1, by simp⟩)
      have hxub : ¬ x.SameCycle b (x u) := fun h => hub (h.trans ⟨-1, by simp⟩)
      rw [cycleSwap_apply_other L hua hub, cycleSwap_apply_other L hxua hxub]

private lemma cycleSwap_apply_self_left {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n} {L : ℕ}
    (ha : a ∈ x.support) (hb : b ∈ x.support) (hdisj : ¬ x.SameCycle a b)
    (hLa : (x.cycleOf a).support.card = L) (hLb : (x.cycleOf b).support.card = L)
    (hLpos : 0 < L) :
    cycleSwap x a b L a = b := by
  simpa using cycleSwap_apply_left ha hb hdisj hLa hLb hLpos

/-! ### Block 4: Disjoint Finset product helper & CRT -/

private lemma noncommProd_apply_of_notMem {n : ℕ} (S : Finset (Equiv.Perm (Fin n)))
    (hcomm : (S : Set (Equiv.Perm (Fin n))).Pairwise Commute)
    {u : Fin n} (hu : ∀ c ∈ S, u ∉ c.support) :
    S.noncommProd id hcomm u = u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    rfl
  | @insert c S hc ih =>
    rw [Finset.noncommProd_insert_of_notMem S c id _ hc, Equiv.Perm.coe_mul, Function.comp_apply]
    have hcomm_sub : (S : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
      hcomm.mono (Finset.subset_insert c S)
    have hS : S.noncommProd id hcomm_sub u = u :=
      ih hcomm_sub fun d hd => hu d (Finset.mem_insert_of_mem hd)
    have hc_not : u ∉ c.support := hu c (Finset.mem_insert_self c S)
    rw [Equiv.Perm.mem_support, not_not] at hc_not
    rw [hS]
    exact hc_not

private lemma noncommProd_apply_of_mem {n : ℕ} (S : Finset (Equiv.Perm (Fin n)))
    (hdisj : (S : Set (Equiv.Perm (Fin n))).Pairwise Equiv.Perm.Disjoint)
    (hcomm : (S : Set (Equiv.Perm (Fin n))).Pairwise Commute)
    {c : Equiv.Perm (Fin n)} (hc : c ∈ S) {u : Fin n} (hu : u ∈ c.support) :
    S.noncommProd id hcomm u = c u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hc
  | @insert d S hd ih =>
    rw [Finset.noncommProd_insert_of_notMem S d id _ hd, Equiv.Perm.coe_mul, Function.comp_apply]
    have hcomm_sub : (S : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
      hcomm.mono (Finset.subset_insert d S)
    have hdisj_sub : (S : Set (Equiv.Perm (Fin n))).Pairwise Equiv.Perm.Disjoint :=
      hdisj.mono (Finset.subset_insert d S)
    by_cases hcd : c = d
    · subst hcd
      have hu_other : ∀ e ∈ S, u ∉ e.support := by
        intro e he hue
        have hde : c ≠ e := fun h => hd (h ▸ he)
        have hd_disj : c.Disjoint e := hdisj (Finset.mem_insert_self c S) (Finset.mem_insert_of_mem he) hde
        rcases hd_disj u with hdu | heu
        · rw [← Equiv.Perm.notMem_support] at hdu; exact hdu hu
        · rw [← Equiv.Perm.notMem_support] at heu; exact heu hue
      rw [noncommProd_apply_of_notMem S hcomm_sub hu_other]
      rfl
    · have hcS : c ∈ S := (Finset.mem_insert.mp hc).resolve_left hcd
      have hS : S.noncommProd id hcomm_sub u = c u := ih hdisj_sub hcomm_sub hcS
      rw [hS]
      have hd_disj : d.Disjoint c :=
        (hdisj (Finset.mem_insert_of_mem hcS) (Finset.mem_insert_self d S) hcd).symm
      have hcu : c u ≠ u := Equiv.Perm.mem_support.mp hu
      have hcu_sup : c u ∈ c.support := by
        rw [Equiv.Perm.mem_support]
        intro heq
        exact hcu (c.injective heq)
      rcases hd_disj (c u) with h1 | h2
      · exact h1
      · exfalso; exact Equiv.Perm.mem_support.mp hcu_sup h2

private lemma finset_chinese_remainder (S : Finset ℕ) (hcop : (S : Set ℕ).Pairwise Nat.Coprime)
    (r : ℕ → ℕ) : ∃ K : ℕ, ∀ L ∈ S, K ≡ r L [MOD L] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun L hL => by simp at hL⟩
  | @insert L₀ S hL₀ ih =>
    have hcop_sub : (S : Set ℕ).Pairwise Nat.Coprime := hcop.mono (Finset.subset_insert L₀ S)
    rcases ih hcop_sub with ⟨K₁, hK₁⟩
    have hcop_prod : Nat.Coprime (∏ L ∈ S, L) L₀ := by
      refine Nat.Coprime.prod_left fun L hL => ?_
      have hne : L ≠ L₀ := fun h => hL₀ (h ▸ hL)
      exact hcop (Finset.mem_insert_of_mem hL) (Finset.mem_insert_self L₀ S) hne
    obtain ⟨K, hmod1, hmod0⟩ := Nat.chineseRemainder hcop_prod K₁ (r L₀)
    refine ⟨K, fun L hL => ?_⟩
    rcases Finset.mem_insert.mp hL with rfl | hLS
    · exact hmod0
    · have hdvd : L ∣ ∏ L' ∈ S, L' := Finset.dvd_prod_of_mem _ hLS
      exact (hmod1.of_dvd hdvd).trans (hK₁ L hLS)

private lemma mem_support_of_mem_cycleFactorsFinset {n : ℕ} {x c : Equiv.Perm (Fin n)}
    (hc : c ∈ x.cycleFactorsFinset) {u : Fin n} (hu : u ∈ c.support) :
    u ∈ x.support := by
  have hc_prop := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  rw [Equiv.Perm.mem_support, ← hc_prop.2 u hu]
  exact Equiv.Perm.mem_support.mp hu

private lemma eq_cycleOf_of_mem_cycleFactorsFinset {n : ℕ} {x c : Equiv.Perm (Fin n)}
    (hc : c ∈ x.cycleFactorsFinset) {u : Fin n} (hu : u ∈ c.support) :
    c = x.cycleOf u := by
  have hux : u ∈ x.support := mem_support_of_mem_cycleFactorsFinset hc hu
  have huc : x.cycleOf u ∈ x.cycleFactorsFinset := x.cycleOf_mem_cycleFactorsFinset_iff.mpr hux
  by_contra hne
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x hc huc hne
  rcases hdisj u with h1 | h2
  · rw [← Equiv.Perm.notMem_support] at h1; exact h1 hu
  · have hu' : u ∈ (x.cycleOf u).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hux⟩
    rw [← Equiv.Perm.notMem_support] at h2; exact h2 hu'

private lemma cycleOf_zpow_apply_of_sameCycle {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n)
    (k : ℤ) {b : Fin n} (hb : x.SameCycle a b) :
    ((x.cycleOf a) ^ k) b = (x ^ k) b := by
  have hnat : ∀ t : ℕ, ∀ u, x.SameCycle a u → ((x.cycleOf a) ^ t) u = (x ^ t) u := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro u hu
      rw [pow_succ', pow_succ', Equiv.Perm.coe_mul, Equiv.Perm.coe_mul,
        Function.comp_apply, Function.comp_apply]
      have h1 : x.SameCycle a ((x ^ t) u) := hu.trans (sameCycle_pow x u t)
      rw [ih u hu, Equiv.Perm.SameCycle.cycleOf_apply h1]
  have hstep_inv : ∀ u, x.SameCycle a u → (x.cycleOf a)⁻¹ u = x⁻¹ u := by
    intro u hu
    have hsc_inv : x.SameCycle a (x⁻¹ u) := hu.trans ⟨-1, by simp⟩
    apply (x.cycleOf a).injective
    calc
      (x.cycleOf a) ((x.cycleOf a)⁻¹ u) = u := by simp
      _ = x (x⁻¹ u) := by simp
      _ = (x.cycleOf a) (x⁻¹ u) := (Equiv.Perm.SameCycle.cycleOf_apply hsc_inv).symm
  have hpow_inv : ∀ t : ℕ, ∀ u, x.SameCycle a u → ((x.cycleOf a)⁻¹ ^ t) u = (x⁻¹ ^ t) u := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      intro u hu
      rw [pow_succ', pow_succ', Equiv.Perm.coe_mul, Equiv.Perm.coe_mul,
        Function.comp_apply, Function.comp_apply]
      have hsc_t : x.SameCycle a ((x⁻¹ ^ t) u) := by
        have hpow : x.SameCycle u ((x⁻¹ ^ t) u) := by
          have h' := sameCycle_pow x⁻¹ u t
          rcases h' with ⟨m, hm⟩
          refine ⟨-m, ?_⟩
          simpa [← inv_pow] using hm
        exact hu.trans hpow
      rw [iht u hu, hstep_inv ((x⁻¹ ^ t) u) hsc_t]
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact hnat m b hb
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact hpow_inv (m + 1) b hb

/-! ### Block 5: Part 1 — Symmetric group case -/

private lemma symmetric_case (n : ℕ) (x : Equiv.Perm (Fin n)) :
    OMA.S_mo_191347.centralizerCenter x = Subgroup.zpowers x ↔
      OMA.S_mo_191347.fixedCount x ≠ 2 ∧ (x.cycleType.toFinset : Set ℕ).Pairwise Nat.Coprime := by
  constructor
  · intro hCC
    refine ⟨?_, ?_⟩
    · intro hf2
      rw [← card_fixedSet] at hf2
      rcases Finset.card_eq_two.mp hf2 with ⟨u, v, huv, hfs⟩
      let τ : Equiv.Perm (Fin n) := Equiv.swap u v
      have hu_fix : x u = u := mem_fixedSet_iff.mp (hfs ▸ Finset.mem_insert_self u {v})
      have hv_fix : x v = v := mem_fixedSet_iff.mp (hfs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have hτx : Commute τ x := swap_commute_of_mem_fixedSet hu_fix hv_fix
      have hτ_mem : τ ∈ OMA.S_mo_191347.centralizerCenter x := by
        rw [mem_centralizerCenter_iff]
        refine ⟨hτx, fun h hhx => ?_⟩
        have hhu_mem : h u ∈ fixedSet x := (commute_mem_fixedSet hhx u).mpr (mem_fixedSet_iff.mpr hu_fix)
        have hhv_mem : h v ∈ fixedSet x := (commute_mem_fixedSet hhx v).mpr (mem_fixedSet_iff.mpr hv_fix)
        rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hhu_mem hhv_mem
        refine Equiv.Perm.ext fun a => ?_
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hau : a = u
        · subst hau
          rcases hhu_mem with h1 | h1 <;> rcases hhv_mem with h2 | h2
          · exfalso; exact huv (h.injective (h1.trans h2.symm))
          · simp [τ, h1, h2]
          · simp [τ, h1, h2]
          · exfalso; exact huv (h.injective (h1.trans h2.symm))
        · by_cases hav : a = v
          · subst hav
            rcases hhu_mem with h1 | h1 <;> rcases hhv_mem with h2 | h2
            · exfalso; exact huv (h.injective (h1.trans h2.symm))
            · simp [τ, h1, h2]
            · simp [τ, h1, h2]
            · exfalso; exact huv (h.injective (h1.trans h2.symm))
          · have ha_nmem : a ∉ fixedSet x := by
              rw [hfs, Finset.mem_insert, Finset.mem_singleton]
              exact not_or.mpr ⟨hau, hav⟩
            have hha_nmem : h a ∉ fixedSet x := by
              rwa [commute_mem_fixedSet hhx]
            rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hha_nmem
            have hhau : h a ≠ u := fun h' => hha_nmem (Or.inl h')
            have hhav : h a ≠ v := fun h' => hha_nmem (Or.inr h')
            simp [τ, Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hhau hhav]
      rw [hCC, Subgroup.mem_zpowers_iff] at hτ_mem
      rcases hτ_mem with ⟨k, hk⟩
      have hk_u : τ u = (x ^ k) u := Equiv.Perm.ext_iff.mp hk.symm u
      rw [zpow_apply_eq_self_of_apply_eq_self hu_fix k] at hk_u
      simp [τ] at hk_u
      exact huv hk_u.symm
    · intro L₁ hL₁ L₂ hL₂ hLne
      by_contra hncop
      let S : Finset (Equiv.Perm (Fin n)) :=
        x.cycleFactorsFinset.filter (fun c => c.support.card = L₁)
      have hdisj_S : (S : Set (Equiv.Perm (Fin n))).Pairwise Equiv.Perm.Disjoint :=
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x).mono (Finset.filter_subset _ _)
      have hcomm_S : (S : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
        fun c₁ hc₁ c₂ hc₂ hne => (hdisj_S hc₁ hc₂ hne).commute
      let g : Equiv.Perm (Fin n) := S.noncommProd id hcomm_S
      have hg_apply : ∀ u : Fin n,
          g u = if u ∈ x.support ∧ (x.cycleOf u).support.card = L₁ then x u else u := by
        intro u
        by_cases hu : u ∈ x.support ∧ (x.cycleOf u).support.card = L₁
        · rw [if_pos hu]
          have hcu_S : x.cycleOf u ∈ S := by
            rw [Finset.mem_filter]
            exact ⟨x.cycleOf_mem_cycleFactorsFinset_iff.mpr hu.1, hu.2⟩
          have hu_sup : u ∈ (x.cycleOf u).support :=
            Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hu.1⟩
          rw [noncommProd_apply_of_mem S hdisj_S hcomm_S hcu_S hu_sup]
          exact Equiv.Perm.SameCycle.cycleOf_apply Equiv.Perm.SameCycle.rfl
        · rw [if_neg hu]
          refine noncommProd_apply_of_notMem S hcomm_S fun c hcS => ?_
          intro huc
          rw [Finset.mem_filter] at hcS
          have hceq : c = x.cycleOf u := eq_cycleOf_of_mem_cycleFactorsFinset hcS.1 huc
          have hux : u ∈ x.support := mem_support_of_mem_cycleFactorsFinset hcS.1 huc
          exact hu ⟨hux, by rw [← hceq]; exact hcS.2⟩
      have hg_comm : ∀ h : Equiv.Perm (Fin n), Commute h x → Commute h g := by
        intro h hhx
        refine Equiv.Perm.ext fun u => ?_
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, hg_apply]
        have h1 : h u ∈ x.support ↔ u ∈ x.support := commute_mem_support hhx u
        have h2 : (x.cycleOf (h u)).support.card = (x.cycleOf u).support.card :=
          commute_card_support_cycleOf hhx u
        by_cases hu : u ∈ x.support ∧ (x.cycleOf u).support.card = L₁
        · have hhu : h u ∈ x.support ∧ (x.cycleOf (h u)).support.card = L₁ :=
            ⟨h1.mpr hu.1, h2.trans hu.2⟩
          rw [if_pos hu, if_pos hhu, commute_apply hhx u]
        · have hhu : ¬ (h u ∈ x.support ∧ (x.cycleOf (h u)).support.card = L₁) := fun hh =>
            hu ⟨h1.mp hh.1, h2.symm.trans hh.2⟩
          rw [if_neg hu, if_neg hhu]
      have hg_mem : g ∈ OMA.S_mo_191347.centralizerCenter x := by
        rw [mem_centralizerCenter_iff]
        exact ⟨(hg_comm x (Commute.refl x)).symm, hg_comm⟩
      rw [hCC, Subgroup.mem_zpowers_iff] at hg_mem
      rcases hg_mem with ⟨k, hk⟩
      have hL₁_mem : L₁ ∈ x.cycleType := Multiset.mem_toFinset.mp hL₁
      have hL₂_mem : L₂ ∈ x.cycleType := Multiset.mem_toFinset.mp hL₂
      rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hL₁_mem hL₂_mem
      rcases hL₁_mem with ⟨c₁, hc₁_mem, hc₁_card⟩
      rcases hL₂_mem with ⟨c₂, hc₂_mem, hc₂_card⟩
      change c₁ ∈ x.cycleFactorsFinset.val at hc₁_mem
      change c₂ ∈ x.cycleFactorsFinset.val at hc₂_mem
      have hc₁_mem' : c₁ ∈ x.cycleFactorsFinset := hc₁_mem
      have hc₂_mem' : c₂ ∈ x.cycleFactorsFinset := hc₂_mem
      have hc₁_cyc : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁_mem').1
      have hc₂_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂_mem').1
      have hc₁_ne : c₁.support.Nonempty := by
        have := hc₁_cyc.two_le_card_support
        exact Finset.card_pos.mp (by omega)
      have hc₂_ne : c₂.support.Nonempty := by
        have := hc₂_cyc.two_le_card_support
        exact Finset.card_pos.mp (by omega)
      rcases hc₁_ne with ⟨a₁, ha₁⟩
      rcases hc₂_ne with ⟨a₂, ha₂⟩
      have hc₁_eq : c₁ = x.cycleOf a₁ := eq_cycleOf_of_mem_cycleFactorsFinset hc₁_mem' ha₁
      have hc₂_eq : c₂ = x.cycleOf a₂ := eq_cycleOf_of_mem_cycleFactorsFinset hc₂_mem' ha₂
      have ha₁_x : a₁ ∈ x.support := mem_support_of_mem_cycleFactorsFinset hc₁_mem' ha₁
      have ha₂_x : a₂ ∈ x.support := mem_support_of_mem_cycleFactorsFinset hc₂_mem' ha₂
      have ha₁_card : (x.cycleOf a₁).support.card = L₁ := by
        rw [← hc₁_eq]
        exact hc₁_card
      have ha₂_card : (x.cycleOf a₂).support.card = L₂ := by
        rw [← hc₂_eq]
        exact hc₂_card
      have hga₁ : (x ^ k) a₁ = x a₁ := by
        rw [Equiv.Perm.ext_iff.mp hk a₁, hg_apply a₁, if_pos ⟨ha₁_x, ha₁_card⟩]
      have hga₂ : (x ^ k) a₂ = a₂ := by
        rw [Equiv.Perm.ext_iff.mp hk a₂, hg_apply a₂, if_neg]
        rintro ⟨_, h2⟩
        exact hLne (h2.symm.trans ha₂_card)
      have hdvd₁ : (L₁ : ℤ) ∣ k - 1 := by
        rw [← ha₁_card, ← cycle_zpow_apply_eq_self_iff (hc₁_eq ▸ hc₁_cyc) (hc₁_eq ▸ ha₁),
          cycleOf_zpow_apply_of_sameCycle x a₁ (k - 1) Equiv.Perm.SameCycle.rfl,
          sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.coe_mul, Function.comp_apply,
          hga₁]
        simp
      have hdvd₂ : (L₂ : ℤ) ∣ k := by
        rw [← ha₂_card, ← cycle_zpow_apply_eq_self_iff (hc₂_eq ▸ hc₂_cyc) (hc₂_eq ▸ ha₂),
          cycleOf_zpow_apply_of_sameCycle x a₂ k Equiv.Perm.SameCycle.rfl]
        exact hga₂
      have hd1 : (Nat.gcd L₁ L₂ : ℤ) ∣ k - 1 :=
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left L₁ L₂)).trans hdvd₁
      have hd2 : (Nat.gcd L₁ L₂ : ℤ) ∣ k :=
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right L₁ L₂)).trans hdvd₂
      have hd_one : (Nat.gcd L₁ L₂ : ℤ) ∣ 1 := by
        simpa using dvd_sub hd2 hd1
      have hgcd_one : Nat.gcd L₁ L₂ = 1 :=
        Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_one)
      exact hncop hgcd_one
  · rintro ⟨hf, hcop⟩
    rw [centralizerCenter_eq_zpowers_iff]
    intro g hgx hcomm
    have hg_fix : ∀ a ∈ fixedSet x, g a = a := by
      intro a ha
      have ha_fix : x a = a := mem_fixedSet_iff.mp ha
      have hga_mem : g a ∈ fixedSet x := (commute_mem_fixedSet hgx a).mpr ha
      by_cases hcard : (fixedSet x).card ≤ 1
      · by_contra hne
        have h2 : 2 ≤ (fixedSet x).card := Finset.one_lt_card.mpr ⟨g a, hga_mem, a, ha, hne⟩
        omega
      · have hne2 : (fixedSet x).card ≠ 2 := by
          rw [card_fixedSet]
          exact hf
        have h3 : 3 ≤ (fixedSet x).card := by omega
        by_contra hne
        have h1pos : 0 < (((fixedSet x).erase a).erase (g a)).card := by
          have h1 : (fixedSet x).card - 1 ≤ ((fixedSet x).erase a).card := Finset.pred_card_le_card_erase
          have h2 : ((fixedSet x).erase a).card - 1 ≤ (((fixedSet x).erase a).erase (g a)).card :=
            Finset.pred_card_le_card_erase
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp h1pos
        have hw1 : w ≠ g a := (Finset.mem_erase.mp hw).1
        have hw_er : w ∈ (fixedSet x).erase a := (Finset.mem_erase.mp hw).2
        have hw2 : w ≠ a := (Finset.mem_erase.mp hw_er).1
        have hw_fs : w ∈ fixedSet x := (Finset.mem_erase.mp hw_er).2
        have hw_fix : x w = w := mem_fixedSet_iff.mp hw_fs
        have hga_fix : x (g a) = g a := mem_fixedSet_iff.mp hga_mem
        let h : Equiv.Perm (Fin n) := Equiv.swap (g a) w
        have hhx : Commute h x := swap_commute_of_mem_fixedSet hga_fix hw_fix
        have hhg : Commute h g := hcomm h hhx
        have heq := commute_apply hhg a
        have hha : h a = a := Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hw2.symm
        rw [hha] at heq
        simp only [h, Equiv.swap_apply_left] at heq
        exact hw1 heq
    have hg_sc : ∀ a ∈ x.support, x.SameCycle a (g a) := fun a ha =>
      sameCycle_of_commute_cycleOf hgx ha (hcomm (x.cycleOf a) (cycleOf_commute x a)).symm
    have hg_same_len : ∀ {a b : Fin n}, a ∈ x.support → b ∈ x.support →
        (x.cycleOf a).support.card = (x.cycleOf b).support.card →
        ∀ k : ℕ, (∀ u, x.SameCycle a u → g u = (x ^ k) u) → g b = (x ^ k) b := by
      intro a b ha hb hlen k hk
      by_cases hab : x.SameCycle a b
      · exact hk b hab
      · let L := (x.cycleOf a).support.card
        have hLpos : 0 < L := by
          have := (isCycle_cycleOf_of_mem_support ha).two_le_card_support
          omega
        let τ := cycleSwap x a b L
        have hτx : Commute τ x := cycleSwap_commute ha hb hab rfl hlen.symm
        have hτg : Commute τ g := hcomm τ hτx
        have hτa : τ a = b := cycleSwap_apply_self_left ha hb hab rfl hlen.symm hLpos
        calc
          g b = g (τ a) := by rw [hτa]
          _ = τ (g a) := (commute_apply hτg a).symm
          _ = τ ((x ^ k) a) := by rw [hk a Equiv.Perm.SameCycle.rfl]
          _ = (x ^ k) (τ a) := commute_pow_apply hτx k a
          _ = (x ^ k) b := by rw [hτa]
    have hrep : ∀ L ∈ x.cycleType.toFinset,
        ∃ a ∈ x.support, (x.cycleOf a).support.card = L ∧
          ∃ k : ℕ, ∀ u, x.SameCycle a u → g u = (x ^ k) u := by
      intro L hL
      have hL_mem : L ∈ x.cycleType := Multiset.mem_toFinset.mp hL
      rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hL_mem
      rcases hL_mem with ⟨c, hc_mem, hc_card⟩
      change c ∈ x.cycleFactorsFinset.val at hc_mem
      have hc_mem' : c ∈ x.cycleFactorsFinset := hc_mem
      have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem').1
      have hc_ne : c.support.Nonempty := Finset.card_pos.mp (by have := hc_cyc.two_le_card_support; omega)
      rcases hc_ne with ⟨a, ha⟩
      have ha_x : a ∈ x.support := mem_support_of_mem_cycleFactorsFinset hc_mem' ha
      have hca : c = x.cycleOf a := eq_cycleOf_of_mem_cycleFactorsFinset hc_mem' ha
      have hcard : (x.cycleOf a).support.card = L := by rw [← hca]; exact hc_card
      obtain ⟨k, hk⟩ := exists_nat_pow_on_cycle hgx (hg_sc a ha_x)
      exact ⟨a, ha_x, hcard, k, hk⟩
    classical
    let r : ℕ → ℕ := fun L =>
      if hL : L ∈ x.cycleType.toFinset then (hrep L hL).choose_spec.2.2.choose else 0
    obtain ⟨K, hK⟩ := finset_chinese_remainder x.cycleType.toFinset hcop r
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(K : ℤ), Equiv.Perm.ext fun u => ?_⟩
    rw [zpow_natCast]
    by_cases hu : u ∈ x.support
    · let L := (x.cycleOf u).support.card
      have hcu_mem : x.cycleOf u ∈ x.cycleFactorsFinset := x.cycleOf_mem_cycleFactorsFinset_iff.mpr hu
      have hL_mem : L ∈ x.cycleType.toFinset := by
        rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map]
        exact ⟨x.cycleOf u, hcu_mem, rfl⟩
      let a := (hrep L hL_mem).choose
      have ha_prop := (hrep L hL_mem).choose_spec
      have hk_prop := ha_prop.2.2.choose_spec
      have hrL : r L = ha_prop.2.2.choose := dif_pos hL_mem
      have hgu : g u = (x ^ r L) u := by
        rw [hrL]
        exact hg_same_len ha_prop.1 hu ha_prop.2.1 _ hk_prop
      have hKu : (x ^ K) u = (x ^ r L) u := pow_apply_eq_of_modEq hu (hK L hL_mem)
      rw [hKu, hgu]
    · have hu_fix : u ∈ fixedSet x := mem_fixedSet_iff_notMem_support.mpr hu
      have hxu : x u = u := mem_fixedSet_iff.mp hu_fix
      have hpow : (x ^ K) u = u := by
        simpa using zpow_apply_eq_self_of_apply_eq_self hxu (K : ℤ)
      rw [hpow, hg_fix u hu_fix]

/-! ### Block 6: Part 2 — Alternating group prime-order case -/

private lemma commute_alt_of_commute {n : ℕ} {x : alternatingGroup (Fin n)} {h : Equiv.Perm (Fin n)}
    (hh : Equiv.Perm.sign h = 1) (hhx : Commute h x.val) :
    Commute (⟨h, Equiv.Perm.mem_alternatingGroup.mpr hh⟩ : alternatingGroup (Fin n)) x :=
  Subtype.ext hhx.eq

private lemma prime_order_cycleFactors_len {n p : ℕ} (x : alternatingGroup (Fin n))
    (hp : Nat.Prime p) (hord : orderOf x = p) :
    ∀ c ∈ x.val.cycleFactorsFinset, c.support.card = p := by
  have hord_val : orderOf x.val = p := by
    rw [← hord]
    exact Subgroup.orderOf_coe x
  have hxpow : x.val ^ p = 1 := by
    rw [← hord_val, pow_orderOf_eq_one]
  intro c hc
  have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hc_ne : c.support.Nonempty := Finset.card_pos.mp (by have := hc_cyc.two_le_card_support; omega)
  rcases hc_ne with ⟨a, ha⟩
  have ha_x : a ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc ha
  have hca : c = x.val.cycleOf a := eq_cycleOf_of_mem_cycleFactorsFinset hc ha
  have hap : (c ^ (p : ℤ)) a = a := by
    rw [hca, cycleOf_zpow_apply_of_sameCycle x.val a p Equiv.Perm.SameCycle.rfl, zpow_natCast, hxpow]
    rfl
  have hdvd_int : (c.support.card : ℤ) ∣ (p : ℤ) :=
    (cycle_zpow_apply_eq_self_iff hc_cyc ha p).mp hap
  have hdvd : c.support.card ∣ p := Int.natCast_dvd_natCast.mp hdvd_int
  have h2 : 2 ≤ c.support.card := hc_cyc.two_le_card_support
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · omega
  · exact hp_eq

private lemma prime_order_cycleFactors_nonempty {n p : ℕ} (x : alternatingGroup (Fin n))
    (hp : Nat.Prime p) (hord : orderOf x = p) :
    x.val.cycleFactorsFinset.Nonempty := by
  have hord_val : orderOf x.val = p := by
    rw [← hord]
    exact Subgroup.orderOf_coe x
  have hxne : x.val ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord_val
    exact hp.ne_one hord_val.symm
  by_contra hmt
  rw [Finset.not_nonempty_iff_eq_empty] at hmt
  have hsup : x.val.support = ∅ := by
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro hu
    have hmem := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr hu
    rw [hmt] at hmem
    simp at hmem
  have h1 : x.val = 1 := Equiv.Perm.support_eq_empty_iff.mp hsup
  exact hxne h1

private lemma prime_order_even_cards_of_two {n : ℕ} (x : alternatingGroup (Fin n))
    (hord : orderOf x = 2) :
    Even x.val.cycleFactorsFinset.card := by
  have hlen := prime_order_cycleFactors_len x Nat.prime_two hord
  have hsign : Equiv.Perm.sign x.val = 1 := Equiv.Perm.mem_alternatingGroup.mp x.prop
  rw [Equiv.Perm.sign_of_cycleType] at hsign
  have hsum : x.val.cycleType.sum = 2 * x.val.cycleFactorsFinset.card := by
    rw [Equiv.Perm.cycleType_def]
    change (Finset.sum x.val.cycleFactorsFinset (fun c => c.support.card)) = _
    rw [Finset.sum_congr rfl fun c hc => hlen c hc]
    simp [mul_comm]
  have hcard : x.val.cycleType.card = x.val.cycleFactorsFinset.card := by
    rw [Equiv.Perm.cycleType_def, Multiset.card_map]
    rfl
  rw [hsum, hcard] at hsign
  have h3m : Even (2 * x.val.cycleFactorsFinset.card + x.val.cycleFactorsFinset.card) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hsign
    exact absurd hsign (by decide)
  rw [show 2 * x.val.cycleFactorsFinset.card + x.val.cycleFactorsFinset.card =
    3 * x.val.cycleFactorsFinset.card by omega] at h3m
  rcases Nat.even_mul.mp h3m with h3 | hm
  · exact absurd h3 (by decide)
  · exact hm

private lemma prime_order_cycle_sign_of_odd {n p : ℕ} (x : alternatingGroup (Fin n))
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hord : orderOf x = p)
    {c : Equiv.Perm (Fin n)} (hc : c ∈ x.val.cycleFactorsFinset) :
    Equiv.Perm.sign c = 1 := by
  have hlen := prime_order_cycleFactors_len x hp hord c hc
  have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  rw [hcyc.sign, hlen]
  have hodd : Odd p := hp.eq_two_or_odd.resolve_left hp2 |>.symm |> fun h => Nat.odd_iff.mpr h.symm
  rw [hodd.neg_one_pow]
  decide

private lemma alternating_forward_ex1_p2 {n : ℕ} (x : alternatingGroup (Fin n))
    (hord : orderOf x = 2) (hm2 : x.val.cycleType.card = 2)
    (hf1 : OMA.S_mo_191347.fixedCount x.val ≤ 1) :
    OMA.S_mo_191347.centralizerCenter x ≠ Subgroup.zpowers x := by
  intro hCC
  have hcard : x.val.cycleFactorsFinset.card = 2 := by
    rwa [Equiv.Perm.cycleType_def, Multiset.card_map] at hm2
  rcases Finset.card_eq_two.mp hcard with ⟨c₁, c₂, hcne, hcf⟩
  have hc₁_mem : c₁ ∈ x.val.cycleFactorsFinset := hcf ▸ Finset.mem_insert_self c₁ {c₂}
  have hc₂_mem : c₂ ∈ x.val.cycleFactorsFinset :=
    hcf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
  have hc₁_cyc : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁_mem).1
  have hc₂_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂_mem).1
  have hc₁_len : c₁.support.card = 2 := prime_order_cycleFactors_len x Nat.prime_two hord c₁ hc₁_mem
  have hc₂_len : c₂.support.card = 2 := prime_order_cycleFactors_len x Nat.prime_two hord c₂ hc₂_mem
  rcases Finset.card_pos.mp (by omega : 0 < c₁.support.card) with ⟨a₁, ha₁⟩
  rcases Finset.card_pos.mp (by omega : 0 < c₂.support.card) with ⟨a₂, ha₂⟩
  have ha₁_x : a₁ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₁_mem ha₁
  have ha₂_x : a₂ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₂_mem ha₂
  have hc₁_eq : c₁ = x.val.cycleOf a₁ := eq_cycleOf_of_mem_cycleFactorsFinset hc₁_mem ha₁
  have hc₂_eq : c₂ = x.val.cycleOf a₂ := eq_cycleOf_of_mem_cycleFactorsFinset hc₂_mem ha₂
  have ha₁_cyc_len : (x.val.cycleOf a₁).support.card = 2 := by rw [← hc₁_eq]; exact hc₁_len
  have ha₂_cyc_len : (x.val.cycleOf a₂).support.card = 2 := by rw [← hc₂_eq]; exact hc₂_len
  have hdisj_sc : ¬ x.val.SameCycle a₁ a₂ := by
    intro hsc
    apply hcne
    rw [hc₁_eq, hc₂_eq]
    exact hsc.cycleOf_eq
  let b₁ := x.val a₁
  let b₂ := x.val a₂
  have hord_val : orderOf x.val = 2 := by rw [← hord]; exact Subgroup.orderOf_coe x
  have hx2 : x.val ^ 2 = 1 := by rw [← hord_val, pow_orderOf_eq_one]
  have hxb₁ : x.val b₁ = a₁ := by
    have := Equiv.Perm.ext_iff.mp hx2 a₁
    simpa [b₁, sq] using this
  have hxb₂ : x.val b₂ = a₂ := by
    have := Equiv.Perm.ext_iff.mp hx2 a₂
    simpa [b₂, sq] using this
  have ha₁b₁ : a₁ ≠ b₁ := (Equiv.Perm.mem_support.mp ha₁_x).symm
  have ha₂b₂ : a₂ ≠ b₂ := (Equiv.Perm.mem_support.mp ha₂_x).symm
  have ha₁a₂ : a₁ ≠ a₂ := fun h => hdisj_sc (h ▸ Equiv.Perm.SameCycle.rfl)
  have ha₁b₂ : a₁ ≠ b₂ := fun h => hdisj_sc (by rw [h]; exact (sameCycle_pow x.val a₂ 1).symm)
  have hb₁a₂ : b₁ ≠ a₂ := fun h => hdisj_sc (by rw [← h]; exact ⟨1, by simp [b₁]⟩)
  have hb₁b₂ : b₁ ≠ b₂ := fun h => hdisj_sc (by
    have heq : a₁ = a₂ := x.val.injective h
    exact heq ▸ Equiv.Perm.SameCycle.rfl)
  have hc₁_sup : c₁.support = {a₁, b₁} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc₁_len, Finset.card_pair ha₁b₁])).symm
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ha₁
    · rw [Finset.mem_singleton.mp hu']
      rw [hc₁_eq, Equiv.Perm.mem_support_cycleOf_iff]
      exact ⟨⟨1, rfl⟩, ha₁_x⟩
  have hc₂_sup : c₂.support = {a₂, b₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc₂_len, Finset.card_pair ha₂b₂])).symm
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ha₂
    · rw [Finset.mem_singleton.mp hu']
      rw [hc₂_eq, Equiv.Perm.mem_support_cycleOf_iff]
      exact ⟨⟨1, rfl⟩, ha₂_x⟩
  have hsup_eq : x.val.support = {a₁, b₁, a₂, b₂} := by
    ext u
    constructor
    · intro hu
      have hcu : x.val.cycleOf u ∈ x.val.cycleFactorsFinset := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr hu
      rw [hcf, Finset.mem_insert, Finset.mem_singleton] at hcu
      have hu_sup : u ∈ (x.val.cycleOf u).support :=
        Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hu⟩
      rcases hcu with h | h
      · rw [h, hc₁_sup] at hu_sup
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_sup ⊢
        tauto
      · rw [h, hc₂_sup] at hu_sup
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_sup ⊢
        tauto
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ha₁_x
      · rw [Equiv.Perm.mem_support, hxb₁]; exact ha₁b₁
      · exact ha₂_x
      · rw [Equiv.Perm.mem_support, hxb₂]; exact ha₂b₂
  let g₀ : Equiv.Perm (Fin n) := cycleSwap x.val a₁ a₂ 2
  have hg₀_sign : Equiv.Perm.sign g₀ = 1 := by
    rw [cycleSwap_sign 2 hdisj_sc]
    decide
  have hg₀_comm_x : Commute g₀ x.val :=
    cycleSwap_commute ha₁_x ha₂_x hdisj_sc ha₁_cyc_len ha₂_cyc_len
  have hg₀_a₁ : g₀ a₁ = a₂ := by
    simpa using cycleSwap_apply_left ha₁_x ha₂_x hdisj_sc ha₁_cyc_len ha₂_cyc_len (by decide : 0 < 2)
  have hg₀_b₁ : g₀ b₁ = b₂ := by
    simpa [b₁, b₂] using cycleSwap_apply_left ha₁_x ha₂_x hdisj_sc ha₁_cyc_len ha₂_cyc_len (by decide : 1 < 2)
  have hg₀_a₂ : g₀ a₂ = a₁ := by
    simpa using cycleSwap_apply_right ha₁_x ha₂_x hdisj_sc ha₁_cyc_len ha₂_cyc_len (by decide : 0 < 2)
  have hg₀_b₂ : g₀ b₂ = b₁ := by
    simpa [b₁, b₂] using cycleSwap_apply_right ha₁_x ha₂_x hdisj_sc ha₁_cyc_len ha₂_cyc_len (by decide : 1 < 2)
  have hg₀_other : ∀ u, u ∉ x.val.support → g₀ u = u := by
    intro u hu
    refine cycleSwap_apply_other 2 ?_ ?_
    · intro hsc
      exact hu (mem_support_of_mem_cycleFactorsFinset hc₁_mem (by
        rw [hc₁_eq, Equiv.Perm.mem_support_cycleOf_iff]
        exact ⟨hsc, ha₁_x⟩))
    · intro hsc
      exact hu (mem_support_of_mem_cycleFactorsFinset hc₂_mem (by
        rw [hc₂_eq, Equiv.Perm.mem_support_cycleOf_iff]
        exact ⟨hsc, ha₂_x⟩))
  have hg₀_mem : (⟨g₀, Equiv.Perm.mem_alternatingGroup.mpr hg₀_sign⟩ : alternatingGroup (Fin n)) ∈
      OMA.S_mo_191347.centralizerCenter x := by
    rw [mem_centralizerCenter_iff]
    refine ⟨commute_alt_of_commute hg₀_sign hg₀_comm_x, fun h hhx => ?_⟩
    have hhx_val : Commute h.val x.val := congrArg Subtype.val hhx.eq
    have hh_sign : Equiv.Perm.sign h.val = 1 := Equiv.Perm.mem_alternatingGroup.mp h.prop
    have hh_fix : ∀ u, u ∉ x.val.support → h.val u = u := by
      intro u hu
      have hu_fs : u ∈ fixedSet x.val := mem_fixedSet_iff_notMem_support.mpr hu
      have hhu_fs : h.val u ∈ fixedSet x.val := (commute_mem_fixedSet hhx_val u).mpr hu_fs
      by_contra hne
      have h2 : 2 ≤ (fixedSet x.val).card := Finset.one_lt_card.mpr ⟨h.val u, hhu_fs, u, hu_fs, hne⟩
      rw [card_fixedSet] at h2
      omega
    have hha₁_mem : h.val a₁ ∈ ({a₁, b₁, a₂, b₂} : Finset (Fin n)) := by
      rw [← hsup_eq]
      exact (commute_mem_support hhx_val a₁).mpr ha₁_x
    have hha₂_mem : h.val a₂ ∈ ({a₁, b₁, a₂, b₂} : Finset (Fin n)) := by
      rw [← hsup_eq]
      exact (commute_mem_support hhx_val a₂).mpr ha₂_x
    have hhb₁ : h.val b₁ = x.val (h.val a₁) := commute_apply hhx_val a₁
    have hhb₂ : h.val b₂ = x.val (h.val a₂) := commute_apply hhx_val a₂
    have h_diff_1 : h.val a₂ ≠ h.val a₁ := fun e => ha₁a₂ (h.val.injective e.symm)
    have h_diff_2 : h.val a₂ ≠ h.val b₁ := fun e => hb₁a₂ (h.val.injective e.symm)
    have hh_cases : h.val = 1 ∨ h.val = x.val ∨ h.val = g₀ ∨ h.val = x.val * g₀ := by
      have h_mem_or : ∀ t ∈ ({a₁, b₁, a₂, b₂} : Finset (Fin n)), t = a₁ ∨ t = b₁ ∨ t = a₂ ∨ t = b₂ := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        tauto
      have hpoint : ∀ (p : Equiv.Perm (Fin n)),
          p a₁ = h.val a₁ → p a₂ = h.val a₂ → p b₁ = h.val b₁ → p b₂ = h.val b₂ →
          (∀ u, u ∉ x.val.support → p u = u) → h.val = p := by
        intro p hp1 hp2 hpb1 hpb2 hpfix
        refine Equiv.Perm.ext fun u => ?_
        by_cases hu : u ∈ x.val.support
        · rw [hsup_eq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp [hp1, hp2, hpb1, hpb2]
        · rw [hh_fix u hu, hpfix u hu]
      have hsign_contra : ∀ (p : Equiv.Perm (Fin n)),
          Equiv.Perm.sign p = -1 → h.val = p → False := by
        intro p hp_sign hp_eq
        rw [hp_eq, hp_sign] at hh_sign
        exact absurd hh_sign (by decide)
      have hx_fix : ∀ u, u ∉ x.val.support → x.val u = u := fun u hu => by
        simpa [Equiv.Perm.mem_support] using hu
      have hgx_fix : ∀ u, u ∉ x.val.support → (x.val * g₀) u = u := fun u hu => by
        rw [Equiv.Perm.coe_mul, Function.comp_apply, hg₀_other u hu, hx_fix u hu]
      rcases h_mem_or _ hha₁_mem with h1 | h1 | h1 | h1 <;>
        rcases h_mem_or _ hha₂_mem with h2 | h2 | h2 | h2
      · exfalso; exact h_diff_1 (h2.trans h1.symm)
      · exfalso; apply h_diff_2; rw [hhb₁, h1, h2]
      · left; exact hpoint 1 h1.symm h2.symm (by rw [hhb₁, h1]; rfl) (by rw [hhb₂, h2]; rfl) (fun _ _ => rfl)
      · exfalso
        refine hsign_contra (Equiv.swap a₂ b₂) (Equiv.Perm.sign_swap ha₂b₂) ?_
        refine hpoint (Equiv.swap a₂ b₂) ?_ ?_ ?_ ?_ ?_
        · rw [h1, Equiv.swap_apply_of_ne_of_ne ha₁a₂ ha₁b₂]
        · rw [h2, Equiv.swap_apply_left]
        · rw [hhb₁, h1, Equiv.swap_apply_of_ne_of_ne hb₁a₂ hb₁b₂]
        · rw [hhb₂, h2, hxb₂, Equiv.swap_apply_right]
        · intro u hu
          have hu_n : u ≠ a₂ ∧ u ≠ b₂ := by
            rw [hsup_eq] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact ⟨hu.2.2.1, hu.2.2.2⟩
          exact Equiv.swap_apply_of_ne_of_ne hu_n.1 hu_n.2
      · exfalso; apply h_diff_2; rw [hhb₁, h1, hxb₁, h2]
      · exfalso; exact h_diff_1 (h2.trans h1.symm)
      · exfalso
        refine hsign_contra (Equiv.swap a₁ b₁) (Equiv.Perm.sign_swap ha₁b₁) ?_
        refine hpoint (Equiv.swap a₁ b₁) ?_ ?_ ?_ ?_ ?_
        · rw [h1, Equiv.swap_apply_left]
        · rw [h2, Equiv.swap_apply_of_ne_of_ne ha₁a₂.symm hb₁a₂.symm]
        · rw [hhb₁, h1, hxb₁, Equiv.swap_apply_right]
        · rw [hhb₂, h2, Equiv.swap_apply_of_ne_of_ne ha₁b₂.symm hb₁b₂.symm]
        · intro u hu
          have hu_n : u ≠ a₁ ∧ u ≠ b₁ := by
            rw [hsup_eq] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact ⟨hu.1, hu.2.1⟩
          exact Equiv.swap_apply_of_ne_of_ne hu_n.1 hu_n.2
      · right; left
        exact hpoint x.val h1.symm h2.symm (by rw [hhb₁, h1]) (by rw [hhb₂, h2]) hx_fix
      · right; right; left
        exact hpoint g₀ (by rw [h1, hg₀_a₁]) (by rw [h2, hg₀_a₂])
          (by rw [hhb₁, h1, hg₀_b₁]) (by rw [hhb₂, h2, hg₀_b₂]) hg₀_other
      · exfalso
        let p4 := Equiv.swap a₁ a₂ * Equiv.swap a₂ b₁ * Equiv.swap b₁ b₂
        have hp4_sign : Equiv.Perm.sign p4 = -1 := by
          dsimp only [p4]
          rw [map_mul, map_mul, Equiv.Perm.sign_swap ha₁a₂, Equiv.Perm.sign_swap hb₁a₂.symm,
            Equiv.Perm.sign_swap hb₁b₂]
          decide
        refine hsign_contra p4 hp4_sign ?_
        refine hpoint p4 ?_ ?_ ?_ ?_ ?_
        · rw [h1]; dsimp only [p4]
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne ha₁b₁ ha₁b₂,
            Equiv.swap_apply_of_ne_of_ne ha₁a₂ ha₁b₁, Equiv.swap_apply_left]
        · rw [h2]; dsimp only [p4]
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hb₁a₂.symm ha₂b₂,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha₁b₁.symm hb₁a₂]
        · rw [hhb₁, h1]; dsimp only [p4]
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha₂b₂.symm hb₁b₂.symm,
            Equiv.swap_apply_of_ne_of_ne ha₁b₂.symm ha₂b₂.symm]
        · rw [hhb₂, h2, hxb₁]; dsimp only [p4]
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · intro u hu
          rw [hsup_eq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          dsimp only [p4]
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hu.2.1 hu.2.2.2,
            Equiv.swap_apply_of_ne_of_ne hu.2.2.1 hu.2.1,
            Equiv.swap_apply_of_ne_of_ne hu.1 hu.2.2.1]
      · exfalso; exact h_diff_1 (h2.trans h1.symm)
      · exfalso; apply h_diff_2; rw [hhb₁, h1, h2]
      · exfalso
        let p4' := Equiv.swap a₁ b₂ * Equiv.swap b₂ b₁ * Equiv.swap b₁ a₂
        have hp4'_sign : Equiv.Perm.sign p4' = -1 := by
          dsimp only [p4']
          rw [map_mul, map_mul, Equiv.Perm.sign_swap ha₁b₂, Equiv.Perm.sign_swap hb₁b₂.symm,
            Equiv.Perm.sign_swap hb₁a₂]
          decide
        refine hsign_contra p4' hp4'_sign ?_
        refine hpoint p4' ?_ ?_ ?_ ?_ ?_
        · rw [h1]; dsimp only [p4']
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne ha₁b₁ ha₁a₂,
            Equiv.swap_apply_of_ne_of_ne ha₁b₂ ha₁b₁, Equiv.swap_apply_left]
        · rw [h2]; dsimp only [p4']
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [hhb₁, h1, hxb₂]; dsimp only [p4']
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha₂b₂ hb₁a₂.symm,
            Equiv.swap_apply_of_ne_of_ne ha₁a₂.symm ha₂b₂]
        · rw [hhb₂, h2]; dsimp only [p4']
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hb₁b₂.symm ha₂b₂.symm,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha₁b₁.symm hb₁b₂]
        · intro u hu
          rw [hsup_eq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          dsimp only [p4']
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hu.2.1 hu.2.2.1,
            Equiv.swap_apply_of_ne_of_ne hu.2.2.2 hu.2.1,
            Equiv.swap_apply_of_ne_of_ne hu.1 hu.2.2.2]
      · right; right; right
        exact hpoint (x.val * g₀)
          (by rw [h1, Equiv.Perm.coe_mul, Function.comp_apply, hg₀_a₁])
          (by rw [h2, Equiv.Perm.coe_mul, Function.comp_apply, hg₀_a₂])
          (by rw [hhb₁, h1, hxb₂, Equiv.Perm.coe_mul, Function.comp_apply, hg₀_b₁, hxb₂])
          (by rw [hhb₂, h2, hxb₁, Equiv.Perm.coe_mul, Function.comp_apply, hg₀_b₂, hxb₁])
          hgx_fix
      · exfalso; apply h_diff_2; rw [hhb₁, h1, hxb₂, h2]
      · exfalso; exact h_diff_1 (h2.trans h1.symm)
    refine Subtype.ext ?_
    rcases hh_cases with heq | heq | heq | heq
    · change h.val * g₀ = g₀ * h.val
      rw [heq, one_mul, mul_one]
    · change h.val * g₀ = g₀ * h.val
      rw [heq, hg₀_comm_x.symm.eq]
    · change h.val * g₀ = g₀ * h.val
      rw [heq]
    · change h.val * g₀ = g₀ * h.val
      rw [heq]
      exact (hg₀_comm_x.symm.mul_left (Commute.refl g₀)).eq
  rw [hCC, Subgroup.mem_zpowers_iff] at hg₀_mem
  rcases hg₀_mem with ⟨k, hk⟩
  have hk_val : x.val ^ k = g₀ := by
    have := congrArg Subtype.val hk
    simpa [Subgroup.coe_zpow] using this
  have hsc : x.val.SameCycle a₁ a₂ := by
    refine ⟨k, ?_⟩
    rw [Equiv.Perm.ext_iff.mp hk_val a₁, hg₀_a₁]
  exact hdisj_sc hsc

private lemma alternating_forward_ex1_odd {n p : ℕ} (x : alternatingGroup (Fin n))
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hord : orderOf x = p) (hm2 : x.val.cycleType.card = 2)
    (hf1 : OMA.S_mo_191347.fixedCount x.val ≤ 1) :
    OMA.S_mo_191347.centralizerCenter x ≠ Subgroup.zpowers x := by
  intro hCC
  have hcard : x.val.cycleFactorsFinset.card = 2 := by
    rwa [Equiv.Perm.cycleType_def, Multiset.card_map] at hm2
  rcases Finset.card_eq_two.mp hcard with ⟨c₁, c₂, hcne, hcf⟩
  have hc₁_mem : c₁ ∈ x.val.cycleFactorsFinset := hcf ▸ Finset.mem_insert_self c₁ {c₂}
  have hc₂_mem : c₂ ∈ x.val.cycleFactorsFinset :=
    hcf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
  have hc₁_cyc : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁_mem).1
  have hc₂_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂_mem).1
  have hc₁_len : c₁.support.card = p := prime_order_cycleFactors_len x hp hord c₁ hc₁_mem
  have hc₂_len : c₂.support.card = p := prime_order_cycleFactors_len x hp hord c₂ hc₂_mem
  have hc₁_sign : Equiv.Perm.sign c₁ = 1 := prime_order_cycle_sign_of_odd x hp hp2 hord hc₁_mem
  have hc₂_sign : Equiv.Perm.sign c₂ = 1 := prime_order_cycle_sign_of_odd x hp hp2 hord hc₂_mem
  rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc₁_cyc.two_le_card_support) with ⟨a₁, ha₁⟩
  rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc₂_cyc.two_le_card_support) with ⟨a₂, ha₂⟩
  have ha₁_x : a₁ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₁_mem ha₁
  have ha₂_x : a₂ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₂_mem ha₂
  have hc₁_eq : c₁ = x.val.cycleOf a₁ := eq_cycleOf_of_mem_cycleFactorsFinset hc₁_mem ha₁
  have hc₂_eq : c₂ = x.val.cycleOf a₂ := eq_cycleOf_of_mem_cycleFactorsFinset hc₂_mem ha₂
  have ha₁_cyc_len : (x.val.cycleOf a₁).support.card = p := by rw [← hc₁_eq]; exact hc₁_len
  have ha₂_cyc_len : (x.val.cycleOf a₂).support.card = p := by rw [← hc₂_eq]; exact hc₂_len
  have hdisj_sc : ¬ x.val.SameCycle a₁ a₂ := by
    intro hsc
    apply hcne
    rw [hc₁_eq, hc₂_eq]
    exact hsc.cycleOf_eq
  have hc₁_comm : Commute c₁ x.val := by rw [hc₁_eq]; exact cycleOf_commute x.val a₁
  have hc₁_disj_c₂ : c₁.Disjoint c₂ :=
    Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x.val hc₁_mem hc₂_mem hcne
  have ha₂_nmem_c₁ : a₂ ∉ c₁.support := by
    intro ha₂1
    rcases hc₁_disj_c₂ a₂ with h1 | h2
    · exact Equiv.Perm.mem_support.mp ha₂1 h1
    · exact Equiv.Perm.mem_support.mp ha₂ h2
  have hc₁_mem_CC : (⟨c₁, Equiv.Perm.mem_alternatingGroup.mpr hc₁_sign⟩ : alternatingGroup (Fin n)) ∈
      OMA.S_mo_191347.centralizerCenter x := by
    rw [mem_centralizerCenter_iff]
    refine ⟨commute_alt_of_commute hc₁_sign hc₁_comm, fun h hhx => ?_⟩
    have hhx_val : Commute h.val x.val := congrArg Subtype.val hhx.eq
    have hh_sign : Equiv.Perm.sign h.val = 1 := Equiv.Perm.mem_alternatingGroup.mp h.prop
    have hha₁_mem_c₁ : h.val a₁ ∈ c₁.support := by
      by_contra hnot
      have hha₁_x : h.val a₁ ∈ x.val.support := (commute_mem_support hhx_val a₁).mpr ha₁_x
      have hha₁_cyc : x.val.cycleOf (h.val a₁) ∈ x.val.cycleFactorsFinset :=
        x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr hha₁_x
      rw [hcf, Finset.mem_insert, Finset.mem_singleton] at hha₁_cyc
      have hha₁_c₂ : h.val a₁ ∈ c₂.support := by
        have hself : h.val a₁ ∈ (x.val.cycleOf (h.val a₁)).support :=
          Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hha₁_x⟩
        rcases hha₁_cyc with heq | heq
        · exfalso; rw [heq] at hself; exact hnot hself
        · rwa [← heq]
      have hha₂_c₁ : h.val a₂ ∈ c₁.support := by
        have hha₂_x : h.val a₂ ∈ x.val.support := (commute_mem_support hhx_val a₂).mpr ha₂_x
        have hha₂_cyc : x.val.cycleOf (h.val a₂) ∈ x.val.cycleFactorsFinset :=
          x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr hha₂_x
        rw [hcf, Finset.mem_insert, Finset.mem_singleton] at hha₂_cyc
        have hself : h.val a₂ ∈ (x.val.cycleOf (h.val a₂)).support :=
          Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hha₂_x⟩
        rcases hha₂_cyc with heq | heq
        · rwa [← heq]
        · exfalso
          rw [heq] at hself
          have hsc_img : x.val.SameCycle (h.val a₁) (h.val a₂) := by
            have hs1 : x.val.SameCycle a₂ (h.val a₁) := by
              rw [hc₂_eq] at hha₁_c₂
              exact (Equiv.Perm.mem_support_cycleOf_iff.mp hha₁_c₂).1
            have hs2 : x.val.SameCycle a₂ (h.val a₂) := by
              rw [hc₂_eq] at hself
              exact (Equiv.Perm.mem_support_cycleOf_iff.mp hself).1
            exact hs1.symm.trans hs2
          exact hdisj_sc ((commute_sameCycle hhx_val a₁ a₂).mp hsc_img)
      let s : Equiv.Perm (Fin n) := cycleSwap x.val a₁ a₂ p
      have hs_sign : Equiv.Perm.sign s = -1 := by
        rw [cycleSwap_sign p hdisj_sc]
        have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
        exact hodd.neg_one_pow
      have hs_comm : Commute s x.val :=
        cycleSwap_commute ha₁_x ha₂_x hdisj_sc ha₁_cyc_len ha₂_cyc_len
      let k : Equiv.Perm (Fin n) := s * h.val
      have hk_comm : Commute k x.val := hs_comm.mul_left hhx_val
      have hk_sign : Equiv.Perm.sign k = -1 := by
        dsimp only [k]
        rw [map_mul, hs_sign, hh_sign, mul_one]
      have hsc_k1 : x.val.SameCycle a₁ (k a₁) := by
        rw [hc₂_eq] at hha₁_c₂
        rw [mem_support_cycleOf_iff_exists_lt ha₂_x, ha₂_cyc_len] at hha₁_c₂
        rcases hha₁_c₂ with ⟨i, hi, hi_eq⟩
        dsimp only [k]
        rw [Equiv.Perm.coe_mul, Function.comp_apply, ← hi_eq]
        rw [cycleSwap_apply_right ha₁_x ha₂_x hdisj_sc ha₁_cyc_len ha₂_cyc_len hi]
        exact sameCycle_pow x.val a₁ i
      have hsc_k2 : x.val.SameCycle a₂ (k a₂) := by
        rw [hc₁_eq] at hha₂_c₁
        rw [mem_support_cycleOf_iff_exists_lt ha₁_x, ha₁_cyc_len] at hha₂_c₁
        rcases hha₂_c₁ with ⟨i, hi, hi_eq⟩
        dsimp only [k]
        rw [Equiv.Perm.coe_mul, Function.comp_apply, ← hi_eq]
        rw [cycleSwap_apply_left ha₁_x ha₂_x hdisj_sc ha₁_cyc_len ha₂_cyc_len hi]
        exact sameCycle_pow x.val a₂ i
      obtain ⟨r₁, hr₁⟩ := exists_nat_pow_on_cycle hk_comm hsc_k1
      obtain ⟨r₂, hr₂⟩ := exists_nat_pow_on_cycle hk_comm hsc_k2
      have hk_fix : ∀ u, u ∉ x.val.support → k u = u := by
        intro u hu
        have hu_fs : u ∈ fixedSet x.val := mem_fixedSet_iff_notMem_support.mpr hu
        have hku_fs : k u ∈ fixedSet x.val := (commute_mem_fixedSet hk_comm u).mpr hu_fs
        by_contra hne
        have h2 : 2 ≤ (fixedSet x.val).card := Finset.one_lt_card.mpr ⟨k u, hku_fs, u, hu_fs, hne⟩
        rw [card_fixedSet] at h2
        omega
      have hc₂_fix_c₁ : ∀ (r : ℕ) (u : Fin n), u ∈ c₁.support → (c₂ ^ r) u = u := by
        intro r u hu
        have huc₂ : c₂ u = u := by
          rcases hc₁_disj_c₂ u with h1 | h2
          · exfalso; exact Equiv.Perm.mem_support.mp hu h1
          · exact h2
        simpa using zpow_apply_eq_self_of_apply_eq_self huc₂ (r : ℤ)
      have hc₁_fix_c₂ : ∀ (r : ℕ) (u : Fin n), u ∈ c₂.support → (c₁ ^ r) u = u := by
        intro r u hu
        have huc₁ : c₁ u = u := by
          rcases hc₁_disj_c₂ u with h1 | h2
          · exact h1
          · exfalso; exact Equiv.Perm.mem_support.mp hu h2
        simpa using zpow_apply_eq_self_of_apply_eq_self huc₁ (r : ℤ)
      have hk_eq : k = c₁ ^ r₁ * c₂ ^ r₂ := by
        refine Equiv.Perm.ext fun u => ?_
        by_cases hu : u ∈ x.val.support
        · have hcu : x.val.cycleOf u ∈ x.val.cycleFactorsFinset :=
            x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr hu
          rw [hcf, Finset.mem_insert, Finset.mem_singleton] at hcu
          have hu_sup : u ∈ (x.val.cycleOf u).support :=
            Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hu⟩
          rcases hcu with hcu₁ | hcu₂
          · have hu1 : u ∈ c₁.support := hcu₁ ▸ hu_sup
            have hsc : x.val.SameCycle a₁ u := by
              rw [hc₁_eq] at hu1
              exact (Equiv.Perm.mem_support_cycleOf_iff.mp hu1).1
            rw [hr₁ u hsc, Equiv.Perm.coe_mul, Function.comp_apply, hc₂_fix_c₁ r₂ u hu1,
              ← zpow_natCast, ← zpow_natCast, hc₁_eq, cycleOf_zpow_apply_of_sameCycle x.val a₁ r₁ hsc]
          · have hu2 : u ∈ c₂.support := hcu₂ ▸ hu_sup
            have hsc : x.val.SameCycle a₂ u := by
              rw [hc₂_eq] at hu2
              exact (Equiv.Perm.mem_support_cycleOf_iff.mp hu2).1
            rw [hr₂ u hsc, Equiv.Perm.coe_mul, Function.comp_apply, hc₂_eq]
            simp only [← zpow_natCast]
            rw [cycleOf_zpow_apply_of_sameCycle x.val a₂ r₂ hsc]
            have hxr₂_in : (x.val ^ (r₂ : ℤ)) u ∈ c₂.support := by
              rw [hc₂_eq, zpow_natCast, Equiv.Perm.mem_support_cycleOf_iff]
              exact ⟨hsc.trans (sameCycle_pow x.val u r₂), ha₂_x⟩
            have hfix_r1 := hc₁_fix_c₂ r₁ ((x.val ^ (r₂ : ℤ)) u) hxr₂_in
            rw [← zpow_natCast] at hfix_r1
            exact hfix_r1.symm
        · have huc₁ : c₁ u = u := by
            by_contra hne
            exact hu (mem_support_of_mem_cycleFactorsFinset hc₁_mem (Equiv.Perm.mem_support.mpr hne))
          have huc₂ : c₂ u = u := by
            by_contra hne
            exact hu (mem_support_of_mem_cycleFactorsFinset hc₂_mem (Equiv.Perm.mem_support.mpr hne))
          rw [hk_fix u hu, Equiv.Perm.coe_mul, Function.comp_apply]
          have hc2u : (c₂ ^ r₂) u = u := by simpa using zpow_apply_eq_self_of_apply_eq_self huc₂ (r₂ : ℤ)
          have hc1u : (c₁ ^ r₁) u = u := by simpa using zpow_apply_eq_self_of_apply_eq_self huc₁ (r₁ : ℤ)
          rw [hc2u, hc1u]
      have hk_sign1 : Equiv.Perm.sign k = 1 := by
        rw [hk_eq, map_mul, map_pow, map_pow, hc₁_sign, hc₂_sign, one_pow, one_pow, mul_one]
      rw [hk_sign] at hk_sign1
      exact absurd hk_sign1 (by decide)
    have hsc_h1 : x.val.SameCycle a₁ (h.val a₁) := by
      rw [hc₁_eq] at hha₁_mem_c₁
      exact (Equiv.Perm.mem_support_cycleOf_iff.mp hha₁_mem_c₁).1
    obtain ⟨r, hr⟩ := exists_nat_pow_on_cycle hhx_val hsc_h1
    refine Subtype.ext ?_
    change h.val * c₁ = c₁ * h.val
    refine Equiv.Perm.ext fun u => ?_
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hu : u ∈ c₁.support
    · have hsc_u : x.val.SameCycle a₁ u := by
        rw [hc₁_eq] at hu
        exact (Equiv.Perm.mem_support_cycleOf_iff.mp hu).1
      have hc₁u_mem : c₁ u ∈ c₁.support := by
        rw [Equiv.Perm.mem_support] at hu ⊢
        intro heq
        exact hu (c₁.injective heq)
      have hsc_cu : x.val.SameCycle a₁ (c₁ u) := by
        have hc₁u_mem' : c₁ u ∈ (x.val.cycleOf a₁).support := hc₁_eq ▸ hc₁u_mem
        exact (Equiv.Perm.mem_support_cycleOf_iff.mp hc₁u_mem').1
      rw [hr u hsc_u, hr (c₁ u) hsc_cu, ← zpow_natCast,
        ← cycleOf_zpow_apply_of_sameCycle x.val a₁ r hsc_u,
        ← cycleOf_zpow_apply_of_sameCycle x.val a₁ r hsc_cu, ← hc₁_eq]
      have hcomm_cr : Commute (c₁ ^ (r : ℤ)) c₁ := Commute.zpow_self c₁ r
      simpa [Equiv.Perm.coe_mul, Function.comp_apply] using Equiv.Perm.ext_iff.mp hcomm_cr.eq u
    · have hc₁u : c₁ u = u := by simpa [Equiv.Perm.mem_support] using hu
      have hhu : h.val u ∉ c₁.support := by
        intro hmem
        have hsc_img : x.val.SameCycle (h.val a₁) (h.val u) := by
          have hs1 : x.val.SameCycle a₁ (h.val a₁) := hsc_h1
          have hs2 : x.val.SameCycle a₁ (h.val u) := by
            rw [hc₁_eq] at hmem
            exact (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
          exact hs1.symm.trans hs2
        have hsc_au : x.val.SameCycle a₁ u := (commute_sameCycle hhx_val a₁ u).mp hsc_img
        apply hu
        rw [hc₁_eq, Equiv.Perm.mem_support_cycleOf_iff]
        exact ⟨hsc_au, ha₁_x⟩
      have hc₁hu : c₁ (h.val u) = h.val u := by simpa [Equiv.Perm.mem_support] using hhu
      rw [hc₁u, hc₁hu]
  rw [hCC, Subgroup.mem_zpowers_iff] at hc₁_mem_CC
  rcases hc₁_mem_CC with ⟨k, hk⟩
  have hk_val : x.val ^ k = c₁ := by
    have := congrArg Subtype.val hk
    simpa [Subgroup.coe_zpow] using this
  have hka₂ : (x.val ^ k) a₂ = a₂ := by
    rw [hk_val]
    simpa [Equiv.Perm.mem_support] using ha₂_nmem_c₁
  have hdvd : (p : ℤ) ∣ k := by
    rw [← ha₂_cyc_len, ← cycle_zpow_apply_eq_self_iff (hc₂_eq ▸ hc₂_cyc) (hc₂_eq ▸ ha₂),
      cycleOf_zpow_apply_of_sameCycle x.val a₂ k Equiv.Perm.SameCycle.rfl]
    exact hka₂
  have hord_val : orderOf x.val = p := by rw [← hord]; exact Subgroup.orderOf_coe x
  have hpow1 : x.val ^ k = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hord_val]
    exact hdvd
  rw [hk_val] at hpow1
  have hc₁_ne1 : c₁ ≠ 1 := by
    intro h1
    rw [h1] at hc₁_len
    simp at hc₁_len
    have := hp.two_le
    omega
  exact hc₁_ne1 hpow1

private lemma alternating_forward_ex2 {n p : ℕ} (x : alternatingGroup (Fin n))
    (_hp : Nat.Prime p) (_hp2 : p ≠ 2) (_hord : orderOf x = p) (hm1 : x.val.cycleType.card = 1)
    (hf3 : OMA.S_mo_191347.fixedCount x.val = 3) :
    OMA.S_mo_191347.centralizerCenter x ≠ Subgroup.zpowers x := by
  intro hCC
  have hcard_fs : (fixedSet x.val).card = 3 := by rw [card_fixedSet]; exact hf3
  rcases Finset.card_eq_three.mp hcard_fs with ⟨u, v, w, huv, huw, hvw, hfs⟩
  have hu_fix : x.val u = u := mem_fixedSet_iff.mp (hfs ▸ Finset.mem_insert_self u _)
  have hv_fix : x.val v = v :=
    mem_fixedSet_iff.mp (hfs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
  have hw_fix : x.val w = w :=
    mem_fixedSet_iff.mp (hfs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
  let g₀ : Equiv.Perm (Fin n) := Equiv.swap u v * Equiv.swap v w
  have hg₀_sign : Equiv.Perm.sign g₀ = 1 := by
    dsimp only [g₀]
    rw [map_mul, Equiv.Perm.sign_swap huv, Equiv.Perm.sign_swap hvw]
    decide
  have hg₀_comm_x : Commute g₀ x.val :=
    (swap_commute_of_mem_fixedSet hu_fix hv_fix).mul_left (swap_commute_of_mem_fixedSet hv_fix hw_fix)
  have hg₀_u : g₀ u = v := by
    dsimp only [g₀]
    rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne huv huw,
      Equiv.swap_apply_left]
  have hg₀_v : g₀ v = w := by
    dsimp only [g₀]
    rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
  have hg₀_w : g₀ w = u := by
    dsimp only [g₀]
    rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hg₀_sup : ∀ a ∈ x.val.support, g₀ a = a := fun a ha => by
    have ha_nmem : a ∉ fixedSet x.val := by rwa [mem_fixedSet_iff_notMem_support, not_not]
    rw [hfs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at ha_nmem
    dsimp only [g₀]
    rw [Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne ha_nmem.2.1 ha_nmem.2.2,
      Equiv.swap_apply_of_ne_of_ne ha_nmem.1 ha_nmem.2.1]
  have hg₀_mem : (⟨g₀, Equiv.Perm.mem_alternatingGroup.mpr hg₀_sign⟩ : alternatingGroup (Fin n)) ∈
      OMA.S_mo_191347.centralizerCenter x := by
    rw [mem_centralizerCenter_iff]
    refine ⟨commute_alt_of_commute hg₀_sign hg₀_comm_x, fun h hhx => ?_⟩
    have hhx_val : Commute h.val x.val := congrArg Subtype.val hhx.eq
    have hh_sign : Equiv.Perm.sign h.val = 1 := Equiv.Perm.mem_alternatingGroup.mp h.prop
    have hx_sign : Equiv.Perm.sign x.val = 1 := Equiv.Perm.mem_alternatingGroup.mp x.prop
    have hcard_cf : x.val.cycleFactorsFinset.card = 1 := by
      rwa [Equiv.Perm.cycleType_def, Multiset.card_map] at hm1
    rcases Finset.card_eq_one.mp hcard_cf with ⟨c₀, hc₀⟩
    have hc₀_mem : c₀ ∈ x.val.cycleFactorsFinset := hc₀ ▸ Finset.mem_singleton_self c₀
    have hc₀_cyc : c₀.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₀_mem).1
    rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc₀_cyc.two_le_card_support) with ⟨a₀, ha₀⟩
    have ha₀_x : a₀ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₀_mem ha₀
    have hsc_ha₀ : x.val.SameCycle a₀ (h.val a₀) := by
      have hha₀_x : h.val a₀ ∈ x.val.support := (commute_mem_support hhx_val a₀).mpr ha₀_x
      have h1 : x.val.cycleOf a₀ = c₀ := by
        have := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha₀_x
        rwa [hc₀, Finset.mem_singleton] at this
      have h2 : x.val.cycleOf (h.val a₀) = c₀ := by
        have := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr hha₀_x
        rwa [hc₀, Finset.mem_singleton] at this
      have hself : h.val a₀ ∈ (x.val.cycleOf a₀).support := by
        rw [h1, ← h2]
        exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hha₀_x⟩
      exact (Equiv.Perm.mem_support_cycleOf_iff.mp hself).1
    obtain ⟨r, hr⟩ := exists_nat_pow_on_cycle hhx_val hsc_ha₀
    let h_fix : Equiv.Perm (Fin n) := (x.val ^ r)⁻¹ * h.val
    have hh_fix_sign : Equiv.Perm.sign h_fix = 1 := by
      dsimp only [h_fix]
      rw [map_mul, map_inv, map_pow, hx_sign, one_pow, inv_one, one_mul, hh_sign]
    have hh_fix_comm_x : Commute h_fix x.val :=
      ((Commute.refl x.val).pow_left r).inv_left.mul_left hhx_val
    have hh_fix_sup : ∀ a ∈ x.val.support, h_fix a = a := by
      intro a ha
      have ha_cyc : x.val.cycleOf a = c₀ := by
        have := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
        rwa [hc₀, Finset.mem_singleton] at this
      have ha₀_cyc : x.val.cycleOf a₀ = c₀ := by
        have := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha₀_x
        rwa [hc₀, Finset.mem_singleton] at this
      have ha_mem : a ∈ (x.val.cycleOf a₀).support := by
        rw [ha₀_cyc, ← ha_cyc]
        exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, ha⟩
      have hsc_a : x.val.SameCycle a₀ a := (Equiv.Perm.mem_support_cycleOf_iff.mp ha_mem).1
      dsimp only [h_fix]
      rw [Equiv.Perm.coe_mul, Function.comp_apply, hr a hsc_a]
      simp
    have hhu_mem : h_fix u ∈ ({u, v, w} : Finset (Fin n)) := by
      rw [← hfs]
      exact (commute_mem_fixedSet hh_fix_comm_x u).mpr (hfs ▸ Finset.mem_insert_self u _)
    have hhv_mem : h_fix v ∈ ({u, v, w} : Finset (Fin n)) := by
      rw [← hfs]
      exact (commute_mem_fixedSet hh_fix_comm_x v).mpr
        (hfs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
    have hhw_mem : h_fix w ∈ ({u, v, w} : Finset (Fin n)) := by
      rw [← hfs]
      exact (commute_mem_fixedSet hh_fix_comm_x w).mpr
        (hfs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
    have h_or3 : ∀ t ∈ ({u, v, w} : Finset (Fin n)), t = u ∨ t = v ∨ t = w := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      tauto
    have hpt : ∀ (q : Equiv.Perm (Fin n)),
        q u = h_fix u → q v = h_fix v → q w = h_fix w →
        (∀ a ∈ x.val.support, q a = a) → h_fix = q := by
      intro q hqu hqv hqw hqs
      refine Equiv.Perm.ext fun a => ?_
      by_cases ha : a ∈ x.val.support
      · rw [hh_fix_sup a ha, hqs a ha]
      · have hafs : a ∈ ({u, v, w} : Finset (Fin n)) := by
          rw [← hfs]; exact mem_fixedSet_iff_notMem_support.mpr ha
        rcases h_or3 a hafs with rfl | rfl | rfl <;> simp [hqu, hqv, hqw]
    have hsc_contra : ∀ (q : Equiv.Perm (Fin n)), Equiv.Perm.sign q = -1 → h_fix = q → False := by
      intro q hqs hqe
      rw [hqe, hqs] at hh_fix_sign
      exact absurd hh_fix_sign (by decide)
    have hh_fix_cases : h_fix = 1 ∨ h_fix = g₀ ∨ h_fix = Equiv.swap v w * Equiv.swap u v := by
      rcases h_or3 _ hhu_mem with hu1 | hu1 | hu1 <;>
        rcases h_or3 _ hhv_mem with hv1 | hv1 | hv1 <;>
        rcases h_or3 _ hhw_mem with hw1 | hw1 | hw1
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
      · exfalso; exact huw (h_fix.injective (hu1.trans hw1.symm))
      · exfalso; exact hvw (h_fix.injective (hv1.trans hw1.symm))
      · left; exact hpt 1 hu1.symm hv1.symm hw1.symm (fun _ _ => rfl)
      · exfalso; exact huw (h_fix.injective (hu1.trans hw1.symm))
      · exfalso
        refine hsc_contra (Equiv.swap v w) (Equiv.Perm.sign_swap hvw) (hpt _ ?_ ?_ ?_ ?_)
        · rw [hu1, Equiv.swap_apply_of_ne_of_ne huv huw]
        · rw [hv1, Equiv.swap_apply_left]
        · rw [hw1, Equiv.swap_apply_right]
        · intro a ha
          have hafs : a ∉ ({u, v, w} : Finset (Fin n)) := by
            rw [← hfs]; exact fun hm => (mem_fixedSet_iff_notMem_support.mp hm) ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hafs
          exact Equiv.swap_apply_of_ne_of_ne hafs.2.1 hafs.2.2
      · exfalso; exact hvw (h_fix.injective (hv1.trans hw1.symm))
      · exfalso; exact hvw (h_fix.injective (hv1.trans hw1.symm))
      · exfalso; exact huw (h_fix.injective (hu1.trans hw1.symm))
      · exfalso
        refine hsc_contra (Equiv.swap u v) (Equiv.Perm.sign_swap huv) (hpt _ ?_ ?_ ?_ ?_)
        · rw [hu1, Equiv.swap_apply_left]
        · rw [hv1, Equiv.swap_apply_right]
        · rw [hw1, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
        · intro a ha
          have hafs : a ∉ ({u, v, w} : Finset (Fin n)) := by
            rw [← hfs]; exact fun hm => (mem_fixedSet_iff_notMem_support.mp hm) ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hafs
          exact Equiv.swap_apply_of_ne_of_ne hafs.1 hafs.2.1
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
      · right; left
        refine hpt g₀ ?_ ?_ ?_ hg₀_sup
        · rw [hu1, hg₀_u]
        · rw [hv1, hg₀_v]
        · rw [hw1, hg₀_w]
      · exfalso; exact huw (h_fix.injective (hu1.trans hw1.symm))
      · exfalso; exact hvw (h_fix.injective (hv1.trans hw1.symm))
      · exfalso; exact hvw (h_fix.injective (hv1.trans hw1.symm))
      · right; right
        refine hpt (Equiv.swap v w * Equiv.swap u v) ?_ ?_ ?_ ?_
        · rw [hu1, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_left]
        · rw [hv1, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne huv huw]
        · rw [hw1, Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm, Equiv.swap_apply_right]
        · intro a ha
          have hafs : a ∉ ({u, v, w} : Finset (Fin n)) := by
            rw [← hfs]; exact fun hm => (mem_fixedSet_iff_notMem_support.mp hm) ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hafs
          rw [Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hafs.1 hafs.2.1,
            Equiv.swap_apply_of_ne_of_ne hafs.2.1 hafs.2.2]
      · exfalso; exact huw (h_fix.injective (hu1.trans hw1.symm))
      · exfalso
        refine hsc_contra (Equiv.swap u w) (Equiv.Perm.sign_swap huw) (hpt _ ?_ ?_ ?_ ?_)
        · rw [hu1, Equiv.swap_apply_left]
        · rw [hv1, Equiv.swap_apply_of_ne_of_ne huv.symm hvw]
        · rw [hw1, Equiv.swap_apply_right]
        · intro a ha
          have hafs : a ∉ ({u, v, w} : Finset (Fin n)) := by
            rw [← hfs]; exact fun hm => (mem_fixedSet_iff_notMem_support.mp hm) ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hafs
          exact Equiv.swap_apply_of_ne_of_ne hafs.1 hafs.2.2
      · exfalso; exact hvw (h_fix.injective (hv1.trans hw1.symm))
      · exfalso; exact huw (h_fix.injective (hu1.trans hw1.symm))
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
      · exfalso; exact huv (h_fix.injective (hu1.trans hv1.symm))
    have hcomm_hfix_g₀ : Commute h_fix g₀ := by
      rcases hh_fix_cases with heq | heq | heq
      · rw [heq]; exact Commute.one_left g₀
      · rw [heq]
      · rw [heq]
        dsimp only [g₀]
        refine Equiv.Perm.ext fun a => ?_
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases ha : a ∈ ({u, v, w} : Finset (Fin n))
        · rcases h_or3 a ha with rfl | rfl | rfl <;>
            simp [Equiv.swap_apply_of_ne_of_ne, huv, huw, huw.symm, hvw.symm]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          simp [Equiv.swap_apply_of_ne_of_ne, ha.1, ha.2.1, ha.2.2]
    have hcomm_xr_g₀ : Commute (x.val ^ r) g₀ := (hg₀_comm_x.symm.pow_left r)
    have hh_eq : h.val = x.val ^ r * h_fix := by
      dsimp only [h_fix]
      simp
    refine Subtype.ext ?_
    change h.val * g₀ = g₀ * h.val
    rw [hh_eq]
    exact (hcomm_xr_g₀.mul_left hcomm_hfix_g₀).eq
  rw [hCC, Subgroup.mem_zpowers_iff] at hg₀_mem
  rcases hg₀_mem with ⟨k, hk⟩
  have hk_val : x.val ^ k = g₀ := by
    have := congrArg Subtype.val hk
    simpa [Subgroup.coe_zpow] using this
  have hku : (x.val ^ k) u = u := zpow_apply_eq_self_of_apply_eq_self hu_fix k
  rw [hk_val, hg₀_u] at hku
  exact huv hku.symm

private lemma alternating_case (n p : ℕ) (x : alternatingGroup (Fin n))
    (hp : Nat.Prime p) (hord : orderOf x = p) :
    let m := x.val.cycleType.card
    let f := OMA.S_mo_191347.fixedCount x.val
    OMA.S_mo_191347.centralizerCenter x = Subgroup.zpowers x ↔
      ¬ (m = 2 ∧ f ≤ 1) ∧ ¬ (p ≠ 2 ∧ m = 1 ∧ f = 3) := by
  dsimp only
  constructor
  · intro hCC
    refine ⟨?_, ?_⟩
    · rintro ⟨hm2, hf1⟩
      by_cases hp2 : p = 2
      · subst hp2
        exact alternating_forward_ex1_p2 x hord hm2 hf1 hCC
      · exact alternating_forward_ex1_odd x hp hp2 hord hm2 hf1 hCC
    · rintro ⟨hp2, hm1, hf3⟩
      exact alternating_forward_ex2 x hp hp2 hord hm1 hf3 hCC
  · rintro ⟨h_ex1, h_ex2⟩
    rw [centralizerCenter_eq_zpowers_iff]
    intro g hgx hcomm
    have hgx_val : Commute g.val x.val := congrArg Subtype.val hgx.eq
    have hg_sign : Equiv.Perm.sign g.val = 1 := Equiv.Perm.mem_alternatingGroup.mp g.prop
    have hx_sign : Equiv.Perm.sign x.val = 1 := Equiv.Perm.mem_alternatingGroup.mp x.prop
    have hlen := prime_order_cycleFactors_len x hp hord
    have hnonempty := prime_order_cycleFactors_nonempty x hp hord
    have hm_eq : x.val.cycleType.card = x.val.cycleFactorsFinset.card := by
      rw [Equiv.Perm.cycleType_def, Multiset.card_map]
      rfl
    have hcyc_len : ∀ a ∈ x.val.support, (x.val.cycleOf a).support.card = p := fun a ha =>
      hlen _ (x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha)
    have hg_sc : ∀ a ∈ x.val.support, x.val.SameCycle a (g.val a) := by
      intro a ha
      by_cases hm1 : x.val.cycleFactorsFinset.card = 1
      · rcases Finset.card_eq_one.mp hm1 with ⟨c₀, hc₀⟩
        have hga_x : g.val a ∈ x.val.support := (commute_mem_support hgx_val a).mpr ha
        have h1 : x.val.cycleOf a = c₀ := by
          have := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
          rwa [hc₀, Finset.mem_singleton] at this
        have h2 : x.val.cycleOf (g.val a) = c₀ := by
          have := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr hga_x
          rwa [hc₀, Finset.mem_singleton] at this
        have hmem : g.val a ∈ (x.val.cycleOf a).support := by
          rw [h1, ← h2]
          exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hga_x⟩
        exact (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
      · by_cases hp2 : p = 2
        · subst hp2
          have heven := prime_order_even_cards_of_two x hord
          have hm_ge2 : 2 ≤ x.val.cycleFactorsFinset.card := by
            obtain ⟨t, ht⟩ := heven
            have := Finset.card_pos.mpr hnonempty
            omega
          by_cases hf2 : 2 ≤ (fixedSet x.val).card
          · rcases Finset.one_lt_card.mp (by omega : 1 < (fixedSet x.val).card) with ⟨u, hu, v, hv, huv⟩
            have hu_fix : x.val u = u := mem_fixedSet_iff.mp hu
            have hv_fix : x.val v = v := mem_fixedSet_iff.mp hv
            let c₁ := x.val.cycleOf a
            have hc₁_mem : c₁ ∈ x.val.cycleFactorsFinset := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
            have hc₁_cyc : c₁.IsCycle := isCycle_cycleOf_of_mem_support ha
            have hc₁_sign : Equiv.Perm.sign c₁ = -1 := by
              rw [hc₁_cyc.sign, hcyc_len a ha]
              decide
            let h := c₁ * Equiv.swap u v
            have hh_sign : Equiv.Perm.sign h = 1 := by
              dsimp only [h]
              rw [map_mul, hc₁_sign, Equiv.Perm.sign_swap huv]
              decide
            have hh_comm_x : Commute h x.val :=
              (cycleOf_commute x.val a).mul_left (swap_commute_of_mem_fixedSet hu_fix hv_fix)
            have hh_comm_g : Commute h g.val :=
              congrArg Subtype.val (hcomm _ (commute_alt_of_commute hh_sign hh_comm_x)).eq
            have hau : a ≠ u := fun e => (mem_fixedSet_iff_notMem_support.mp hu) (e ▸ ha)
            have hav : a ≠ v := fun e => (mem_fixedSet_iff_notMem_support.mp hv) (e ▸ ha)
            have hga_x : g.val a ∈ x.val.support := (commute_mem_support hgx_val a).mpr ha
            have hgau : g.val a ≠ u := fun e => (mem_fixedSet_iff_notMem_support.mp hu) (e ▸ hga_x)
            have hgav : g.val a ≠ v := fun e => (mem_fixedSet_iff_notMem_support.mp hv) (e ▸ hga_x)
            have hha : h a = x.val a := by
              dsimp only [h]
              rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hau hav]
              exact Equiv.Perm.SameCycle.cycleOf_apply Equiv.Perm.SameCycle.rfl
            have hhga : h (g.val a) = c₁ (g.val a) := by
              dsimp only [h]
              rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hgau hgav]
            have hc₁ga : c₁ (g.val a) = x.val (g.val a) := by
              rw [← hhga, commute_apply hh_comm_g a, hha, commute_apply hgx_val a]
            have hmem : g.val a ∈ c₁.support := by
              rw [Equiv.Perm.mem_support, hc₁ga]
              exact Equiv.Perm.mem_support.mp hga_x
            exact (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
          · have hm_ne2 : x.val.cycleFactorsFinset.card ≠ 2 := by
              intro hm2
              apply h_ex1
              refine ⟨hm_eq.trans hm2, ?_⟩
              rw [← card_fixedSet]
              omega
            have hm_ge4 : 4 ≤ x.val.cycleFactorsFinset.card := by
              obtain ⟨t, ht⟩ := heven
              omega
            let c₁ := x.val.cycleOf a
            have hc₁_mem : c₁ ∈ x.val.cycleFactorsFinset := x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
            have hc₁_cyc : c₁.IsCycle := isCycle_cycleOf_of_mem_support ha
            have hc₁_sign : Equiv.Perm.sign c₁ = -1 := by
              rw [hc₁_cyc.sign, hcyc_len a ha]
              decide
            have her_card : 1 < (x.val.cycleFactorsFinset.erase c₁).card := by
              rw [Finset.card_erase_of_mem hc₁_mem]
              omega
            rcases Finset.one_lt_card.mp her_card with ⟨c₂, hc₂_er, c₃, hc₃_er, hc₂₃⟩
            have hc₂_mem : c₂ ∈ x.val.cycleFactorsFinset := (Finset.mem_erase.mp hc₂_er).2
            have hc₃_mem : c₃ ∈ x.val.cycleFactorsFinset := (Finset.mem_erase.mp hc₃_er).2
            have hc₁₂ : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₂_er).1.symm
            have hc₁₃ : c₁ ≠ c₃ := (Finset.mem_erase.mp hc₃_er).1.symm
            have hc₂_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂_mem).1
            have hc₃_cyc : c₃.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₃_mem).1
            have hc₂_sign : Equiv.Perm.sign c₂ = -1 := by
              rw [hc₂_cyc.sign, hlen c₂ hc₂_mem]
              decide
            have hc₃_sign : Equiv.Perm.sign c₃ = -1 := by
              rw [hc₃_cyc.sign, hlen c₃ hc₃_mem]
              decide
            have hdisj₁₂ : c₁.Disjoint c₂ :=
              Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x.val hc₁_mem hc₂_mem hc₁₂
            have hdisj₁₃ : c₁.Disjoint c₃ :=
              Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x.val hc₁_mem hc₃_mem hc₁₃
            have hdisj₂₃ : c₂.Disjoint c₃ :=
              Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x.val hc₂_mem hc₃_mem hc₂₃
            have ha_nmem_c : ∀ {c : Equiv.Perm (Fin n)}, c₁.Disjoint c → c a = a := fun hd => by
              have hac₁ : a ∈ c₁.support :=
                Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, ha⟩
              rcases hd a with h1 | h2
              · exfalso; exact Equiv.Perm.mem_support.mp hac₁ h1
              · exact h2
            have hc_comm_x : ∀ c ∈ x.val.cycleFactorsFinset, Commute c x.val := by
              intro c hc
              rcases Finset.card_pos.mp (by rw [hlen c hc]; exact hp.pos) with ⟨u, hu⟩
              rw [eq_cycleOf_of_mem_cycleFactorsFinset hc hu]
              exact cycleOf_commute x.val u
            have hstep : ∀ {c : Equiv.Perm (Fin n)}, c ∈ x.val.cycleFactorsFinset → c₁ ≠ c →
                Equiv.Perm.sign c = -1 → g.val a ∈ c₁.support ∨ g.val a ∈ c.support := by
              intro c hc hne hcsign
              let h := c₁ * c
              have hh_sign : Equiv.Perm.sign h = 1 := by
                dsimp only [h]
                rw [map_mul, hc₁_sign, hcsign]
                decide
              have hh_comm_x : Commute h x.val :=
                (cycleOf_commute x.val a).mul_left (hc_comm_x c hc)
              have hh_comm_g : Commute h g.val :=
                congrArg Subtype.val (hcomm _ (commute_alt_of_commute hh_sign hh_comm_x)).eq
              have hd : c₁.Disjoint c :=
                Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x.val hc₁_mem hc hne
              have hha : h a = x.val a := by
                dsimp only [h]
                rw [Equiv.Perm.coe_mul, Function.comp_apply, ha_nmem_c hd]
                exact Equiv.Perm.SameCycle.cycleOf_apply Equiv.Perm.SameCycle.rfl
              have hhga : h (g.val a) = x.val (g.val a) := by
                rw [commute_apply hh_comm_g a, hha, commute_apply hgx_val a]
              have hga_x : g.val a ∈ x.val.support := (commute_mem_support hgx_val a).mpr ha
              have hhga_ne : h (g.val a) ≠ g.val a := by
                rw [hhga]
                exact Equiv.Perm.mem_support.mp hga_x
              by_cases hmem1 : g.val a ∈ c₁.support
              · exact Or.inl hmem1
              · right
                rw [Equiv.Perm.mem_support]
                intro hfix
                apply hhga_ne
                dsimp only [h]
                rw [Equiv.Perm.coe_mul, Function.comp_apply, hfix]
                simpa [Equiv.Perm.mem_support] using hmem1
            rcases hstep hc₂_mem hc₁₂ hc₂_sign with h1 | h2
            · exact (Equiv.Perm.mem_support_cycleOf_iff.mp h1).1
            · rcases hstep hc₃_mem hc₁₃ hc₃_sign with h1 | h3
              · exact (Equiv.Perm.mem_support_cycleOf_iff.mp h1).1
              · exfalso
                rcases hdisj₂₃ (g.val a) with heq2 | heq3
                · exact Equiv.Perm.mem_support.mp h2 heq2
                · exact Equiv.Perm.mem_support.mp h3 heq3
        · have hca_mem : x.val.cycleOf a ∈ x.val.cycleFactorsFinset :=
            x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
          have hca_sign : Equiv.Perm.sign (x.val.cycleOf a) = 1 :=
            prime_order_cycle_sign_of_odd x hp hp2 hord hca_mem
          have hca_comm_g : Commute (x.val.cycleOf a) g.val :=
            congrArg Subtype.val (hcomm _ (commute_alt_of_commute hca_sign (cycleOf_commute x.val a))).eq
          exact sameCycle_of_commute_cycleOf hgx_val ha hca_comm_g.symm
    have hk_exists : ∃ k : ℕ, ∀ a ∈ x.val.support, g.val a = (x.val ^ k) a := by
      rcases hnonempty with ⟨c₀, hc₀⟩
      have hc₀_cyc : c₀.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₀).1
      rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc₀_cyc.two_le_card_support) with ⟨a₀, ha₀⟩
      have ha₀_x : a₀ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₀ ha₀
      obtain ⟨k, hk⟩ := exists_nat_pow_on_cycle hgx_val (hg_sc a₀ ha₀_x)
      refine ⟨k, fun a ha => ?_⟩
      by_cases hsc : x.val.SameCycle a₀ a
      · exact hk a hsc
      · have hca₀_mem : x.val.cycleOf a₀ ∈ x.val.cycleFactorsFinset :=
          x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha₀_x
        have hca_mem : x.val.cycleOf a ∈ x.val.cycleFactorsFinset :=
          x.val.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
        have hne_c : x.val.cycleOf a₀ ≠ x.val.cycleOf a := fun heq => by
          apply hsc
          have ha_sup : a ∈ (x.val.cycleOf a₀).support := by
            rw [heq]
            exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, ha⟩
          exact (Equiv.Perm.mem_support_cycleOf_iff.mp ha_sup).1
        have hm_ge2 : 2 ≤ x.val.cycleFactorsFinset.card :=
          Finset.one_lt_card.mpr ⟨_, hca₀_mem, _, hca_mem, hne_c⟩
        have hLa₀ : (x.val.cycleOf a₀).support.card = p := hcyc_len a₀ ha₀_x
        have hLa : (x.val.cycleOf a).support.card = p := hcyc_len a ha
        have hexists_h : ∃ h : alternatingGroup (Fin n), Commute h x ∧ h.val a₀ = a := by
          by_cases hp2 : p = 2
          · subst hp2
            let h₀ := cycleSwap x.val a₀ a 2
            have hh₀_sign : Equiv.Perm.sign h₀ = 1 := by
              rw [cycleSwap_sign 2 hsc]; decide
            have hh₀_comm : Commute h₀ x.val := cycleSwap_commute ha₀_x ha hsc hLa₀ hLa
            have hh₀_a : h₀ a₀ = a := cycleSwap_apply_self_left ha₀_x ha hsc hLa₀ hLa (by decide : 0 < 2)
            exact ⟨⟨h₀, Equiv.Perm.mem_alternatingGroup.mpr hh₀_sign⟩,
              commute_alt_of_commute hh₀_sign hh₀_comm, hh₀_a⟩
          · have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
            by_cases hf2 : 2 ≤ (fixedSet x.val).card
            · rcases Finset.one_lt_card.mp (by omega : 1 < (fixedSet x.val).card) with ⟨u, hu, v, hv, huv⟩
              have hu_fix : x.val u = u := mem_fixedSet_iff.mp hu
              have hv_fix : x.val v = v := mem_fixedSet_iff.mp hv
              let h₀ := cycleSwap x.val a₀ a p * Equiv.swap u v
              have hh₀_sign : Equiv.Perm.sign h₀ = 1 := by
                dsimp only [h₀]
                rw [map_mul, cycleSwap_sign p hsc, hodd.neg_one_pow, Equiv.Perm.sign_swap huv]
                decide
              have hh₀_comm : Commute h₀ x.val :=
                (cycleSwap_commute ha₀_x ha hsc hLa₀ hLa).mul_left
                  (swap_commute_of_mem_fixedSet hu_fix hv_fix)
              have ha₀u : a₀ ≠ u := fun e => (mem_fixedSet_iff_notMem_support.mp hu) (e ▸ ha₀_x)
              have ha₀v : a₀ ≠ v := fun e => (mem_fixedSet_iff_notMem_support.mp hv) (e ▸ ha₀_x)
              have hh₀_a : h₀ a₀ = a := by
                dsimp only [h₀]
                rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha₀u ha₀v]
                exact cycleSwap_apply_self_left ha₀_x ha hsc hLa₀ hLa hp.pos
              exact ⟨⟨h₀, Equiv.Perm.mem_alternatingGroup.mpr hh₀_sign⟩,
                commute_alt_of_commute hh₀_sign hh₀_comm, hh₀_a⟩
            · have hm_ne2 : x.val.cycleFactorsFinset.card ≠ 2 := by
                intro hm2
                apply h_ex1
                refine ⟨hm_eq.trans hm2, ?_⟩
                rw [← card_fixedSet]
                omega
              have hm_ge3 : 3 ≤ x.val.cycleFactorsFinset.card := by omega
              let rest := (x.val.cycleFactorsFinset.erase (x.val.cycleOf a₀)).erase (x.val.cycleOf a)
              have hrest_pos : 0 < rest.card := by
                have h1 : (x.val.cycleFactorsFinset.erase (x.val.cycleOf a₀)).card =
                    x.val.cycleFactorsFinset.card - 1 := Finset.card_erase_of_mem hca₀_mem
                have hca_in : x.val.cycleOf a ∈ x.val.cycleFactorsFinset.erase (x.val.cycleOf a₀) :=
                  Finset.mem_erase.mpr ⟨hne_c.symm, hca_mem⟩
                have h2 : rest.card = (x.val.cycleFactorsFinset.erase (x.val.cycleOf a₀)).card - 1 :=
                  Finset.card_erase_of_mem hca_in
                omega
              rcases Finset.card_pos.mp hrest_pos with ⟨c₃, hc₃_rest⟩
              have hc₃_er : c₃ ∈ x.val.cycleFactorsFinset.erase (x.val.cycleOf a₀) :=
                (Finset.mem_erase.mp hc₃_rest).2
              have hc₃_mem : c₃ ∈ x.val.cycleFactorsFinset := (Finset.mem_erase.mp hc₃_er).2
              have hc₃_ne1 : c₃ ≠ x.val.cycleOf a₀ := (Finset.mem_erase.mp hc₃_er).1
              have hc₃_ne2 : c₃ ≠ x.val.cycleOf a := (Finset.mem_erase.mp hc₃_rest).1
              have hc₃_cyc : c₃.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₃_mem).1
              rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc₃_cyc.two_le_card_support) with ⟨a₃, ha₃⟩
              have ha₃_x : a₃ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₃_mem ha₃
              have hc₃_eq : c₃ = x.val.cycleOf a₃ := eq_cycleOf_of_mem_cycleFactorsFinset hc₃_mem ha₃
              have hLa₃ : (x.val.cycleOf a₃).support.card = p := hcyc_len a₃ ha₃_x
              have hsc_a_a₃ : ¬ x.val.SameCycle a a₃ := fun h =>
                hc₃_ne2 (by rw [hc₃_eq]; exact h.cycleOf_eq.symm)
              have hsc_a₀_a₃ : ¬ x.val.SameCycle a₀ a₃ := fun h =>
                hc₃_ne1 (by rw [hc₃_eq]; exact h.cycleOf_eq.symm)
              let h₀ := cycleSwap x.val a₀ a p * cycleSwap x.val a a₃ p
              have hh₀_sign : Equiv.Perm.sign h₀ = 1 := by
                dsimp only [h₀]
                rw [map_mul, cycleSwap_sign p hsc, cycleSwap_sign p hsc_a_a₃, hodd.neg_one_pow]
                decide
              have hh₀_comm : Commute h₀ x.val :=
                (cycleSwap_commute ha₀_x ha hsc hLa₀ hLa).mul_left
                  (cycleSwap_commute ha ha₃_x hsc_a_a₃ hLa hLa₃)
              have hh₀_a : h₀ a₀ = a := by
                dsimp only [h₀]
                rw [Equiv.Perm.coe_mul, Function.comp_apply,
                  cycleSwap_apply_other p (fun h => hsc h.symm) (fun h => hsc_a₀_a₃ h.symm)]
                exact cycleSwap_apply_self_left ha₀_x ha hsc hLa₀ hLa hp.pos
              exact ⟨⟨h₀, Equiv.Perm.mem_alternatingGroup.mpr hh₀_sign⟩,
                commute_alt_of_commute hh₀_sign hh₀_comm, hh₀_a⟩
        rcases hexists_h with ⟨h, hhx, hha₀⟩
        have hhg_val : Commute h.val g.val := congrArg Subtype.val (hcomm h hhx).eq
        have hhx_val : Commute h.val x.val := congrArg Subtype.val hhx.eq
        calc
          g.val a = g.val (h.val a₀) := by rw [hha₀]
          _ = h.val (g.val a₀) := (commute_apply hhg_val a₀).symm
          _ = h.val ((x.val ^ k) a₀) := by rw [hk a₀ Equiv.Perm.SameCycle.rfl]
          _ = (x.val ^ k) (h.val a₀) := commute_pow_apply hhx_val k a₀
          _ = (x.val ^ k) a := by rw [hha₀]
    rcases hk_exists with ⟨k, hk⟩
    have hg_fix : ∀ a ∈ fixedSet x.val, g.val a = a := by
      intro a ha
      have hga_fs : g.val a ∈ fixedSet x.val := (commute_mem_fixedSet hgx_val a).mpr ha
      by_cases hcard1 : (fixedSet x.val).card ≤ 1
      · by_contra hne
        have h2 : 2 ≤ (fixedSet x.val).card := Finset.one_lt_card.mpr ⟨_, hga_fs, _, ha, hne⟩
        omega
      · by_cases hcard2 : (fixedSet x.val).card = 2
        · rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv, hfs⟩
          by_contra hne
          have hguv : g.val = x.val ^ k * Equiv.swap u v := by
            refine Equiv.Perm.ext fun t => ?_
            by_cases ht : t ∈ x.val.support
            · have htu : t ≠ u := fun e => (mem_fixedSet_iff_notMem_support.mp (hfs ▸ Finset.mem_insert_self u {v})) (e ▸ ht)
              have htv : t ≠ v := fun e => (mem_fixedSet_iff_notMem_support.mp (hfs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) (e ▸ ht)
              rw [hk t ht, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne htu htv]
            · have ht_fs : t ∈ fixedSet x.val := mem_fixedSet_iff_notMem_support.mpr ht
              have hgt_fs : g.val t ∈ fixedSet x.val := (commute_mem_fixedSet hgx_val t).mpr ht_fs
              have hg_swap : ∀ z ∈ fixedSet x.val, g.val z = Equiv.swap u v z := by
                intro z hz
                have ha_uv : a = u ∨ a = v := by
                  have ha' := ha; rw [hfs, Finset.mem_insert, Finset.mem_singleton] at ha'; exact ha'
                have hga_uv : g.val a = u ∨ g.val a = v := by
                  have hga' := hga_fs; rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hga'; exact hga'
                have hz_uv : z = u ∨ z = v := by
                  have hz' := hz; rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hz'; exact hz'
                have hgu_ne : g.val u ≠ u := by
                  rcases ha_uv with rfl | rfl
                  · exact hne
                  · intro hgu
                    rcases hga_uv with h1 | h1
                    · exact huv (g.val.injective (hgu.trans h1.symm))
                    · exact hne h1
                have hgu_v : g.val u = v := by
                  have hgu' : g.val u ∈ fixedSet x.val := (commute_mem_fixedSet hgx_val u).mpr (hfs ▸ Finset.mem_insert_self u {v})
                  rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hgu'
                  exact hgu'.resolve_left hgu_ne
                have hgv_u : g.val v = u := by
                  have hgv' : g.val v ∈ fixedSet x.val :=
                    (commute_mem_fixedSet hgx_val v).mpr (hfs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
                  rw [hfs, Finset.mem_insert, Finset.mem_singleton] at hgv'
                  exact hgv'.resolve_right (fun h => huv (g.val.injective (hgu_v.trans h.symm)))
                rcases hz_uv with rfl | rfl
                · rw [hgu_v, Equiv.swap_apply_left]
                · rw [hgv_u, Equiv.swap_apply_right]
              have hswap_fs : Equiv.swap u v t ∈ fixedSet x.val := by
                have ht_uv : t = u ∨ t = v := by
                  have ht' := ht_fs; rw [hfs, Finset.mem_insert, Finset.mem_singleton] at ht'; exact ht'
                rcases ht_uv with rfl | rfl
                · rw [Equiv.swap_apply_left, hfs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
                · rw [Equiv.swap_apply_right, hfs]; exact Finset.mem_insert_self u _
              have hx_sw : (x.val ^ k) (Equiv.swap u v t) = Equiv.swap u v t := by
                simpa using zpow_apply_eq_self_of_apply_eq_self (mem_fixedSet_iff.mp hswap_fs) (k : ℤ)
              rw [hg_swap t ht_fs, Equiv.Perm.coe_mul, Function.comp_apply, hx_sw]
          have hsign_eq : Equiv.Perm.sign g.val = -1 := by
            rw [hguv, map_mul, map_pow, hx_sign, one_pow, one_mul, Equiv.Perm.sign_swap huv]
          rw [hg_sign] at hsign_eq
          exact absurd hsign_eq (by decide)
        · by_cases hcard3 : (fixedSet x.val).card = 3
          · have hexists_tau : ∃ τ : Equiv.Perm (Fin n),
                Equiv.Perm.sign τ = -1 ∧ Commute τ x.val ∧ ∀ u ∈ fixedSet x.val, τ u = u := by
              by_cases hp2 : p = 2
              · subst hp2
                rcases hnonempty with ⟨c₀, hc₀⟩
                have hc₀_cyc : c₀.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₀).1
                rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc₀_cyc.two_le_card_support) with ⟨a₀, ha₀⟩
                have ha₀_x : a₀ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₀ ha₀
                have hc₀_sign : Equiv.Perm.sign c₀ = -1 := by
                  rw [hc₀_cyc.sign, hlen c₀ hc₀]; decide
                have hc₀_comm : Commute c₀ x.val := by
                  rw [eq_cycleOf_of_mem_cycleFactorsFinset hc₀ ha₀]; exact cycleOf_commute x.val a₀
                refine ⟨c₀, hc₀_sign, hc₀_comm, fun u hu => ?_⟩
                by_contra hne
                exact (mem_fixedSet_iff_notMem_support.mp hu)
                  (mem_support_of_mem_cycleFactorsFinset hc₀ (Equiv.Perm.mem_support.mpr hne))
              · have hm_ne1 : x.val.cycleFactorsFinset.card ≠ 1 := by
                  intro hm1
                  apply h_ex2
                  exact ⟨hp2, hm_eq.trans hm1, (card_fixedSet x.val).symm.trans hcard3⟩
                have hm_ge2 : 2 ≤ x.val.cycleFactorsFinset.card := by
                  have := Finset.card_pos.mpr hnonempty
                  omega
                rcases Finset.one_lt_card.mp (by omega : 1 < x.val.cycleFactorsFinset.card) with
                  ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩
                have hc₁_cyc : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1
                have hc₂_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂).1
                rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc₁_cyc.two_le_card_support) with ⟨a₁, ha₁⟩
                rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc₂_cyc.two_le_card_support) with ⟨a₂, ha₂⟩
                have ha₁_x : a₁ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₁ ha₁
                have ha₂_x : a₂ ∈ x.val.support := mem_support_of_mem_cycleFactorsFinset hc₂ ha₂
                have hc₁_eq : c₁ = x.val.cycleOf a₁ := eq_cycleOf_of_mem_cycleFactorsFinset hc₁ ha₁
                have hc₂_eq : c₂ = x.val.cycleOf a₂ := eq_cycleOf_of_mem_cycleFactorsFinset hc₂ ha₂
                have hdisj_sc : ¬ x.val.SameCycle a₁ a₂ := fun hsc =>
                  hc₁₂ (by rw [hc₁_eq, hc₂_eq]; exact hsc.cycleOf_eq)
                let τ := cycleSwap x.val a₁ a₂ p
                have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
                refine ⟨τ, by rw [cycleSwap_sign p hdisj_sc, hodd.neg_one_pow],
                  cycleSwap_commute ha₁_x ha₂_x hdisj_sc (hcyc_len a₁ ha₁_x) (hcyc_len a₂ ha₂_x),
                  fun u hu => cycleSwap_apply_other p
                    (fun hsc => (mem_fixedSet_iff_notMem_support.mp hu)
                      (mem_support_of_mem_cycleFactorsFinset hc₁ (by
                        rw [hc₁_eq, Equiv.Perm.mem_support_cycleOf_iff]; exact ⟨hsc, ha₁_x⟩)))
                    (fun hsc => (mem_fixedSet_iff_notMem_support.mp hu)
                      (mem_support_of_mem_cycleFactorsFinset hc₂ (by
                        rw [hc₂_eq, Equiv.Perm.mem_support_cycleOf_iff]; exact ⟨hsc, ha₂_x⟩)))⟩
            by_contra hne
            rcases hexists_tau with ⟨τ, hτ_sign, hτ_comm, hτ_fix⟩
            have h1pos : 0 < (((fixedSet x.val).erase a).erase (g.val a)).card := by
              have h1 : (fixedSet x.val).card - 1 ≤ ((fixedSet x.val).erase a).card := Finset.pred_card_le_card_erase
              have h2 : ((fixedSet x.val).erase a).card - 1 ≤ (((fixedSet x.val).erase a).erase (g.val a)).card :=
                Finset.pred_card_le_card_erase
              omega
            rcases Finset.card_pos.mp h1pos with ⟨b, hb⟩
            have hba : b ≠ (g.val a) := (Finset.mem_erase.mp hb).1
            have hb_er : b ∈ (fixedSet x.val).erase a := (Finset.mem_erase.mp hb).2
            have hba' : b ≠ a := (Finset.mem_erase.mp hb_er).1
            have hb_fs : b ∈ fixedSet x.val := (Finset.mem_erase.mp hb_er).2
            let h₀ := τ * Equiv.swap (g.val a) b
            have hh₀_sign : Equiv.Perm.sign h₀ = 1 := by
              dsimp only [h₀]
              rw [map_mul, hτ_sign, Equiv.Perm.sign_swap hba.symm]
              decide
            have hh₀_comm : Commute h₀ x.val :=
              hτ_comm.mul_left (swap_commute_of_mem_fixedSet (mem_fixedSet_iff.mp hga_fs) (mem_fixedSet_iff.mp hb_fs))
            have hh₀_comm_g : Commute h₀ g.val :=
              congrArg Subtype.val (hcomm _ (commute_alt_of_commute hh₀_sign hh₀_comm)).eq
            have hha : h₀ a = a := by
              dsimp only [h₀]
              rw [Equiv.Perm.coe_mul, Function.comp_apply,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hba'.symm, hτ_fix a ha]
            have hhga : h₀ (g.val a) = b := by
              dsimp only [h₀]
              rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, hτ_fix b hb_fs]
            have heq := commute_apply hh₀_comm_g a
            rw [hha, hhga] at heq
            exact hba heq
          · have hcard4 : 4 ≤ (fixedSet x.val).card := by omega
            by_contra hne
            have h2pos : 1 < (((fixedSet x.val).erase a).erase (g.val a)).card := by
              have h1 : (fixedSet x.val).card - 1 ≤ ((fixedSet x.val).erase a).card := Finset.pred_card_le_card_erase
              have h2 : ((fixedSet x.val).erase a).card - 1 ≤ (((fixedSet x.val).erase a).erase (g.val a)).card :=
                Finset.pred_card_le_card_erase
              omega
            rcases Finset.one_lt_card.mp h2pos with ⟨v, hv, w, hw, hvw⟩
            have hv1 : v ≠ g.val a := (Finset.mem_erase.mp hv).1
            have hv_er : v ∈ (fixedSet x.val).erase a := (Finset.mem_erase.mp hv).2
            have hv2 : v ≠ a := (Finset.mem_erase.mp hv_er).1
            have hv_fs : v ∈ fixedSet x.val := (Finset.mem_erase.mp hv_er).2
            have hw1 : w ≠ g.val a := (Finset.mem_erase.mp hw).1
            have hw_er : w ∈ (fixedSet x.val).erase a := (Finset.mem_erase.mp hw).2
            have hw2 : w ≠ a := (Finset.mem_erase.mp hw_er).1
            have hw_fs : w ∈ fixedSet x.val := (Finset.mem_erase.mp hw_er).2
            let h₀ := Equiv.swap (g.val a) v * Equiv.swap v w
            have hh₀_sign : Equiv.Perm.sign h₀ = 1 := by
              dsimp only [h₀]
              rw [map_mul, Equiv.Perm.sign_swap hv1.symm, Equiv.Perm.sign_swap hvw]
              decide
            have hh₀_comm : Commute h₀ x.val :=
              (swap_commute_of_mem_fixedSet (mem_fixedSet_iff.mp hga_fs) (mem_fixedSet_iff.mp hv_fs)).mul_left
                (swap_commute_of_mem_fixedSet (mem_fixedSet_iff.mp hv_fs) (mem_fixedSet_iff.mp hw_fs))
            have hh₀_comm_g : Commute h₀ g.val :=
              congrArg Subtype.val (hcomm _ (commute_alt_of_commute hh₀_sign hh₀_comm)).eq
            have hha : h₀ a = a := by
              dsimp only [h₀]
              rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hv2.symm hw2.symm,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hv2.symm]
            have hhga : h₀ (g.val a) = v := by
              dsimp only [h₀]
              rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hv1.symm hw1.symm,
                Equiv.swap_apply_left]
            have heq := commute_apply hh₀_comm_g a
            rw [hha, hhga] at heq
            exact hv1 heq
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(k : ℤ), Subtype.ext ?_⟩
    rw [Subgroup.coe_zpow, zpow_natCast]
    refine Equiv.Perm.ext fun u => ?_
    by_cases hu : u ∈ x.val.support
    · exact (hk u hu).symm
    · have hu_fs : u ∈ fixedSet x.val := mem_fixedSet_iff_notMem_support.mpr hu
      have hxu : x.val u = u := mem_fixedSet_iff.mp hu_fs
      have hpow : (x.val ^ k) u = u := by
        simpa using zpow_apply_eq_self_of_apply_eq_self hxu (k : ℤ)
      rw [hpow, hg_fix u hu_fs]

end OMA.Proof_mo_191347

theorem OMA.solution : type_of% @OMA.S_mo_191347.main :=
  ⟨OMA.Proof_mo_191347.symmetric_case, OMA.Proof_mo_191347.alternating_case⟩

