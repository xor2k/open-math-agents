import OMAStatements.S_mo_496436
open OMA.S_mo_496436
open Filter Function Set
open scoped Topology

namespace PeriodDoubling496436

abbrev Stream := ℕ → Bool

def word : Stream :=
  Nat.binaryRec (motive := fun _ => Bool) false
    (fun b _ a => if b then !a else false)

@[simp] lemma word_even (k : ℕ) : word (2 * k) = false := by
  simpa only [word, Nat.bit_false, Bool.false_eq_true, if_false] using
    (Nat.binaryRec_eq (motive := fun _ => Bool) (zero := false)
      (bit := fun b _ a => if b then !a else false) false k (Or.inl rfl))

@[simp] lemma word_odd (k : ℕ) : word (2 * k + 1) = !word k := by
  simpa only [word, Nat.bit_true, if_true] using
    (Nat.binaryRec_eq (motive := fun _ => Bool) (zero := false)
      (bit := fun b _ a => if b then !a else false) true k (Or.inr fun _ => rfl))

lemma word_zero : word 0 = false := by simpa using word_even 0

lemma word_one : word 1 = true := by simpa [word_zero] using word_odd 0

def shift (z : Stream) : Stream := fun i => z (i + 1)

lemma continuous_shift : Continuous shift :=
  continuous_pi fun i => continuous_apply (i + 1)

lemma shift_apply (n : ℕ) (z : Stream) (i : ℕ) :
    (shift^[n] z) i = z (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift, ih]
    congr 1
    omega

lemma word_periods (r : ℕ) :
    ∀ k < r, ∀ j : ℕ, word (k + 2 ^ r * j) = word k := by
  induction r with
  | zero => intro k hk; omega
  | succ r ih =>
    intro k hk j
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l := ⟨k / 2, by omega⟩
      rw [show 2 * l + 2 ^ (r + 1) * j = 2 * (l + 2 ^ r * j) by
        rw [pow_succ]; ring, word_even, word_even]
    · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l + 1 := ⟨k / 2, by omega⟩
      rw [show 2 * l + 1 + 2 ^ (r + 1) * j = 2 * (l + 2 ^ r * j) + 1 by
        rw [pow_succ]; ring, word_odd, word_odd, ih l (by omega) j]

lemma word_aperiodic (n : ℕ) (hn : 0 < n) :
    ¬ ∀ i, word (i + n) = word i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hp
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨l, rfl⟩ : ∃ l, n = 2 * l := ⟨n / 2, by omega⟩
      apply ih l (by omega) (by omega)
      intro i
      have hh := hp (2 * i + 1)
      rw [show 2 * i + 1 + 2 * l = 2 * (i + l) + 1 by omega, word_odd, word_odd] at hh
      exact Bool.not_injective hh
    · obtain ⟨l, rfl⟩ : ∃ l, n = 2 * l + 1 := ⟨n / 2, by omega⟩
      have hh := hp 1
      rw [show 1 + (2 * l + 1) = 2 * (l + 1) by omega, word_even, word_one] at hh
      cases hh

def orbit (z : Stream) : Set Stream := range fun n : ℕ => shift^[n] z

lemma mem_orbit (z : Stream) (n : ℕ) : shift^[n] z ∈ orbit z :=
  mem_range_self n

lemma mem_orbit_closure (z : Stream) : z ∈ closure (orbit z) :=
  subset_closure (mem_orbit z 0)

lemma shift_mem_orbit_closure {y z : Stream} (hy : y ∈ closure (orbit z)) :
    shift y ∈ closure (orbit z) := by
  have hc : IsClosed (shift ⁻¹' closure (orbit z)) :=
    isClosed_closure.preimage continuous_shift
  apply hc.closure_subset
  apply closure_mono _ hy
  rintro _ ⟨n, rfl⟩
  apply subset_closure
  exact ⟨n + 1, iterate_succ_apply' shift n z⟩

lemma orbit_closure_contains {y z : Stream} (hy : y ∈ closure (orbit z)) :
    closure (orbit y) ⊆ closure (orbit z) := by
  apply (isClosed_closure.closure_subset_iff).mpr
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hy
  | succ n ih =>
    change shift^[n.succ] y ∈ closure (orbit z)
    rw [iterate_succ_apply']
    exact shift_mem_orbit_closure ih

def cylinder (r : ℕ) : Set Stream := {z | ∀ k < r, z k = word k}

lemma closed_cylinder (r : ℕ) : IsClosed (cylinder r) := by
  have he : cylinder r = ⋂ k : ℕ, ⋂ _ : k < r, {z : Stream | z k = word k} := by
    ext z
    simp [cylinder]
  rw [he]
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply k) continuous_const

lemma return_to_cylinder {z : Stream} (hz : z ∈ closure (orbit word)) (r : ℕ) :
    ∃ n : ℕ, shift^[n] z ∈ cylinder r := by
  let p : ℕ := 2 ^ r
  let C : Set Stream := ⋃ n ∈ Iic p, (shift^[n]) ⁻¹' cylinder r
  have hc : IsClosed C :=
    (finite_Iic p).isClosed_biUnion fun n _ =>
      (closed_cylinder r).preimage (continuous_shift.iterate n)
  have ho : orbit word ⊆ C := by
    rintro _ ⟨m, rfl⟩
    have hp : 0 < p := by dsimp [p]; positivity
    let j := p - m % p
    have hj : j ≤ p := Nat.sub_le _ _
    have hm : m + j = p * (m / p + 1) := by
      have h₁ := Nat.mod_add_div m p
      have h₂ := Nat.mod_lt m hp
      dsimp [j]
      rw [Nat.mul_succ]
      omega
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨mem_Iic.mpr hj, ?_⟩⟩
    intro k hk
    change (shift^[j] (shift^[m] word)) k = word k
    rw [shift_apply, shift_apply, add_assoc, show j + m = p * (m / p + 1) by
      rw [add_comm, hm]]
    exact word_periods r k hk _
  have hC : z ∈ C := hc.closure_subset (closure_mono ho hz)
  rcases mem_iUnion.mp hC with ⟨n, hn⟩
  rcases mem_iUnion.mp hn with ⟨_, hn'⟩
  exact ⟨n, hn'⟩

lemma tendsto_stream (f : ℕ → Stream) (z : Stream) :
    Tendsto f atTop (𝓝 z) ↔ ∀ i, ∀ᶠ n in atTop, f n i = z i := by
  rw [tendsto_pi_nhds]
  simp only [nhds_discrete Bool, tendsto_pure]

lemma word_mem_orbit_closure {z : Stream} (hz : z ∈ closure (orbit word)) :
    word ∈ closure (orbit z) := by
  classical
  choose n hn using return_to_cylinder hz
  have ht : Tendsto (fun r => shift^[n r] z) atTop (𝓝 word) := by
    apply (tendsto_stream _ _).mpr
    intro i
    filter_upwards [eventually_ge_atTop (i + 1)] with r hr
    exact hn r i (by omega)
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun r => mem_orbit z (n r))

abbrev Space := {z : Stream // z ∈ closure (orbit word)}

def base : Space := ⟨word, mem_orbit_closure word⟩

def step (z : Space) : Space :=
  ⟨shift z.val, shift_mem_orbit_closure z.property⟩

lemma continuous_step : Continuous step :=
  (continuous_shift.comp continuous_subtype_val).subtype_mk _

lemma step_coe (n : ℕ) (z : Space) : (step^[n] z).val = shift^[n] z.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change shift (step^[n] z).val = _
    rw [ih]

lemma dense_step (z : Space) : Dense (range fun n : ℕ => step^[n] z) := by
  intro y
  rw [closure_subtype]
  have he : Subtype.val '' (range fun n : ℕ => step^[n] z) = orbit z.val := by
    ext w
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [step_coe]
      exact mem_orbit _ _
    · rintro ⟨n, rfl⟩
      exact ⟨step^[n] z, mem_range_self n, step_coe n z⟩
  rw [he]
  exact orbit_closure_contains (word_mem_orbit_closure z.property) y.property

lemma step_aperiodic (z : Space) (n : ℕ) (hn : 0 < n) : step^[n] z ≠ z := by
  intro he
  have hz : shift^[n] z.val = z.val := (step_coe n z).symm.trans (congrArg Subtype.val he)
  have hclosed : IsClosed {w : Stream | shift^[n] w = w} :=
    isClosed_eq (continuous_shift.iterate n) continuous_id
  have horb : orbit z.val ⊆ {w : Stream | shift^[n] w = w} := by
    rintro _ ⟨k, rfl⟩
    change shift^[n] (shift^[k] z.val) = shift^[k] z.val
    rw [← iterate_add_apply, add_comm, iterate_add_apply, hz]
  have hw : shift^[n] word = word :=
    hclosed.closure_subset (closure_mono horb (word_mem_orbit_closure z.property))
  apply word_aperiodic n hn
  intro i
  rw [← shift_apply n word i, hw]

lemma doubling {n : ℕ → ℕ}
    (hn : Tendsto (fun k => step^[n k] base) atTop (𝓝 base)) :
    Tendsto (fun k => step^[2 * n k] base) atTop (𝓝 base) := by
  rw [tendsto_subtype_rng, tendsto_stream] at hn ⊢
  simp only [step_coe, base, shift_apply] at hn ⊢
  intro i
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
    exact Eventually.of_forall fun k => by
      rw [show 2 * j + 2 * n k = 2 * (j + n k) by omega, word_even, word_even]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j + 1 := ⟨i / 2, by omega⟩
    filter_upwards [hn j] with k hk
    rw [show 2 * j + 1 + 2 * n k = 2 * (j + n k) + 1 by omega, word_odd, word_odd, hk]

end PeriodDoubling496436

open PeriodDoubling496436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496436.main) := by
  classical
  intro h
  let m : MetricSpace Stream := PiNat.metricSpace
  let c : CompactSpace Space := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have he : expansive step := by
    left
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro y z hyz
    have hval : y.val ≠ z.val := fun h' => hyz (Subtype.val_injective h')
    obtain ⟨i, hi⟩ : ∃ i, y.val i ≠ z.val i := by
      by_contra! h'
      exact hval (funext h')
    refine ⟨i, ?_⟩
    let a := (step^[i] y).val
    let b := (step^[i] z).val
    have hab : a 0 ≠ b 0 := by
      simpa only [a, b, step_coe, shift_apply, zero_add] using hi
    have hne : a ≠ b := fun h' => hab (congrFun h' 0)
    have hzero : PiNat.firstDiff a b = 0 := by
      by_contra! h'
      exact hab (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero h'))
    change (1 / 2 : ℝ) < dist a b
    rw [PiNat.dist_eq_of_ne hne, hzero, pow_zero]
    norm_num
  obtain ⟨y, hy, n, _, hn, h₂n⟩ :=
    h Space step continuous_step dense_step step_aperiodic he base
  exact hy (tendsto_nhds_unique h₂n (doubling hn))
