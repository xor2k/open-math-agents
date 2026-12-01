import OMAStatements.S_mo_33928

open scoped Topology Classical
open Set Filter Topology

namespace Mo33928

noncomputable section

/-!
The counterexample follows Lipham's construction of a completely metrizable widely
connected space (Widely-connected sets in the bucket-handle continuum, Theorem 4).
The tent-map inverse limit and the description of its proper subcontinua follow the
bucket-handle argument for the Rudin variant of Erdős problem 910.
-/
/-- The standard tent map on `[0, 1]`. -/
def tent (t : ℝ) : ℝ := 1 - |2 * t - 1|

lemma continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

lemma tent_eq_two_mul {t : ℝ} (ht : t ≤ 1 / 2) : tent t = 2 * t := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  ring

lemma tent_eq_two_sub {t : ℝ} (ht : 1 / 2 ≤ t) : tent t = 2 - 2 * t := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  ring

lemma tent_zero : tent 0 = 0 := by simp [tent]
lemma tent_one : tent 1 = 0 := by norm_num [tent]
lemma tent_half : tent (1 / 2) = 1 := by norm_num [tent]

lemma tent_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : tent t ∈ Icc (0 : ℝ) 1 := by
  rcases le_total t (1 / 2) with h | h
  · rw [tent_eq_two_mul h]; constructor <;> linarith [ht.1, ht.2]
  · rw [tent_eq_two_sub h]; constructor <;> linarith [ht.1, ht.2]

lemma tent_iterate_mem_Icc (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tent^[n] t ∈ Icc (0 : ℝ) 1 := by
  induction n generalizing t with
  | zero => exact ht
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (tent_mem_Icc ht)

/-- One-step inverse branch of the tent map. -/
def branchBit (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 - t / 2 else t / 2

lemma continuous_branchBit (b : Bool) : Continuous (branchBit b) := by
  cases b <;> unfold branchBit <;> simp <;> fun_prop

lemma branchBit_mem_Icc (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    branchBit b t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [branchBit, Bool.false_eq_true, ↓reduceIte, mem_Icc] at * <;>
    constructor <;> linarith [ht.1, ht.2]

lemma branchBit_false_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    branchBit false t ∈ Ioo (0 : ℝ) (1 / 2) := by
  simp only [branchBit, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
  constructor <;> linarith [ht.1, ht.2]

lemma branchBit_true_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    branchBit true t ∈ Ioo (1 / 2 : ℝ) 1 := by
  simp only [branchBit, ↓reduceIte, mem_Ioo]
  constructor <;> linarith [ht.1, ht.2]

lemma tent_branchBit (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tent (branchBit b t) = t := by
  cases b
  · simp only [branchBit, Bool.false_eq_true, ↓reduceIte]
    rw [tent_eq_two_mul (by linarith [ht.2])]; ring
  · simp only [branchBit, ↓reduceIte]
    rw [tent_eq_two_sub (by linarith [ht.2])]; ring

lemma branchBit_tent {s : ℝ} :
    branchBit (decide (1 / 2 < s)) (tent s) = s := by
  by_cases h : 1 / 2 < s
  · simp only [h, decide_true, branchBit, ↓reduceIte]
    rw [tent_eq_two_sub (le_of_lt h)]; ring
  · simp only [h, decide_false, branchBit, Bool.false_eq_true, ↓reduceIte]
    rw [tent_eq_two_mul (not_lt.mp h)]; ring

/-- The Knaster bucket-handle continuum as the inverse limit of `tent` on `[0, 1]`. -/
def BHSet : Set (ℕ → ℝ) :=
  {x | (∀ n, x n ∈ Icc (0 : ℝ) 1) ∧ ∀ n, tent (x (n + 1)) = x n}

abbrev BH := {x : ℕ → ℝ // x ∈ BHSet}

lemma bh_mem_Icc (x : BH) (n : ℕ) : x.1 n ∈ Icc (0 : ℝ) 1 := x.2.1 n

lemma bh_tent (x : BH) (n : ℕ) : tent (x.1 (n + 1)) = x.1 n := x.2.2 n

lemma bh_tent_iterate (x : BH) (n m : ℕ) : tent^[m] (x.1 (n + m)) = x.1 n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1) = (n + 1) + m by omega, Function.iterate_succ_apply', ih (n + 1),
      bh_tent x n]

lemma bh_tent_iterate_of_le (x : BH) {n k : ℕ} (h : n ≤ k) :
    tent^[k - n] (x.1 k) = x.1 n := by
  have h1 := bh_tent_iterate x n (k - n)
  rwa [Nat.add_sub_cancel' h] at h1

/-- The exceptional endpoint `0 = (0, 0, 0, ...)` of `BH`. -/
def bhZero : BH :=
  ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => tent_zero⟩⟩

lemma isClosed_BHSet : IsClosed BHSet := by
  have h1 : IsClosed {x : ℕ → ℝ | ∀ n, x n ∈ Icc (0 : ℝ) 1} := by
    rw [show {x : ℕ → ℝ | ∀ n, x n ∈ Icc (0 : ℝ) 1} = ⋂ n, (fun x : ℕ → ℝ => x n) ⁻¹' Icc 0 1 by
      ext x; simp]
    exact isClosed_iInter fun n => isClosed_Icc.preimage (continuous_apply n)
  have h2 : IsClosed {x : ℕ → ℝ | ∀ n, tent (x (n + 1)) = x n} := by
    rw [show {x : ℕ → ℝ | ∀ n, tent (x (n + 1)) = x n} =
        ⋂ n, {x : ℕ → ℝ | tent (x (n + 1)) = x n} by ext x; simp]
    exact isClosed_iInter fun n =>
      isClosed_eq (continuous_tent.comp (continuous_apply (n + 1))) (continuous_apply n)
  exact h1.inter h2

instance : CompactSpace BH := by
  rw [← isCompact_univ_iff]
  have hsub : BHSet ⊆ Set.univ.pi (fun _ : ℕ => Icc (0 : ℝ) 1) := fun x hx n _ => hx.1 n
  have hcomp : IsCompact BHSet :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_BHSet hsub
  simpa using (Topology.IsInducing.subtypeVal.isCompact_iff (s := univ)).mpr (by simpa using hcomp)

lemma continuous_bhCoord (n : ℕ) : Continuous (fun x : BH => x.1 n) :=
  (continuous_apply n).comp continuous_subtype_val

/-- Coordinate chart `chart k ε t`: the point of `BH` with `x_k = t` and upper bits `ε`. -/
def chartAux (ε : ℕ → Bool) (t : ℝ) : ℕ → ℝ
  | 0 => t
  | j + 1 => branchBit (ε j) (chartAux ε t j)

lemma chartAux_mem_Icc (ε : ℕ → Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    chartAux ε t j ∈ Icc (0 : ℝ) 1 := by
  induction j with
  | zero => exact ht
  | succ j ih => exact branchBit_mem_Icc (ε j) ih

lemma continuous_chartAux (j : ℕ) :
    Continuous (fun p : (ℕ → Bool) × ℝ => chartAux p.1 p.2 j) := by
  induction j with
  | zero => exact continuous_snd
  | succ j ih =>
    rw [continuous_iff_continuousAt]
    intro ⟨ε, t⟩
    have hcond : Continuous (fun p : (ℕ → Bool) × ℝ => p.1 j) :=
      (continuous_apply j).comp continuous_fst
    have hopen : {p : (ℕ → Bool) × ℝ | p.1 j = ε j} ∈ 𝓝 (ε, t) := by
      have ho : IsOpen ((fun p : (ℕ → Bool) × ℝ => p.1 j) ⁻¹' {ε j}) :=
        (isOpen_discrete _).preimage hcond
      exact ho.mem_nhds rfl
    have hcon : ContinuousAt (fun p : (ℕ → Bool) × ℝ => branchBit (ε j) (chartAux p.1 p.2 j)) (ε, t) :=
      ((continuous_branchBit (ε j)).comp ih).continuousAt
    refine hcon.congr (Filter.eventually_of_mem hopen ?_)
    intro p hp
    have hpe : p.1 j = ε j := hp
    simp only [chartAux, hpe]

def chartVal (k : ℕ) (ε : ℕ → Bool) (t : ℝ) (n : ℕ) : ℝ :=
  if n ≤ k then tent^[k - n] t else chartAux ε t (n - k)

lemma chartVal_mem_BHSet (k : ℕ) (ε : ℕ → Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chartVal k ε t ∈ BHSet := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · unfold chartVal
    split_ifs
    · exact tent_iterate_mem_Icc _ ht
    · exact chartAux_mem_Icc ε ht _
  · unfold chartVal
    by_cases h1 : n + 1 ≤ k
    · have h0 : n ≤ k := by omega
      simp only [h1, h0, ↓reduceIte]
      have heq : k - n = (k - (n + 1)) + 1 := by omega
      rw [heq, Function.iterate_succ_apply']
    · by_cases h0 : n ≤ k
      · have hnk : n = k := by omega
        subst hnk
        simp only [h1, le_refl, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self,
          Function.iterate_zero, id_eq, chartAux]
        exact tent_branchBit (ε 0) ht
      · simp only [h1, h0, ↓reduceIte]
        have heq : n + 1 - k = (n - k) + 1 := by omega
        rw [heq, chartAux]
        exact tent_branchBit (ε (n - k)) (chartAux_mem_Icc ε ht (n - k))

/-- Chart map from `(ℕ → Bool) × [0, 1]` to `BH`. -/
def chart (k : ℕ) (ε : ℕ → Bool) (t : Icc (0 : ℝ) 1) : BH :=
  ⟨chartVal k ε t.1, chartVal_mem_BHSet k ε t.2⟩

lemma continuous_chart (k : ℕ) : Continuous (fun p : (ℕ → Bool) × Icc (0 : ℝ) 1 => chart k p.1 p.2) := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro n
  unfold chartVal
  by_cases h : n ≤ k
  · simp only [h, ↓reduceIte]
    have hc : Continuous (tent^[k - n]) := continuous_tent.iterate (k - n)
    exact hc.comp (continuous_subtype_val.comp continuous_snd)
  · simp only [h, ↓reduceIte]
    exact (continuous_chartAux (n - k)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

lemma chart_coord_self (k : ℕ) (ε : ℕ → Bool) (t : Icc (0 : ℝ) 1) :
    (chart k ε t).1 k = t.1 := by
  simp [chart, chartVal]

lemma chart_coord_add (k : ℕ) (ε : ℕ → Bool) (t : Icc (0 : ℝ) 1) (j : ℕ) :
    (chart k ε t).1 (k + j) = chartAux ε t.1 j := by
  cases j with
  | zero => simp [chart, chartVal, chartAux]
  | succ j =>
    have h : ¬ (k + (j + 1) ≤ k) := by omega
    simp [chart, chartVal, h]

/-- Bit sequence of a point `x ∈ BH` starting at level `k`. -/
def bitsAt (k : ℕ) (x : BH) (j : ℕ) : Bool :=
  decide (1 / 2 < x.1 (k + j + 1))

lemma chart_bitsAt (k : ℕ) (x : BH) :
    chart k (bitsAt k x) ⟨x.1 k, bh_mem_Icc x k⟩ = x := by
  apply Subtype.ext
  funext n
  by_cases h : n ≤ k
  · simp only [chart, chartVal, h, ↓reduceIte]
    exact bh_tent_iterate_of_le x h
  · have haux : ∀ j, chartAux (bitsAt k x) (x.1 k) j = x.1 (k + j) := by
      intro j
      induction j with
      | zero => simp [chartAux]
      | succ j ih =>
        rw [chartAux, ih, bitsAt, show k + j + 1 = k + (j + 1) by omega]
        rw [← bh_tent x (k + (j + 1)), show k + (j + 1) = k + j + 1 by omega]
        simpa [bh_tent] using branchBit_tent (s := x.1 (k + j + 1))
    simp only [chart, chartVal, h, ↓reduceIte]
    rw [haux (n - k), show k + (n - k) = n by omega]

lemma chartAux_mem_Ioo (ε : ℕ → Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    chartAux ε t j ∈ Ioo (0 : ℝ) 1 := by
  induction j with
  | zero => exact ht
  | succ j ih =>
    rw [chartAux]
    cases ε j
    · have h := branchBit_false_mem_Ioo ih
      exact ⟨h.1, by linarith [h.2]⟩
    · have h := branchBit_true_mem_Ioo ih
      exact ⟨by linarith [h.1], h.2⟩

lemma bitsAt_chart (k : ℕ) (ε : ℕ → Bool) {t : Icc (0 : ℝ) 1} (ht : t.1 ∈ Ioo (0 : ℝ) 1) :
    bitsAt k (chart k ε t) = ε := by
  funext j
  unfold bitsAt
  rw [show k + j + 1 = k + (j + 1) by omega, chart_coord_add, chartAux]
  have hmem := chartAux_mem_Ioo ε ht j
  cases hε : ε j
  · have hlt := (branchBit_false_mem_Ioo hmem).2
    rw [decide_eq_false_iff_not]; linarith
  · have hgt := (branchBit_true_mem_Ioo hmem).1
    rw [decide_eq_true_eq]; exact hgt

/-- `BH` is connected, because the path-connected composant of `bhZero` is dense in `BH`. -/
lemma isConnected_univ_BH : IsConnected (univ : Set BH) := by
  let F : ℕ → Set BH := fun m => range (fun t : Icc (0 : ℝ) 1 => chart m (fun _ => false) t)
  let S : Set BH := ⋃ m : ℕ, F m
  have hzero_mem : ∀ m : ℕ, bhZero ∈ F m := by
    intro m
    refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
    apply Subtype.ext; funext n
    simp only [chart, chartVal, bhZero]
    split_ifs
    · have h0 : ∀ r, tent^[r] 0 = 0 := by
        intro r; induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih, tent_zero]
      exact h0 _
    · have h0 : ∀ r, chartAux (fun _ => false) 0 r = 0 := by
        intro r; induction r with | zero => rfl | succ r ih => simp [chartAux, branchBit, ih]
      exact h0 _
  have hconnS : IsConnected S := by
    refine ⟨⟨bhZero, mem_iUnion.mpr ⟨0, hzero_mem 0⟩⟩, ?_⟩
    rw [show S = ⋃₀ range F by simp [S]]
    refine isPreconnected_sUnion bhZero (range F) ?_ ?_
    · rintro _ ⟨m, rfl⟩; exact hzero_mem m
    · rintro _ ⟨m, rfl⟩
      have hc : Continuous (fun t : Icc (0 : ℝ) 1 => chart m (fun _ => false) t) :=
        (continuous_chart m).comp (continuous_const.prodMk continuous_id)
      simpa [F, image_univ] using (isPreconnected_univ (α := Icc (0 : ℝ) 1)).image _ hc.continuousOn
  have hdenseS : Dense S := by
    intro x
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_induced] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rw [nhds_pi, Filter.mem_pi'] at hV
    rcases hV with ⟨I, t, ht, hIt⟩
    let m := I.sup id
    let y : BH := chart m (fun _ => false) ⟨x.1 m, bh_mem_Icc x m⟩
    refine ⟨y, ?_, mem_iUnion.mpr ⟨m, ⟨_, rfl⟩⟩⟩
    apply hVU
    apply hIt
    intro n hn
    have hnm : n ≤ m := Finset.le_sup (f := id) hn
    have hval : y.1 n = x.1 n := by
      simp only [y, chart, chartVal, hnm, ↓reduceIte]
      exact bh_tent_iterate_of_le x hnm
    rw [hval]
    exact mem_of_mem_nhds (ht n)
  rw [← hdenseS.closure_eq]
  exact hconnS.closure

instance : ConnectedSpace BH := connectedSpace_iff_univ.mpr isConnected_univ_BH

/-- A single arc fiber of `BH` at level `m` with bit sequence `η`. -/
def arcFiber (m : ℕ) (η : ℕ → Bool) : Set BH :=
  range (fun t : Icc (0 : ℝ) 1 => chart m η t)

lemma proper_subcontinuum_subset_fiber {H : Set BH} (hclosed : IsClosed H) (hconn : IsConnected H)
    (hne : H ≠ univ) : ∃ (m : ℕ) (η : ℕ → Bool), H ⊆ arcFiber m η := by
  -- Step 1: Some coordinate projection of `H` is not all of `[0, 1]`.
  have hex_m : ∃ m : ℕ, (fun x : BH => x.1 m) '' H ≠ Icc (0 : ℝ) 1 := by
    by_contra hall; push Not at hall
    apply hne
    rw [eq_univ_iff_forall]
    intro x
    rw [← hclosed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    rw [nhds_induced] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rw [nhds_pi, Filter.mem_pi'] at hV
    rcases hV with ⟨I, t, ht, hIt⟩
    let m := I.sup id
    have hmem : x.1 m ∈ (fun z : BH => z.1 m) '' H := by
      rw [hall m]; exact bh_mem_Icc x m
    rcases hmem with ⟨h, hhH, hhm⟩
    refine ⟨h, hVU (hIt fun n hn => ?_), hhH⟩
    have hnm : n ≤ m := Finset.le_sup (f := id) hn
    have heq : h.1 n = x.1 n := by
      dsimp only at hhm
      rw [← bh_tent_iterate_of_le h hnm, hhm, bh_tent_iterate_of_le x hnm]
    rw [heq]
    exact mem_of_mem_nhds (ht n)
  rcases hex_m with ⟨m, hm⟩
  -- Helper: if 0 ∉ π_k '' H, then H ⊆ arcFiber (k + 1) η for some η.
  have hcase_no_zero : ∀ k : ℕ, (0 : ℝ) ∉ (fun x : BH => x.1 k) '' H →
      ∃ η : ℕ → Bool, H ⊆ arcFiber (k + 1) η := by
    intro k h0k
    have hno01 : ∀ j : ℕ, ∀ x ∈ H, x.1 (k + j + 1) ∈ Ioo (0 : ℝ) 1 := by
      intro j
      induction j with
      | zero =>
        intro x hx
        have ht := bh_tent x k
        have hmem := bh_mem_Icc x (k + 1)
        have hne0 : x.1 (k + 1) ≠ 0 := fun h => h0k ⟨x, hx, by dsimp only; rw [← ht, h, tent_zero]⟩
        have hne1 : x.1 (k + 1) ≠ 1 := fun h => h0k ⟨x, hx, by dsimp only; rw [← ht, h, tent_one]⟩
        exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩
      | succ j ih =>
        intro x hx
        have ht := bh_tent x (k + j + 1)
        have hmem := bh_mem_Icc x (k + (j + 1) + 1)
        have hprev := ih x hx
        rw [show k + (j + 1) + 1 = k + j + 1 + 1 by omega] at hmem ⊢
        have hne0 : x.1 (k + j + 1 + 1) ≠ 0 := fun h => by rw [h, tent_zero] at ht; linarith [hprev.1]
        have hne1 : x.1 (k + j + 1 + 1) ≠ 1 := fun h => by rw [h, tent_one] at ht; linarith [hprev.1]
        exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩
    rcases hconn.nonempty with ⟨x₀, hx₀⟩
    refine ⟨bitsAt (k + 1) x₀, fun x hx => ?_⟩
    have hbits : bitsAt (k + 1) x = bitsAt (k + 1) x₀ := by
      funext j
      have hconn_j : IsPreconnected ((fun z : BH => z.1 (k + 1 + j + 1)) '' H) :=
        hconn.isPreconnected.image _ (continuous_bhCoord _).continuousOn
      have hnohalf : (1 / 2 : ℝ) ∉ (fun z : BH => z.1 (k + 1 + j + 1)) '' H := by
        rintro ⟨z, hz, hzh⟩
        dsimp only at hzh
        have ht := bh_tent z (k + 1 + j)
        rw [hzh, tent_half] at ht
        have hprev := hno01 j z hz
        rw [show k + 1 + j = k + j + 1 by omega] at ht
        linarith [hprev.2]
      have hne_x : x.1 (k + 1 + j + 1) ≠ 1 / 2 := fun h => hnohalf ⟨x, hx, h⟩
      have hne_x0 : x₀.1 (k + 1 + j + 1) ≠ 1 / 2 := fun h => hnohalf ⟨x₀, hx₀, h⟩
      unfold bitsAt
      by_cases hlt : 1 / 2 < x₀.1 (k + 1 + j + 1)
      · have hltx : 1 / 2 < x.1 (k + 1 + j + 1) := by
          by_contra hle; push Not at hle
          have hmem : (1 / 2 : ℝ) ∈ Icc (x.1 (k + 1 + j + 1)) (x₀.1 (k + 1 + j + 1)) := ⟨hle, le_of_lt hlt⟩
          exact hnohalf (hconn_j.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ hmem)
        rw [decide_eq_true hltx, decide_eq_true hlt]
      · have hgtx : ¬ 1 / 2 < x.1 (k + 1 + j + 1) := by
          intro hgt
          have hmem : (1 / 2 : ℝ) ∈ Icc (x₀.1 (k + 1 + j + 1)) (x.1 (k + 1 + j + 1)) :=
            ⟨not_lt.mp hlt, le_of_lt hgt⟩
          exact hnohalf (hconn_j.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ hmem)
        rw [decide_eq_false hgtx, decide_eq_false hlt]
    exact ⟨⟨x.1 (k + 1), bh_mem_Icc x (k + 1)⟩, by dsimp only; rw [← hbits, chart_bitsAt]⟩
  -- Step 2: Either some level k ≥ m misses 0, or every level k ≥ m hits 0 and misses 1.
  by_cases hex0 : ∃ k ≥ m, (0 : ℝ) ∉ (fun x : BH => x.1 k) '' H
  · rcases hex0 with ⟨k, _, hk⟩
    obtain ⟨η, hη⟩ := hcase_no_zero k hk
    exact ⟨k + 1, η, hη⟩
  · push Not at hex0
    have hno1m : (1 : ℝ) ∉ (fun x : BH => x.1 m) '' H := by
      intro h1m
      apply hm
      apply Subset.antisymm
      · rintro _ ⟨x, _, rfl⟩; exact bh_mem_Icc x m
      · exact (hconn.isPreconnected.image _ (continuous_bhCoord m).continuousOn).Icc_subset
          (hex0 m le_rfl) h1m
    have hall_lt : ∀ j : ℕ, (1 : ℝ) ∉ (fun x : BH => x.1 (m + j)) '' H ∧
        ∀ x ∈ H, x.1 (m + j + 1) < 1 / 2 := by
      intro j
      induction j with
      | zero =>
        refine ⟨by simpa using hno1m, fun x hx => ?_⟩
        have hnohalf : (1 / 2 : ℝ) ∉ (fun z : BH => z.1 (m + 1)) '' H := by
          rintro ⟨z, hz, hzh⟩
          dsimp only at hzh
          exact hno1m ⟨z, hz, by dsimp only; rw [← bh_tent z m, hzh, tent_half]⟩
        rcases hex0 (m + 1) (by omega) with ⟨z0, hz0H, hz0⟩
        by_contra hge; push Not at hge
        have hconn1 := hconn.isPreconnected.image _ (continuous_bhCoord (m + 1)).continuousOn
        have hmem : (1 / 2 : ℝ) ∈ Icc (z0.1 (m + 1)) (x.1 (m + 1)) := ⟨by linarith, hge⟩
        exact hnohalf (hconn1.Icc_subset ⟨z0, hz0H, rfl⟩ ⟨x, hx, rfl⟩ hmem)
      | succ j ih =>
        have hno1 : (1 : ℝ) ∉ (fun x : BH => x.1 (m + (j + 1))) '' H := by
          rintro ⟨x, hx, hx1⟩
          have hlt := ih.2 x hx
          rw [show m + (j + 1) = m + j + 1 by omega] at hx1
          linarith
        refine ⟨hno1, fun x hx => ?_⟩
        have hnohalf : (1 / 2 : ℝ) ∉ (fun z : BH => z.1 (m + (j + 1) + 1)) '' H := by
          rintro ⟨z, hz, hzh⟩
          dsimp only at hzh
          exact hno1 ⟨z, hz, by dsimp only; rw [← bh_tent z (m + (j + 1)), hzh, tent_half]⟩
        rcases hex0 (m + (j + 1) + 1) (by omega) with ⟨z0, hz0H, hz0⟩
        by_contra hge; push Not at hge
        have hconn1 := hconn.isPreconnected.image _ (continuous_bhCoord (m + (j + 1) + 1)).continuousOn
        have hmem : (1 / 2 : ℝ) ∈ Icc (z0.1 (m + (j + 1) + 1)) (x.1 (m + (j + 1) + 1)) := ⟨by linarith, hge⟩
        exact hnohalf (hconn1.Icc_subset ⟨z0, hz0H, rfl⟩ ⟨x, hx, rfl⟩ hmem)
    refine ⟨m, fun _ => false, fun x hx => ?_⟩
    have hbits : bitsAt m x = fun _ => false := by
      funext j
      unfold bitsAt
      rw [decide_eq_false_iff_not]
      linarith [(hall_lt j).2 x hx]
    exact ⟨⟨x.1 m, bh_mem_Icc x m⟩, by dsimp only; rw [← hbits, chart_bitsAt]⟩


/- A closed barrier has one or two points on each vertical line. Its jumps are dense in the
Cantor set, so a separation cannot follow the barrier through an open rectangle. -/

abbrev C := cantorSet

local instance : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_cantorSet

private lemma perfect_bits : PerfectSpace (ℕ → Bool) := by
  constructor
  rw [preperfect_iff_nhds]
  intro x _ U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIt⟩ := hU
  let k := I.sup id + 1
  have hk : k ∉ I := fun h => (Nat.not_succ_le_self _) (Finset.le_sup (f := id) h)
  let y := Function.update x k (!x k)
  refine ⟨y, ⟨hIt fun n hn => ?_, mem_univ _⟩, ?_⟩
  · rw [show y n = x n from Function.update_of_ne (by rintro rfl; exact hk hn) _ _]
    exact mem_of_mem_nhds (ht n)
  · intro h
    have := congrFun h k
    simp [y] at this

private lemma dense_twoSided :
    Dense {c : C | c.1 ∈ closure (cantorSet ∩ Iio c.1) ∧
                   c.1 ∈ closure (cantorSet ∩ Ioi c.1)} := by
  let L : Set ℝ := {x ∈ cantorSet | 𝓝[cantorSet ∩ Iio x] x = ⊥}
  let R : Set ℝ := {x ∈ cantorSet | 𝓝[cantorSet ∩ Ioi x] x = ⊥}
  have hL : L.Countable := countable_setOfPred_isolated_left_within
  have hR : R.Countable := countable_setOfPred_isolated_right_within
  let B : Set C := Subtype.val ⁻¹' (L ∪ R)
  have hB : B.Countable := (hL.union hR).preimage Subtype.val_injective
  have : PerfectSpace (ℕ → Bool) := perfect_bits
  have hsingleton (c : C) : Dense ({c}ᶜ : Set C) := by
    have h : ¬ IsOpen ({cantorSetHomeomorphNatToBool c} : Set (ℕ → Bool)) := by
      intro ho
      obtain ⟨y, hy, hne⟩ := preperfect_iff_nhds.mp
        (PerfectSpace.univ_preperfect (α := ℕ → Bool)) _ (mem_univ _)
          _ (ho.mem_nhds (mem_singleton _))
      exact hne (mem_singleton_iff.mp hy.1)
    rw [dense_iff_closure_eq, closure_compl]
    suffices interior ({c} : Set C) = ∅ by simp [this]
    by_contra hn
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hn
    have hzc : z = c := mem_singleton_iff.mp (interior_subset hz)
    have hi : interior ({c} : Set C) = {c} :=
      subset_antisymm interior_subset (singleton_subset_iff.mpr (hzc ▸ hz))
    exact h (by
      have := cantorSetHomeomorphNatToBool.isOpenMap _ (hi ▸ isOpen_interior)
      simpa using this)
  have : Countable B := hB.to_subtype
  have hd : Dense (⋂ b : B, ({b.1}ᶜ : Set C)) :=
    dense_iInter_of_isOpen (fun _ => isClosed_singleton.isOpen_compl) (fun b => hsingleton b.1)
  apply hd.mono
  intro c hc
  have hnot : c ∉ B := fun h => (mem_iInter.mp hc ⟨c, h⟩) (mem_singleton _)
  rw [mem_ofPred_eq, mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhdsWithin_neBot]
  exact ⟨⟨fun h => hnot (Or.inl ⟨c.2, h⟩)⟩, ⟨fun h => hnot (Or.inr ⟨c.2, h⟩)⟩⟩

private lemma exists_jumps : ∃ d : ℕ → C, DenseRange d ∧
    ∀ n, (d n).1 ∈ closure (cantorSet ∩ Iio (d n).1) ∧
         (d n).1 ∈ closure (cantorSet ∩ Ioi (d n).1) := by
  obtain ⟨D, hsub, hc, hd⟩ := dense_twoSided.exists_countable_dense_subset
  have : Nonempty C := ⟨⟨0, zero_mem_cantorSet⟩⟩
  obtain ⟨d, rfl⟩ := hc.exists_eq_range hd.nonempty
  exact ⟨d, hd, fun n => hsub (mem_range_self n)⟩

private def height (b : ℕ → Bool) : ℝ :=
  Real.ofDigits (fun n => if b n then (1 : Fin 2) else 0)

private lemma continuous_height : Continuous height := by
  unfold height
  exact Real.continuous_ofDigits.comp (continuous_pi fun n =>
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : Fin 2) else 0)).comp
      (continuous_apply n))

private lemma height_mono {a b : ℕ → Bool} (h : ∀ i, a i = true → b i = true) :
    height a ≤ height b := by
  unfold height Real.ofDigits
  apply Summable.tsum_mono Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  intro n
  cases ha : a n <;> cases hb : b n <;> simp [Real.ofDigitsTerm, ha, hb]
  exact (by simpa [hb] using h n ha : False).elim

private lemma height_lt {a b : ℕ → Bool} (h : ∀ i, a i = true → b i = true)
    (n : ℕ) (ha : a n = false) (hb : b n = true) : height a < height b := by
  unfold height Real.ofDigits
  refine Summable.tsum_lt_tsum (i := n) ?_ ?_ Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  · intro i
    cases hai : a i <;> cases hbi : b i <;> simp [Real.ofDigitsTerm, hai, hbi]
    exact (by simpa [hbi] using h i hai : False).elim
  · simp [Real.ofDigitsTerm, ha, hb]

private def low (d : ℕ → C) (c : C) : ℝ := height fun i => decide ((d i).1 < c.1)
private def high (d : ℕ → C) (c : C) : ℝ := height fun i => decide ((d i).1 ≤ c.1)

private lemma low_le_high (d : ℕ → C) (c : C) : low d c ≤ high d c := by
  apply height_mono
  intro i hi
  simp_all [le_of_lt]

private lemma low_lt_high (d : ℕ → C) (n : ℕ) : low d (d n) < high d (d n) := by
  apply height_lt (n := n)
  · intro i hi
    simp_all [le_of_lt]
  · simp
  · simp

private lemma high_le_low (d : ℕ → C) {x y : C} (h : x.1 < y.1) : high d x ≤ low d y := by
  apply height_mono
  intro i hi
  rw [decide_eq_true_eq] at hi ⊢
  exact hi.trans_lt h

private def codes (d : ℕ → C) : Set (C × (ℕ → Bool)) :=
  {p | (∀ i, (d i).1 < p.1.1 → p.2 i = true) ∧
       (∀ i, p.1.1 < (d i).1 → p.2 i = false) ∧
       (∀ i j, d i = d j → p.2 i = p.2 j)}

private lemma codes_closed (d : ℕ → C) : IsClosed (codes d) := by
  have hc : Continuous (fun p : C × (ℕ → Bool) => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hb (i : ℕ) : Continuous (fun p : C × (ℕ → Bool) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have h₁ (i : ℕ) : IsClosed {p : C × (ℕ → Bool) | (d i).1 < p.1.1 → p.2 i = true} := by
    convert
      (isClosed_le hc (continuous_const (y := (d i).1))).union
        (isClosed_eq (hb i) (continuous_const (y := true))) using 1
    ext p; simp [imp_iff_not_or, not_lt]
  have h₂ (i : ℕ) : IsClosed {p : C × (ℕ → Bool) | p.1.1 < (d i).1 → p.2 i = false} := by
    convert
      (isClosed_le (continuous_const (y := (d i).1)) hc).union
        (isClosed_eq (hb i) (continuous_const (y := false))) using 1
    ext p; simp [imp_iff_not_or, not_lt]
  have h₃ (i j : ℕ) : IsClosed {p : C × (ℕ → Bool) | d i = d j → p.2 i = p.2 j} := by
    by_cases h : d i = d j
    · simpa [h] using isClosed_eq (hb i) (hb j)
    · simp [h]
  convert (isClosed_iInter h₁).inter
    ((isClosed_iInter h₂).inter (isClosed_iInter fun i => isClosed_iInter (h₃ i))) using 1
  ext p; simp [codes]

private def barrier (d : ℕ → C) (q : ℚ) : Set (C × ℝ) :=
  (fun p : C × (ℕ → Bool) => (p.1, height p.2 + (q : ℝ))) '' codes d

private lemma barrier_closed (d : ℕ → C) (q : ℚ) : IsClosed (barrier d q) :=
  ((codes_closed d).isCompact.image
    (continuous_fst.prodMk ((continuous_height.comp continuous_snd).add continuous_const))).isClosed

private lemma mem_barrier (d : ℕ → C) (q : ℚ) (c : C) (t : ℝ) :
    (c, t) ∈ barrier d q ↔ t = low d c + (q : ℝ) ∨ t = high d c + (q : ℝ) := by
  constructor
  · rintro ⟨⟨z, b⟩, hb, heq⟩
    have hz : z = c := congrArg Prod.fst heq
    subst z
    have hb' : (∀ i, (d i).1 < c.1 → b i = true) ∧
       (∀ i, c.1 < (d i).1 → b i = false) ∧
       (∀ i j, d i = d j → b i = b j) := hb
    have ht : height b + (q : ℝ) = t := congrArg Prod.snd heq
    by_cases h : ∃ i, d i = c ∧ b i = true
    · obtain ⟨i, hi, hbi⟩ := h
      right
      rw [← ht]
      congr 2
      funext j
      rcases lt_trichotomy (d j).1 c.1 with hlt | he | hgt
      · simp [hb'.1 j hlt, hlt.le]
      · simp [hb'.2.2 j i ((Subtype.ext he).trans hi.symm), hbi, he]
      · simp [hb'.2.1 j hgt, hgt.not_ge]
    · left
      rw [← ht]
      congr 2
      funext j
      rcases lt_trichotomy (d j).1 c.1 with hlt | he | hgt
      · simp [hb'.1 j hlt, hlt]
      · have : b j = false := Bool.eq_false_iff.mpr (fun hj => h ⟨j, Subtype.ext he, hj⟩)
        simp [this, he]
      · simp [hb'.2.1 j hgt, hgt.not_gt]
  · rintro (rfl | rfl)
    · refine ⟨(c, fun i => decide ((d i).1 < c.1)), ⟨?_, ?_, ?_⟩, rfl⟩
      · intro i hi; exact decide_eq_true hi
      · intro i hi; exact decide_eq_false hi.not_gt
      · intro i j hij; simp [hij]
    · refine ⟨(c, fun i => decide ((d i).1 ≤ c.1)), ⟨?_, ?_, ?_⟩, rfl⟩
      · intro i hi; exact decide_eq_true hi.le
      · intro i hi; exact decide_eq_false hi.not_ge
      · intro i j hij; simp [hij]

private lemma nearby_cantor {c : C} {P : Set ℝ}
    (hc : c.1 ∈ closure (cantorSet ∩ P)) {U : Set C} (hU : IsOpen U) (hu : c ∈ U) :
    ∃ x ∈ U, x.1 ∈ P := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hxV, hxC, hxP⟩ := mem_closure_iff_nhds.mp hc _ (hV.mem_nhds hu)
  exact ⟨⟨x, hxC⟩, hxV, hxP⟩

private lemma segment_color {A B : Set (C × ℝ)} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = univ) (c : C) {s t : ℝ} (hst : s ≤ t)
    (hsep : ∀ r ∈ Icc s t, (c, r) ∉ A ∩ B) :
    (c, s) ∈ A ↔ (c, t) ∈ A := by
  let f : ℝ → C × ℝ := fun r => (c, r)
  have hc : Continuous f := continuous_const.prodMk continuous_id
  have hconn : IsPreconnected (f '' Icc s t) := isPreconnected_Icc.image f hc.continuousOn
  have hm : f '' Icc s t ⊆ Bᶜ ∪ Aᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    exact not_and_or.mp (fun h => hsep r hr ⟨h.2, h.1⟩)
  have hc' : ¬ ((f '' Icc s t ∩ Bᶜ).Nonempty ∧ (f '' Icc s t ∩ Aᶜ).Nonempty) := by
    rintro ⟨hu, hv⟩
    obtain ⟨p, _, hpB, hpA⟩ := hconn _ _ hB.isOpen_compl hA.isOpen_compl hm hu hv
    exact (show p ∈ A ∪ B by rw [hcover]; trivial).elim hpA hpB
  have sm : (c, s) ∈ f '' Icc s t := ⟨s, ⟨le_rfl, hst⟩, rfl⟩
  have tm : (c, t) ∈ f '' Icc s t := ⟨t, ⟨hst, le_rfl⟩, rfl⟩
  constructor
  · intro hs
    by_contra ht
    exact hc' ⟨⟨_, sm, fun hb => hsep s ⟨le_rfl, hst⟩ ⟨hs, hb⟩⟩, ⟨_, tm, ht⟩⟩
  · intro ht
    by_contra hs
    exact hc' ⟨⟨_, tm, fun hb => hsep t ⟨hst, le_rfl⟩ ⟨ht, hb⟩⟩, ⟨_, sm, hs⟩⟩

private lemma transfer_colors {A B : Set (C × ℝ)} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = univ) (c : C) (s t : ℝ)
    (hs : (c, s) ∉ A ∩ B) (ht : (c, t) ∉ A ∩ B)
    {P : C → Prop} (hnear : ∀ G : Set C, IsOpen G → c ∈ G → ∃ x ∈ G, P x)
    (hag : ∀ x, P x → ((x, s) ∈ A ↔ (x, t) ∈ A)) :
    (c, s) ∈ A ↔ (c, t) ∈ A := by
  have imp (r u : ℝ) (hr : (c, r) ∉ A ∩ B)
      (heq : ∀ x, P x → ((x, r) ∈ A ↔ (x, u) ∈ A)) :
      (c, r) ∈ A → (c, u) ∈ A := by
    intro hrA
    by_contra huA
    let G : Set C := (fun x => (x, r)) ⁻¹' Bᶜ ∩ (fun x => (x, u)) ⁻¹' Aᶜ
    have ho : IsOpen G :=
      (hB.isOpen_compl.preimage (continuous_id.prodMk continuous_const)).inter
        (hA.isOpen_compl.preimage (continuous_id.prodMk continuous_const))
    obtain ⟨x, hx, hp⟩ := hnear G ho ⟨fun hb => hr ⟨hrA, hb⟩, huA⟩
    have hm : (x, r) ∈ A ∪ B := by rw [hcover]; trivial
    exact hx.2 ((heq x hp).mp (hm.resolve_right hx.1))
  exact ⟨imp s t hs hag, imp t s ht (fun x hx => (hag x hx).symm)⟩

private lemma rectangle_color {A B : Set (C × ℝ)} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = univ) {d : ℕ → C} (hd : DenseRange d)
    (hj : ∀ n, (d n).1 ∈ closure (cantorSet ∩ Iio (d n).1) ∧
                (d n).1 ∈ closure (cantorSet ∩ Ioi (d n).1))
    (q : ℚ) {U : Set C} (hU : IsOpen U) {a b : ℝ}
    (hsub : (A ∩ B) ∩ (U ×ˢ Ioo a b) ⊆ barrier d q)
    {c : C} (hc : c ∈ U) {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hsF : (c, s) ∉ barrier d q) (htF : (c, t) ∉ barrier d q) :
    (c, s) ∈ A ↔ (c, t) ∈ A := by
  have vac (x : C) (r : ℝ) (hx : x ∈ U) (hr : r ∈ Ioo a b)
      (hF : (x, r) ∉ barrier d q) : (x, r) ∉ A ∩ B :=
    fun h => hF (hsub ⟨h, hx, hr⟩)
  have eval_open (r : ℝ) : IsOpen ((fun x : C => (x, r)) ⁻¹' (barrier d q)ᶜ) :=
    (barrier_closed d q).isOpen_compl.preimage (continuous_id.prodMk continuous_const)
  apply transfer_colors hA hB hcover c s t (vac c s hc hs hsF) (vac c t hc ht htF)
    (P := fun x => x ∈ U ∧ (x, s) ∉ barrier d q ∧ (x, t) ∉ barrier d q ∧ x ∈ range d)
  · intro G hG hGc
    let V := G ∩ (U ∩ ((fun x : C => (x, s)) ⁻¹' (barrier d q)ᶜ ∩
                         (fun x : C => (x, t)) ⁻¹' (barrier d q)ᶜ))
    have hV : IsOpen V := hG.inter (hU.inter ((eval_open s).inter (eval_open t)))
    obtain ⟨x, hx, hxD⟩ := dense_iff_inter_open.mp hd V hV ⟨c, hGc, hc, hsF, htF⟩
    exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hxD⟩
  rintro x ⟨hx, hxs, hxt, ⟨n, rfl⟩⟩
  let L := low d (d n) + (q : ℝ)
  let R := high d (d n) + (q : ℝ)
  have hLR : L < R := add_lt_add_of_lt_of_le (low_lt_high d n) le_rfl
  have check (v w : ℝ) (hvw : v ≤ w) (hv : v ∈ Ioo a b) (hw : w ∈ Ioo a b)
      (hvF : (d n, v) ∉ barrier d q) (hwF : (d n, w) ∉ barrier d q)
      (hside : w < R ∨ L < v) : (d n, v) ∈ A ↔ (d n, w) ∈ A := by
    have hV (z : ℝ) (hz : z ∈ Icc v w) : z ∈ Ioo a b :=
      ⟨hv.1.trans_le hz.1, hz.2.trans_lt hw.2⟩
    rcases hside with hr | hl
    · apply transfer_colors hA hB hcover _ _ _ (vac _ _ hx hv hvF) (vac _ _ hx hw hwF)
        (P := fun y => y ∈ U ∧ (d n).1 < y.1)
      · intro G hG hGx
        obtain ⟨y, hy, hlt⟩ := nearby_cantor (hj n).2 (hG.inter hU) ⟨hGx, hx⟩
        exact ⟨y, hy.1, hy.2, hlt⟩
      · intro y hy
        refine segment_color hA hB hcover y hvw fun z hz => vac y z hy.1 (hV z hz) ?_
        have hle : R ≤ low d y + (q : ℝ) := add_le_add (high_le_low d hy.2) le_rfl
        have hlt := hz.2.trans_lt (hr.trans_le hle)
        rw [mem_barrier]
        exact fun h => h.elim hlt.ne (hlt.trans_le (add_le_add (low_le_high d y) (le_refl (q : ℝ)))).ne
    · apply transfer_colors hA hB hcover _ _ _ (vac _ _ hx hv hvF) (vac _ _ hx hw hwF)
        (P := fun y => y ∈ U ∧ y.1 < (d n).1)
      · intro G hG hGx
        obtain ⟨y, hy, hlt⟩ := nearby_cantor (hj n).1 (hG.inter hU) ⟨hGx, hx⟩
        exact ⟨y, hy.1, hy.2, hlt⟩
      · intro y hy
        refine segment_color hA hB hcover y hvw fun z hz => vac y z hy.1 (hV z hz) ?_
        have hle : high d y + (q : ℝ) ≤ L := add_le_add (high_le_low d hy.2) le_rfl
        have hlt := (hle.trans_lt hl).trans_le hz.1
        rw [mem_barrier]
        exact fun h => h.elim ((add_le_add (low_le_high d y) (le_refl (q : ℝ))).trans_lt hlt).ne.symm hlt.ne.symm
  have ordered (v w : ℝ) (hvw : v ≤ w) (hv : v ∈ Ioo a b) (hw : w ∈ Ioo a b)
      (hvF : (d n, v) ∉ barrier d q) (hwF : (d n, w) ∉ barrier d q) :
      (d n, v) ∈ A ↔ (d n, w) ∈ A := by
    by_cases hside : w < R ∨ L < v
    · exact check v w hvw hv hw hvF hwF hside
    · push Not at hside
      obtain ⟨u, huL, huR⟩ := exists_between hLR
      have hvu : v < u := hside.2.trans_lt huL
      have huw : u < w := huR.trans_le hside.1
      have hu : u ∈ Ioo a b := ⟨hv.1.trans hvu, huw.trans hw.2⟩
      have huF : (d n, u) ∉ barrier d q := by
        rw [mem_barrier]
        exact fun h => h.elim huL.ne.symm huR.ne
      exact (check v u hvu.le hv hu hvF huF (Or.inl huR)).trans
        (check u w huw.le hu hw huF hwF (Or.inr huL))
  rcases le_total s t with h | h
  · exact ordered s t h hs ht hxs hxt
  · exact (ordered t s h ht hs hxt hxs).symm

private lemma dense_retained (d : ℕ → C) (c : C) :
    Dense {t : ℝ | ∀ q : ℚ, (c, t) ∉ barrier d q} := by
  let V : ℚ → Set ℝ := fun q => {low d c + (q : ℝ), high d c + (q : ℝ)}
  have hcount : (⋃ q : ℚ, V q).Countable := countable_iUnion fun q => (countable_singleton _).insert _
  convert hcount.dense_compl ℝ using 1
  ext t
  simp [V, mem_barrier]

/- Baire category reduces a hypothetical common boundary to one barrier locally. -/
private lemma no_overlap {d : ℕ → C} (hd : DenseRange d)
    (hj : ∀ n, (d n).1 ∈ closure (cantorSet ∩ Iio (d n).1) ∧
                (d n).1 ∈ closure (cantorSet ∩ Ioi (d n).1))
    (P Q : Set (C × ℝ)) (hD : Dense (P ∪ Q)) {T : Set (C × ℝ)} (hT : IsOpen T)
    (he : closure P ∩ closure Q ⊆ T)
    (hf : closure P ∩ closure Q ⊆ ⋃ q : ℚ, barrier d q)
    (havoid : ∀ x ∈ P ∪ Q, x ∈ T → ∀ q : ℚ, x ∉ barrier d q) :
    Disjoint (closure P) (closure Q) := by
  let A := closure P
  let B := closure Q
  let E := A ∩ B
  have hc : A ∪ B = univ := by rw [← closure_union, hD.closure_eq]
  by_contra hn
  have hne : E.Nonempty := not_disjoint_iff_nonempty_inter.mp hn
  let K (q : ℚ) : Set E := Subtype.val ⁻¹' barrier d q
  have hK (q : ℚ) : IsClosed (K q) := (barrier_closed d q).preimage continuous_subtype_val
  have hKu : ⋃ q : ℚ, K q = univ := eq_univ_iff_forall.mpr fun x =>
    mem_iUnion.mp (hf x.2) |>.elim fun q hq => mem_iUnion.mpr ⟨q, hq⟩
  have hEc : IsClosed E := isClosed_closure.inter isClosed_closure
  let : LocallyCompactSpace E := hEc.locallyCompactSpace
  have : Nonempty E := hne.to_subtype
  obtain ⟨x, hxi⟩ := nonempty_interior_of_iUnion_of_closed hK hKu
  obtain ⟨⟨⟨c, t⟩, hct⟩, hcti⟩ := hxi
  obtain ⟨G, hG, hGe⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (K x)))
  have hGct : (c, t) ∈ G := by
    change (⟨(c, t), hct⟩ : E) ∈ Subtype.val ⁻¹' G
    rwa [hGe]
  obtain ⟨U, V, hU, hV, hcU, htV, hUV⟩ :=
    isOpen_prod_iff.mp (hG.inter hT) c t ⟨hGct, he hct⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV t htV
  let a := t - r
  let b := t + r
  have ht : t ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hbox : U ×ˢ Ioo a b ⊆ G ∩ T := by
    rintro ⟨y, u⟩ ⟨hy, hu⟩
    exact hUV ⟨hy, hrV (by rwa [Real.ball_eq_Ioo])⟩
  have hs : (A ∩ B) ∩ (U ×ˢ Ioo a b) ⊆ barrier d x := by
    intro p hp
    have hpi : (⟨p, hp.1⟩ : E) ∈ interior (K x) := by
      rw [← hGe]
      exact (hbox hp.2).1
    exact (interior_subset hpi : (⟨p, hp.1⟩ : E) ∈ K x)
  obtain ⟨v, hv, hvF⟩ :=
    dense_iff_inter_open.mp (dense_retained d c) (Ioo a b) isOpen_Ioo ⟨t, ht⟩
  have hvNot := hvF x
  have no_second (A' B' Q' : Set (C × ℝ)) (hA' : IsClosed A') (hB' : IsClosed B')
      (hc' : A' ∪ B' = univ) (hs' : (A' ∩ B') ∩ (U ×ˢ Ioo a b) ⊆ barrier d x)
      (hq' : closure Q' = B') (hqsub : Q' ⊆ P ∪ Q)
      (hctB : (c, t) ∈ B') (hvB : (c, v) ∉ B') : False := by
    let W := U ∩ (fun y : C => (y, v)) ⁻¹' (B' ∪ barrier d x)ᶜ
    have hW : IsOpen W := hU.inter ((hB'.union (barrier_closed d x)).isOpen_compl.preimage
      (continuous_id.prodMk continuous_const))
    have hcW : c ∈ W := ⟨hcU, fun h => h.elim hvB hvNot⟩
    have hctcl : (c, t) ∈ closure Q' := hq' ▸ hctB
    obtain ⟨⟨y, u⟩, ⟨hyW, hu⟩, hyQ⟩ := mem_closure_iff_nhds.mp hctcl _
      ((hW.prod isOpen_Ioo).mem_nhds ⟨hcW, ht⟩)
    have huNot := havoid (y, u) (hqsub hyQ) (hbox ⟨hyW.1, hu⟩).2 x
    have hvNot' : (y, v) ∉ barrier d x := fun h => hyW.2 (Or.inr h)
    have hvA' : (y, v) ∈ A' :=
      (show (y, v) ∈ A' ∪ B' by rw [hc']; trivial).resolve_right (fun h => hyW.2 (Or.inl h))
    have huA' := (rectangle_color hA' hB' hc' hd hj x hU hs' hyW.1 hv hu hvNot' huNot).mp hvA'
    have huB' : (y, u) ∈ B' := hq' ▸ subset_closure hyQ
    exact huNot (hs' ⟨⟨huA', huB'⟩, hyW.1, hu⟩)
  by_cases hvB : (c, v) ∈ B
  · have hvA : (c, v) ∉ A := fun h => hvNot (hs ⟨⟨h, hvB⟩, hcU, hv⟩)
    exact no_second B A P isClosed_closure isClosed_closure (by rwa [union_comm])
      (by rwa [inter_comm B A]) rfl subset_union_left hct.1 hvA
  · exact no_second A B Q isClosed_closure isClosed_closure hc hs rfl subset_union_right hct.2 hvB

/- The open part of the level-zero chart contains the barriers, and both endpoint
fibers are retained. -/
private def chartReal (p : C × ℝ) : BH :=
  chart 0 (cantorSetHomeomorphNatToBool p.1) (projIcc 0 1 zero_le_one p.2)

private lemma continuous_chartReal : Continuous chartReal :=
  (continuous_chart 0).comp
    ((cantorSetHomeomorphNatToBool.continuous.comp continuous_fst).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))

private def coords (x : BH) : C × ℝ :=
  (cantorSetHomeomorphNatToBool.symm (bitsAt 0 x), x.1 0)

private lemma chartReal_coords (x : BH) : chartReal (coords x) = x := by
  simpa [chartReal, coords, projIcc_of_mem _ (bh_mem_Icc x 0)] using chart_bitsAt 0 x

private lemma coords_chartReal (c : C) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    coords (chartReal (c, t)) = (c, t) := by
  have he := projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) ⟨ht.1.le, ht.2.le⟩
  let u : Icc (0 : ℝ) 1 := ⟨t, ht.1.le, ht.2.le⟩
  change projIcc (0 : ℝ) 1 zero_le_one t = u at he
  rw [chartReal, he]
  simp [coords, chart_coord_self, bitsAt_chart 0 _ (t := u) ht, u]

private lemma continuousAt_coords {x : BH} (hx : x.1 0 ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt coords x := by
  have hnohalf (n : ℕ) : x.1 (n + 1) ≠ 1 / 2 := by
    have hchart := chart_bitsAt 0 x
    have h := chartAux_mem_Ioo (bitsAt 0 x) hx n
    rw [← chart_coord_add 0 (bitsAt 0 x) ⟨x.1 0, bh_mem_Icc x 0⟩ n,
      hchart, Nat.zero_add] at h
    intro he
    have H := bh_tent x n
    rw [he, tent_half] at H
    exact h.2.ne H.symm
  have hb : ContinuousAt (bitsAt 0) x := by
    apply continuousAt_pi.2
    intro n
    simp only [bitsAt, Nat.zero_add]
    rcases lt_or_gt_of_ne (hnohalf n) with hn | hn
    · have h' : ∀ᶠ z : BH in 𝓝 x, z.1 (n + 1) < 1 / 2 :=
        (continuous_bhCoord (n + 1)).continuousAt.eventually (gt_mem_nhds hn)
      exact continuousAt_const.congr (h'.mono fun z hz => (decide_eq_false hz.not_gt).symm)
    · have h' : ∀ᶠ z : BH in 𝓝 x, 1 / 2 < z.1 (n + 1) :=
        (continuous_bhCoord (n + 1)).continuousAt.eventually (lt_mem_nhds hn)
      exact continuousAt_const.congr (h'.mono fun z hz => (decide_eq_true hz).symm)
  exact (cantorSetHomeomorphNatToBool.symm.continuous.continuousAt.comp hb).prodMk
    (continuous_bhCoord 0).continuousAt

private def inside : Set (C × ℝ) := univ ×ˢ Ioo 0 1

private def W (d : ℕ → C) : Set BH :=
  {x | coords x ∈ inside → ∀ q : ℚ, coords x ∉ barrier d q}

private lemma chartReal_mem {d : ℕ → C} (p : C × ℝ) :
    chartReal p ∈ W d ↔ p ∈ inside → ∀ q : ℚ, p ∉ barrier d q := by
  rcases p with ⟨c, t⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · simp only [W, mem_ofPred_eq, coords_chartReal _ ht]
  · have hpt : (c, t) ∉ inside := fun h => ht h.2
    have hc : coords (chartReal (c, t)) ∉ inside := by
      simp only [inside, mem_prod, mem_univ, true_and, coords, chartReal, chart_coord_self]
      rcases not_and_or.mp ht with h | h
      · simp [projIcc_of_le_left _ (not_lt.mp h)]
      · simp [projIcc_of_right_le _ (not_lt.mp h)]
    simp [W, hc, hpt]

private lemma W_gδ (d : ℕ → C) : IsGδ (W d) := by
  let Box (a b : ℚ) : Set (C × ℝ) :=
    if 0 < a ∧ b < 1 then univ ×ˢ Icc (a : ℝ) (b : ℝ) else ∅
  have hBox (a b : ℚ) : IsCompact (Box a b) := by
    unfold Box
    split_ifs
    · exact isCompact_univ.prod isCompact_Icc
    · exact isCompact_empty
  have hs : W d = ⋂ q : ℚ, ⋂ a : ℚ, ⋂ b : ℚ,
      (chartReal '' (barrier d q ∩ Box a b))ᶜ := by
    ext x
    simp only [W, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro hx q a b ⟨p, ⟨hpF, hpBox⟩, rfl⟩
      have hp : p ∈ inside := by
        unfold Box at hpBox
        split_ifs at hpBox with h
        · exact ⟨mem_univ _, (show (0 : ℝ) < (a : ℝ) by exact_mod_cast h.1).trans_le hpBox.2.1,
            hpBox.2.2.trans_lt (show (b : ℝ) < 1 by exact_mod_cast h.2)⟩
        · exact hpBox.elim
      exact (chartReal_mem p).mp hx hp q hpF
    · intro hx hinside q hF
      have ht : (x.1 0) ∈ Ioo (0 : ℝ) 1 := hinside.2
      obtain ⟨a, ha₀, ha⟩ := exists_rat_btwn ht.1
      obtain ⟨b, hb, hb₁⟩ := exists_rat_btwn ht.2
      have ha' : 0 < a := by exact_mod_cast ha₀
      have hb' : b < 1 := by exact_mod_cast hb₁
      apply hx q a b
      exact ⟨coords x, ⟨hF, by simpa [Box, ha', hb', inside, coords] using ⟨ha.le, hb.le⟩⟩,
        chartReal_coords x⟩
  rw [hs]
  refine IsGδ.iInter fun q => IsGδ.iInter fun a => IsGδ.iInter fun b => ?_
  rw [inter_comm]
  exact (((hBox a b).inter_right (barrier_closed d q)).image
    continuous_chartReal).isClosed.isOpen_compl.isGδ

private lemma chartReal_dense (d : ℕ → C) : Dense (chartReal ⁻¹' W d) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨⟨c, t⟩, ht⟩
  let f : ℝ → C × ℝ := fun r => (c, r)
  have ho : IsOpen (f ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨u, hu, huF⟩ := dense_iff_inter_open.mp (dense_retained d c) _ ho ⟨t, ht⟩
  exact ⟨(c, u), hu, (chartReal_mem (c, u)).2 (fun _ => huF)⟩

private lemma W_dense (d : ℕ → C) : Dense (W d) := by
  intro x
  rw [← chartReal_coords x]
  exact closure_mono (image_preimage_subset _ _)
    (mem_closure_image continuous_chartReal.continuousAt (chartReal_dense d _))

private lemma W_connected {d : ℕ → C} (hd : DenseRange d)
    (hj : ∀ n, (d n).1 ∈ closure (cantorSet ∩ Iio (d n).1) ∧
                (d n).1 ∈ closure (cantorSet ∩ Ioi (d n).1)) :
    IsConnected (W d) := by
  refine ⟨(W_dense d).nonempty, isPreconnected_iff_subset_of_disjoint_closed.mpr ?_⟩
  intro A B hA hB hAB hDis
  let P := W d ∩ A
  let Q := W d ∩ B
  have hPQ : P ∪ Q = W d := subset_antisymm (union_subset inter_subset_left inter_subset_left)
    (fun x hx => (hAB hx).elim (fun ha => Or.inl ⟨hx, ha⟩) (fun hb => Or.inr ⟨hx, hb⟩))
  have hPA : closure P ⊆ A := closure_minimal inter_subset_right hA
  have hQB : closure Q ⊆ B := closure_minimal inter_subset_right hB
  have hclP : closure (chartReal ⁻¹' P) ⊆ chartReal ⁻¹' closure P :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage continuous_chartReal)
  have hclQ : closure (chartReal ⁻¹' Q) ⊆ chartReal ⁻¹' closure Q :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage continuous_chartReal)
  have hnotW (x : C × ℝ) (h : x ∈ closure (chartReal ⁻¹' P) ∩ closure (chartReal ⁻¹' Q)) :
      chartReal x ∉ W d := by
    intro hx
    have he : chartReal x ∈ W d ∩ (A ∩ B) := ⟨hx, hPA (hclP h.1), hQB (hclQ h.2)⟩
    rwa [hDis] at he
  have hdisChart : Disjoint (closure (chartReal ⁻¹' P)) (closure (chartReal ⁻¹' Q)) := by
    refine no_overlap hd hj _ _ ?_ (T := inside) (isOpen_univ.prod isOpen_Ioo) ?_ ?_ ?_
    · rw [← preimage_union, hPQ]
      exact chartReal_dense d
    · intro x hx
      by_contra ht
      exact hnotW x hx ((chartReal_mem x).2 fun ht' => (ht ht').elim)
    · intro x hx
      by_contra hf
      exact hnotW x hx ((chartReal_mem x).2 fun _ q hq => hf (mem_iUnion.mpr ⟨q, hq⟩))
    · intro x hx ht
      have hW : chartReal x ∈ W d := by
        rw [← preimage_union, hPQ] at hx
        exact hx
      exact (chartReal_mem x).mp hW ht
  have hdisBH : Disjoint (closure P) (closure Q) := by
    refine disjoint_left.mpr fun x hxP hxQ => ?_
    have hx : coords x ∈ inside := by
      by_contra h
      have hw : x ∈ W d := fun h' => (h h').elim
      have : x ∈ W d ∩ (A ∩ B) := ⟨hw, hPA hxP, hQB hxQ⟩
      rwa [hDis] at this
    have hc := continuousAt_coords hx.2
    have sub (S : Set BH) : coords '' S ⊆ chartReal ⁻¹' S := by
      rintro _ ⟨y, hy, rfl⟩
      simpa only [mem_preimage, chartReal_coords] using hy
    exact disjoint_left.mp hdisChart
      (closure_mono (sub P) (mem_closure_image hc hxP))
      (closure_mono (sub Q) (mem_closure_image hc hxQ))
  have hcover : (univ : Set BH) ⊆ closure P ∪ closure Q := by
    rw [← closure_union, hPQ, (W_dense d).closure_eq]
  have h := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    isPreconnected_univ _ _ isClosed_closure isClosed_closure hcover hdisBH
  rcases h with h | h
  · exact Or.inl (fun x _ => hPA (h (mem_univ x)))
  · exact Or.inr (fun x _ => hQB (h (mem_univ x)))

private lemma tent_finite_fiber (u : ℝ) : (tent ⁻¹' ({u} : Set ℝ)).Finite := by
  refine ((finite_singleton (u / 2)).insert (1 - u / 2)).subset ?_
  intro t ht
  change tent t = u at ht
  rcases le_total t (1 / 2) with h | h
  · rw [tent_eq_two_mul h] at ht
    exact Or.inr (show t = u / 2 by linarith)
  · rw [tent_eq_two_sub h] at ht
    exact Or.inl (show t = 1 - u / 2 by linarith)

private lemma tent_iterate_finite_fiber (m : ℕ) (u : ℝ) :
    (tent^[m] ⁻¹' ({u} : Set ℝ)).Finite := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ, ← preimage_preimage]
    exact ih.preimage' fun t _ => tent_finite_fiber t

private lemma not_const_on_Ioo (m : ℕ) {a b : ℝ} (hab : a < b) (u : ℝ) :
    ∃ t ∈ Ioo a b, tent^[m] t ≠ u := by
  have hd := (tent_iterate_finite_fiber m u).countable.dense_compl ℝ
  obtain ⟨t, ht, hu⟩ := dense_iff_inter_open.mp hd _ isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨t, ht, hu⟩

private lemma chart_at_level_zero (m : ℕ) (ε : ℕ → Bool) (t : Icc (0 : ℝ) 1) :
    (chart m ε t).1 0 = tent^[m] t.1 := by
  simp [chart, chartVal]

/- A nondegenerate connected subset of a proper subcontinuum spans a vertical interval
in a flow box, where the rational translates meet every such interval. -/
private lemma W_widely (d : ℕ → C) {H : Set BH} (hsub : H ⊆ W d)
    (hconn : IsConnected H) (hnt : H.Nontrivial) : Dense H := by
  by_contra hn
  obtain ⟨m, ε, hε⟩ := proper_subcontinuum_subset_fiber isClosed_closure hconn.closure
    (fun hc => hn (dense_iff_closure_eq.mpr hc))
  let I := (fun x : BH => x.1 m) '' H
  have hI : IsPreconnected I := hconn.isPreconnected.image _ (continuous_bhCoord m).continuousOn
  have hIsub : I ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact bh_mem_Icc x m
  have hIinterval : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ I := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    have hne : x.1 m ≠ y.1 m := by
      intro he
      obtain ⟨s, rfl⟩ := hε (subset_closure hx)
      obtain ⟨t, rfl⟩ := hε (subset_closure hy)
      rw [chart_coord_self, chart_coord_self] at he
      exact hxy (congrArg (chart m ε) (Subtype.ext he))
    have hxI : x.1 m ∈ I := ⟨x, hx, rfl⟩
    have hyI : y.1 m ∈ I := ⟨y, hy, rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, h, Ioo_subset_Icc_self.trans (hI.Icc_subset hxI hyI)⟩
    · exact ⟨_, _, h, Ioo_subset_Icc_self.trans (hI.Icc_subset hyI hxI)⟩
  obtain ⟨a, b, hab, hsI⟩ := hIinterval
  let F : ℝ → BH := fun t => chart m ε (projIcc 0 1 zero_le_one t)
  have hF : Continuous F :=
    ((continuous_chart m).comp (continuous_const.prodMk continuous_id)).comp
      (continuous_projIcc (h := zero_le_one))
  have hFH (t : ℝ) (ht : t ∈ I) : F t ∈ H := by
    obtain ⟨x, hx, hxt⟩ := ht
    obtain ⟨u, rfl⟩ := hε (subset_closure hx)
    change (chart m ε u).1 m = t at hxt
    rw [chart_coord_self] at hxt
    subst t
    simpa [F, projIcc_of_mem _ u.2] using hx
  have hF0 (t : ℝ) (ht : t ∈ I) : (F t).1 0 = tent^[m] t := by
    simp [F, projIcc_of_mem _ (hIsub ht), chart_at_level_zero]
  let J := Ioo a b ∩ (tent^[m]) ⁻¹' Ioo (0 : ℝ) 1
  have hJ : IsOpen J := isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_tent.iterate m))
  have hEnd : ((tent^[m]) ⁻¹' ({0, 1} : Set ℝ)).Finite :=
    ((finite_singleton (1 : ℝ)).insert 0).preimage' fun u _ => tent_iterate_finite_fiber m u
  obtain ⟨t₀, ht₀, ht₀e⟩ := dense_iff_inter_open.mp (hEnd.countable.dense_compl ℝ)
    (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hab)
  have ht₀I : t₀ ∈ I := hsI ht₀
  have ht₀J : t₀ ∈ J := by
    refine ⟨ht₀, ?_⟩
    have hbnd := tent_iterate_mem_Icc m (hIsub ht₀I)
    have hne : tent^[m] t₀ ≠ 0 ∧ tent^[m] t₀ ≠ 1 := by simpa using ht₀e
    exact ⟨lt_of_le_of_ne hbnd.1 hne.1.symm, lt_of_le_of_ne hbnd.2 hne.2⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ t₀ ht₀J
  let V := Ioo (t₀ - r) (t₀ + r)
  have hV : V ⊆ J := by simpa [V, Real.ball_eq_Ioo] using hball
  have ht₀V : t₀ ∈ V := ⟨by linarith, by linarith⟩
  have hVI : V ⊆ I := fun t ht => hsI (hV ht).1
  have hFinside (t : ℝ) (ht : t ∈ V) : (F t).1 0 ∈ Ioo (0 : ℝ) 1 := by
    rw [hF0 t (hVI ht)]
    exact (hV ht).2
  let code : ℝ → (ℕ → Bool) := fun t => bitsAt 0 (F t)
  have hcode : ContinuousOn code V := by
    intro t ht
    have hc := (continuousAt_coords (hFinside t ht)).fst
    have he := (cantorSetHomeomorphNatToBool.continuous.continuousAt.comp hc).comp hF.continuousAt
    apply ContinuousAt.continuousWithinAt
    simpa [Function.comp_def, coords, code] using he
  have hcodes : (code '' V).Subsingleton :=
    (isPreconnected_Ioo.image code hcode).subsingleton
  let c := (coords (F t₀)).1
  have hcoord (t : ℝ) (ht : t ∈ V) : (coords (F t)).1 = c := by
    exact congrArg cantorSetHomeomorphNatToBool.symm
      (hcodes ⟨t, ht, rfl⟩ ⟨t₀, ht₀V, rfl⟩)
  obtain ⟨t₁, ht₁, hne⟩ := not_const_on_Ioo m (show t₀ - r < t₀ + r by linarith)
    (tent^[m] t₀)
  let Y := (tent^[m]) '' V
  have hy : IsPreconnected Y :=
    isPreconnected_Ioo.image _ (continuous_tent.iterate m).continuousOn
  have hYint : ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ Y := by
    have h0 : tent^[m] t₀ ∈ Y := ⟨t₀, ht₀V, rfl⟩
    have h1 : tent^[m] t₁ ∈ Y := ⟨t₁, ht₁, rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, h, Ioo_subset_Icc_self.trans (hy.Icc_subset h1 h0)⟩
    · exact ⟨_, _, h, Ioo_subset_Icc_self.trans (hy.Icc_subset h0 h1)⟩
  obtain ⟨u, v, huv, hYu⟩ := hYint
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show u - low d c < v - low d c by linarith)
  have hmem : low d c + (q : ℝ) ∈ Y := hYu ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, htq⟩ := hmem
  have hW : F t ∈ W d := hsub (hFH t (hVI ht))
  have hct : coords (F t) = (c, low d c + (q : ℝ)) :=
    Prod.ext (hcoord t ht) ((hF0 t (hVI ht)).trans htq)
  exact hW ⟨mem_univ _, hFinside t ht⟩ q
    (hct ▸ (mem_barrier d q c _).2 (Or.inl rfl))

private lemma W_infinite (d : ℕ → C) : (W d).Infinite := by
  intro hfin
  have hW : W d = univ := by rw [← (W_dense d).closure_eq, hfin.isClosed.closure_eq]
  have hfin' := hfin.image (fun x : BH => x.1 0)
  have hsub : Ioo (0 : ℝ) 1 ⊆ (fun x : BH => x.1 0) '' W d := by
    intro t ht
    exact ⟨chart 0 (fun _ => false) ⟨t, ht.1.le, ht.2.le⟩,
      by rw [hW]; trivial, chart_coord_self _ _ _⟩
  exact (Ioo_infinite zero_lt_one) (hfin'.subset hsub)

private lemma image_gδ {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [PerfectlyNormalSpace M] {f : X → M} (hf : IsClosedEmbedding f)
    {S : Set X} (hS : IsGδ S) : IsGδ (f '' S) := by
  obtain ⟨U, hU, hSU⟩ := hS.eq_iInter_nat
  have he : f '' S = range f ∩ ⋂ n, (f '' (U n)ᶜ)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_range_self y, mem_iInter.mpr fun n => ?_⟩
      rintro ⟨z, hz, he⟩
      exact hz ((hf.injective he).symm ▸ (mem_iInter.mp (hSU ▸ hy) n))
    · rintro ⟨⟨y, rfl⟩, hy⟩
      refine ⟨y, ?_, rfl⟩
      rw [hSU, mem_iInter]
      intro n
      by_contra hn
      exact (mem_iInter.mp hy n) ⟨y, hn, rfl⟩
  rw [he]
  exact hf.isClosed_range.isGδ.inter
    (IsGδ.iInter fun n => (hf.isClosedMap _ (hU n).isClosed_compl).isOpen_compl.isGδ)

private lemma punctured_closure {X : Type*} [TopologicalSpace X] [T1Space X]
    {H : Set X} (hH : IsPreconnected H) (hnt : H.Nontrivial) {x : X} (hx : x ∈ closure H) :
    x ∈ closure (H \ {x}) := by
  by_cases hxH : x ∈ H
  · rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hy, hne⟩ := preperfect_iff_nhds.mp
      (hH.preperfect_of_nontrivial hnt) x hxH U hU
    exact ⟨y, hy.1, hy.2, hne⟩
  · rwa [sdiff_singleton_eq_self hxH]

private lemma exists_banach_embedding :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : NormedSpace ℝ M)
      (_ : CompleteSpace M) (_ : TopologicalSpace.SeparableSpace M)
      (f : BH → M), IsClosedEmbedding f := by
  let : MetricSpace BH := TopologicalSpace.metrizableSpaceMetric BH
  let f (x : BH) : C(BH, ℝ) := ⟨fun y => dist x y, continuous_const.dist continuous_id⟩
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by
    apply le_antisymm
    · refine (ContinuousMap.dist_le dist_nonneg).mpr fun z => ?_
      simpa [f, Real.dist_eq] using abs_dist_sub_le x y z
    · have h := ContinuousMap.dist_apply_le_dist (f := f x) (g := f y) y
      simpa [f, Real.dist_eq, abs_of_nonneg (dist_nonneg : 0 ≤ dist x y)] using h
  exact ⟨C(BH, ℝ), inferInstance, inferInstance, inferInstance, inferInstance, f,
    hf.continuous.isClosedEmbedding hf.injective⟩

end
end Mo33928

open Mo33928 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33928.main) := by
  intro claim
  obtain ⟨d, hd, hj⟩ := exists_jumps
  obtain ⟨M, mNorm, mSpace, mComplete, mSeparable, f, hf⟩ := exists_banach_embedding
  let S := f '' W d
  have hSg : IsGδ S := image_gδ hf (W_gδ d)
  have hSi : S.Infinite := (W_infinite d).image hf.injective.injOn
  have hSc : IsConnected S := (W_connected hd hj).image _ hf.continuous.continuousOn
  obtain ⟨H, hHS, _, hHi, hHc, p, ⟨x, _, rfl⟩, hpx⟩ :=
    claim M S hSg hSi hSc
  let G := f ⁻¹' H
  have hGsub : G ⊆ W d := by
    intro y hy
    obtain ⟨z, hz, he⟩ := hHS hy
    exact (hf.injective he) ▸ hz
  have hGI : f '' G = H :=
    image_preimage_eq_of_subset (hHS.trans (image_subset_range _ _))
  have hGc : IsConnected G := by
    refine ⟨?_, hf.isEmbedding.isInducing.isPreconnected_image.mp (hGI ▸ hHc.2)⟩
    exact ((hGI ▸ hHi).of_image f).nonempty
  have hGi : G.Infinite := Set.Infinite.of_image f (hGI ▸ hHi)
  have hxd : x ∈ closure G := W_widely d hGsub hGc hGi.nontrivial x
  have hxcl : f x ∈ closure H := by
    rw [← hGI]
    exact mem_closure_image hf.continuous.continuousAt hxd
  exact hpx (punctured_closure hHc.2 hHi.nontrivial hxcl)
