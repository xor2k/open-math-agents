import OMAStatements.S_mo_231625

/-!
# A minimal self-similar structure with a fixed point in its critical set

We realize the self-similar structure concretely in ℝ × ℝ as the attractor K of three
1/2-contractive affine maps on the standard 2-simplex:
  F₀(x, y) = ((x + y)/4, y/12),
  F₁(x, y) = (y/12, (1 - x)/4),
  F₂(x, y) = ((3 + x)/4, y/4).
The fixed point (0, 0) of F₀ satisfies F₁(1, 0) = (0, 0) with (1, 0) = F₂(1, 0) ∈ K,
so (0, 0) lies in F₀(K) ∩ F₁(K). Addresses with infinitely many 1s have unique addresses
and are dense in {0, 1, 2}^ℕ, yielding minimality.
-/

namespace OMA.mo_231625

open OMA.S_mo_231625

def S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma isClosed_S : IsClosed S := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  exact h1.inter (h2.inter h3)

lemma zero_mem_S : ((0 : ℝ), (0 : ℝ)) ∈ S := by simp [S]

lemma one_zero_mem_S : ((1 : ℝ), (0 : ℝ)) ∈ S := by simp [S]

lemma dist_le_one_of_mem_S {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) : dist p q ≤ 1 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases hp with ⟨hp1, hp2, hp12⟩
  rcases hq with ⟨hq1, hq2, hq12⟩
  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

noncomputable def f (i : Fin 3) (p : ℝ × ℝ) : ℝ × ℝ :=
  match i with
  | 0 => ((p.1 + p.2) / 4, p.2 / 12)
  | 1 => (p.2 / 12, (1 - p.1) / 4)
  | 2 => ((3 + p.1) / 4, p.2 / 4)

lemma f_mapsTo (i : Fin 3) {p : ℝ × ℝ} (hp : p ∈ S) : f i p ∈ S := by
  rcases hp with ⟨hp1, hp2, hp12⟩
  fin_cases i <;> simp only [f, S, Set.mem_ofPred_eq] <;>
    refine ⟨by linarith, by linarith, by linarith⟩

lemma f_injective (i : Fin 3) : Function.Injective (f i) := by
  intro p q hpq
  fin_cases i <;> simp only [f, Prod.mk.injEq] at hpq <;> ext <;> linarith

lemma f_dist_le (i : Fin 3) (p q : ℝ × ℝ) : dist (f i p) (f i q) ≤ (1 / 2) * dist p q := by
  have h1 : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  fin_cases i <;> simp only [f] <;> apply max_le <;> rw [abs_le] <;>
    constructor <;> linarith

lemma continuous_f (i : Fin 3) : Continuous (f i) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨2 * ε, by positivity, fun q hq => ?_⟩
  calc dist (f i q) (f i p) ≤ (1 / 2) * dist q p := f_dist_le i q p
    _ < (1 / 2) * (2 * ε) := by linarith
    _ = ε := by ring

lemma f0_zero : f 0 (0, 0) = (0, 0) := by simp [f]

lemma f1_one_zero : f 1 (1, 0) = (0, 0) := by simp [f]

lemma f2_one_zero : f 2 (1, 0) = (1, 0) := by simp [f]; norm_num

lemma f0_prop {p : ℝ × ℝ} (hp : p ∈ S) : 3 * (f 0 p).2 ≤ (f 0 p).1 ∧ (f 0 p).1 ≤ 1 / 4 := by
  rcases hp with ⟨hp1, hp2, hp12⟩
  simp only [f]
  constructor <;> linarith

lemma f1_prop {p : ℝ × ℝ} (hp : p ∈ S) : 3 * (f 1 p).1 ≤ (f 1 p).2 ∧ (f 1 p).1 ≤ 1 / 12 := by
  rcases hp with ⟨hp1, hp2, hp12⟩
  simp only [f]
  constructor <;> linarith

lemma f2_prop {p : ℝ × ℝ} (hp : p ∈ S) : 3 / 4 ≤ (f 2 p).1 := by
  simp only [f]
  linarith [hp.1]

lemma f_inter_eq_zero {i j : Fin 3} {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hij : i ≠ j) (heq : f i p = f j q) : f i p = (0, 0) := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · have h0 := f0_prop hp
    have h1 := f1_prop hq
    change f 0 p = f 1 q at heq
    rw [← heq] at h1
    have h0' := f_mapsTo 0 hp
    have hx : (f 0 p).1 = 0 := by linarith [h0.1, h1.1, h0'.1, h0'.2.1]
    have hy : (f 0 p).2 = 0 := by linarith [h0.1, h1.1, h0'.1, h0'.2.1]
    exact Prod.ext hx hy
  · have h0 := f0_prop hp
    have h2 := f2_prop hq
    change f 0 p = f 2 q at heq
    rw [← heq] at h2
    linarith [h0.2]
  · have h1 := f1_prop hp
    have h0 := f0_prop hq
    change f 1 p = f 0 q at heq
    rw [← heq] at h0
    have h1' := f_mapsTo 1 hp
    have hx : (f 1 p).1 = 0 := by linarith [h0.1, h1.1, h1'.1, h1'.2.1]
    have hy : (f 1 p).2 = 0 := by linarith [h0.1, h1.1, h1'.1, h1'.2.1]
    exact Prod.ext hx hy
  · have h1 := f1_prop hp
    have h2 := f2_prop hq
    change f 1 p = f 2 q at heq
    rw [← heq] at h2
    linarith [h1.2]
  · have h2 := f2_prop hp
    have h0 := f0_prop hq
    change f 2 p = f 0 q at heq
    rw [← heq] at h0
    linarith [h0.2]
  · have h2 := f2_prop hp
    have h1 := f1_prop hq
    change f 2 p = f 1 q at heq
    rw [← heq] at h1
    linarith [h1.2]

lemma f0_ne_one_zero {p : ℝ × ℝ} (hp : p ∈ S) : f 0 p ≠ (1, 0) := by
  intro h
  have h0 := f0_prop hp
  rw [h] at h0
  norm_num at h0

lemma f1_ne_one_zero {p : ℝ × ℝ} (hp : p ∈ S) : f 1 p ≠ (1, 0) := by
  intro h
  have h1 := f1_prop hp
  rw [h] at h1
  norm_num at h1

lemma f2_ne_zero {p : ℝ × ℝ} (hp : p ∈ S) : f 2 p ≠ (0, 0) := by
  intro h
  have h2 := f2_prop hp
  rw [h] at h2
  norm_num at h2

def shift (n : ℕ) (a : ℕ → Fin 3) : ℕ → Fin 3 := fun k => a (k + n)

lemma shift_zero (a : ℕ → Fin 3) : shift 0 a = a := by
  ext k; simp [shift]

lemma prepend_shift_one (a : ℕ → Fin 3) : prepend (a 0) (shift 1 a) = a := by
  ext k
  cases k with
  | zero => rfl
  | succ m => simp [prepend, shift]

lemma shift_prepend (i : Fin 3) (a : ℕ → Fin 3) : shift 1 (prepend i a) = a := by
  ext k; simp [shift, prepend]

noncomputable def evalWord : (ℕ → Fin 3) → ℕ → (ℝ × ℝ) → (ℝ × ℝ)
  | _, 0, p => p
  | a, n + 1, p => f (a 0) (evalWord (shift 1 a) n p)

lemma evalWord_prepend (i : Fin 3) (a : ℕ → Fin 3) (n : ℕ) (p : ℝ × ℝ) :
    evalWord (prepend i a) (n + 1) p = f i (evalWord a n p) := by
  simp [evalWord, prepend, shift_prepend]

lemma evalWord_mem_S (a : ℕ → Fin 3) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ S) :
    evalWord a n p ∈ S := by
  induction n generalizing a with
  | zero => exact hp
  | succ n ih => exact f_mapsTo (a 0) (ih (shift 1 a))

lemma evalWord_dist_le (a : ℕ → Fin 3) (n : ℕ) (p q : ℝ × ℝ) :
    dist (evalWord a n p) (evalWord a n q) ≤ (1 / 2 : ℝ) ^ n * dist p q := by
  induction n generalizing a with
  | zero => simp [evalWord]
  | succ n ih =>
      calc dist (evalWord a (n + 1) p) (evalWord a (n + 1) q)
          = dist (f (a 0) (evalWord (shift 1 a) n p)) (f (a 0) (evalWord (shift 1 a) n q)) := rfl
        _ ≤ (1 / 2) * dist (evalWord (shift 1 a) n p) (evalWord (shift 1 a) n q) :=
            f_dist_le _ _ _
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * dist p q) :=
            mul_le_mul_of_nonneg_left (ih (shift 1 a)) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * dist p q := by ring

lemma evalWord_cauchy (a : ℕ → Fin 3) :
    CauchySeq (fun n => evalWord a n (0, 0)) := by
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n => ?_
  have h1 : ∀ b : ℕ → Fin 3, dist (evalWord b 0 (0, 0)) (evalWord b 1 (0, 0)) ≤ 1 := fun b =>
    dist_le_one_of_mem_S zero_mem_S (evalWord_mem_S b 1 zero_mem_S)
  have h_eq : ∀ m b p, evalWord b (m + 1) p =
      evalWord b m (evalWord (shift m b) 1 p) := by
    intro m
    induction m with
    | zero => intro b p; simp [evalWord, shift_zero]
    | succ m ih =>
        intro b p
        calc evalWord b (m + 2) p
            = f (b 0) (evalWord (shift 1 b) (m + 1) p) := rfl
          _ = f (b 0) (evalWord (shift 1 b) m (evalWord (shift m (shift 1 b)) 1 p)) := by
              rw [ih (shift 1 b) p]
          _ = evalWord b (m + 1) (evalWord (shift (m + 1) b) 1 p) := by
              have hs : shift m (shift 1 b) = shift (m + 1) b := by
                ext k; simp [shift]; ring_nf
              rw [hs]; rfl
  rw [h_eq n a (0, 0)]
  calc dist (evalWord a n (0, 0)) (evalWord a n (evalWord (shift n a) 1 (0, 0)))
      ≤ (1 / 2 : ℝ) ^ n * dist (0, 0) (evalWord (shift n a) 1 (0, 0)) :=
        evalWord_dist_le a n _ _
    _ ≤ (1 / 2 : ℝ) ^ n * 1 :=
        mul_le_mul_of_nonneg_left (h1 (shift n a)) (by positivity)
    _ = 1 * (1 / 2 : ℝ) ^ n := by ring

noncomputable def pi0 (a : ℕ → Fin 3) : ℝ × ℝ :=
  Filter.limUnder Filter.atTop (fun n => evalWord a n (0, 0))

lemma tendsto_evalWord_pi0 (a : ℕ → Fin 3) :
    Filter.Tendsto (fun n => evalWord a n (0, 0)) Filter.atTop (nhds (pi0 a)) :=
  (evalWord_cauchy a).tendsto_limUnder

lemma pi0_mem_S (a : ℕ → Fin 3) : pi0 a ∈ S :=
  isClosed_S.mem_of_tendsto (tendsto_evalWord_pi0 a)
    (Filter.Eventually.of_forall fun n => evalWord_mem_S a n zero_mem_S)

lemma pi0_prepend (i : Fin 3) (a : ℕ → Fin 3) : pi0 (prepend i a) = f i (pi0 a) := by
  have h1 : Filter.Tendsto (fun n => evalWord (prepend i a) (n + 1) (0, 0))
      Filter.atTop (nhds (pi0 (prepend i a))) :=
    (tendsto_evalWord_pi0 (prepend i a)).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n => f i (evalWord a n (0, 0)))
      Filter.atTop (nhds (f i (pi0 a))) :=
    (continuous_f i).continuousAt.tendsto.comp (tendsto_evalWord_pi0 a)
  have h1' : Filter.Tendsto (fun n => f i (evalWord a n (0, 0)))
      Filter.atTop (nhds (pi0 (prepend i a))) := by
    simpa only [evalWord_prepend] using h1
  exact tendsto_nhds_unique h1' h2

lemma pi0_unfold (a : ℕ → Fin 3) : pi0 a = f (a 0) (pi0 (shift 1 a)) := by
  calc pi0 a = pi0 (prepend (a 0) (shift 1 a)) := by rw [prepend_shift_one]
    _ = f (a 0) (pi0 (shift 1 a)) := pi0_prepend (a 0) (shift 1 a)

lemma evalWord_pi0_shift (a : ℕ → Fin 3) (n : ℕ) :
    evalWord a n (pi0 (shift n a)) = pi0 a := by
  induction n generalizing a with
  | zero => simp [evalWord, shift_zero]
  | succ n ih =>
      have hs : shift n (shift 1 a) = shift (n + 1) a := by
        ext k; simp [shift]; ring_nf
      calc evalWord a (n + 1) (pi0 (shift (n + 1) a))
          = f (a 0) (evalWord (shift 1 a) n (pi0 (shift n (shift 1 a)))) := by
              rw [hs]; rfl
        _ = f (a 0) (pi0 (shift 1 a)) := by rw [ih (shift 1 a)]
        _ = pi0 a := (pi0_unfold a).symm

lemma evalWord_congr {a b : ℕ → Fin 3} {n : ℕ} (h : ∀ k < n, a k = b k) (p : ℝ × ℝ) :
    evalWord a n p = evalWord b n p := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
      dsimp [evalWord]
      rw [h 0 (Nat.zero_lt_succ n)]
      congr 1
      exact ih (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))

lemma continuous_pi0 : Continuous pi0 := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have htend : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let O : Set (ℕ → Fin 3) := ((Finset.range N : Finset ℕ) : Set ℕ).pi (fun k => ({a k} : Set (Fin 3)))
  have hO_open : IsOpen O :=
    isOpen_set_pi (Finset.finite_toSet _) (fun _ _ => isOpen_discrete _)
  have ha_O : a ∈ O := fun k _ => Set.mem_singleton _
  refine Filter.eventually_of_mem (hO_open.mem_nhds ha_O) fun b hb => ?_
  have h_agree : ∀ k < N, b k = a k := fun k hk =>
    Set.mem_singleton_iff.mp (hb k (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)))
  calc dist (pi0 b) (pi0 a)
      = dist (evalWord b N (pi0 (shift N b))) (evalWord a N (pi0 (shift N a))) := by
        rw [evalWord_pi0_shift, evalWord_pi0_shift]
    _ = dist (evalWord a N (pi0 (shift N b))) (evalWord a N (pi0 (shift N a))) := by
        rw [evalWord_congr h_agree]
    _ ≤ (1 / 2 : ℝ) ^ N * dist (pi0 (shift N b)) (pi0 (shift N a)) :=
        evalWord_dist_le a N _ _
    _ ≤ (1 / 2 : ℝ) ^ N * 1 :=
        mul_le_mul_of_nonneg_left (dist_le_one_of_mem_S (pi0_mem_S _) (pi0_mem_S _)) (by positivity)
    _ = (1 / 2 : ℝ) ^ N := mul_one _
    _ < ε := hN

lemma pi0_const_zero : pi0 (fun _ => 0) = (0, 0) := by
  have h_const : ∀ n, evalWord (fun _ => 0) n (0, 0) = (0, 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        calc evalWord (fun _ => 0) (n + 1) (0, 0)
            = f 0 (evalWord (fun _ => 0) n (0, 0)) := rfl
          _ = f 0 (0, 0) := by rw [ih]
          _ = (0, 0) := f0_zero
  have ht : Filter.Tendsto (fun n => evalWord (fun _ => 0) n (0, 0))
      Filter.atTop (nhds ((0, 0) : ℝ × ℝ)) := by
    simp_rw [h_const]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_evalWord_pi0 _) ht

lemma pi0_const_two : pi0 (fun _ => 2) = (1, 0) := by
  have h_const : ∀ n, evalWord (fun _ => 2) n (1, 0) = (1, 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        calc evalWord (fun _ => 2) (n + 1) (1, 0)
            = f 2 (evalWord (fun _ => 2) n (1, 0)) := rfl
          _ = f 2 (1, 0) := by rw [ih]
          _ = (1, 0) := f2_one_zero
  have h_dist : ∀ n, dist (evalWord (fun _ => 2) n (0, 0)) (1, 0) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    rw [← h_const n]
    calc dist (evalWord (fun _ => 2) n (0, 0)) (evalWord (fun _ => 2) n (1, 0))
        ≤ (1 / 2 : ℝ) ^ n * dist (0, 0) (1, 0) := evalWord_dist_le _ _ _ _
      _ ≤ (1 / 2 : ℝ) ^ n * 1 :=
          mul_le_mul_of_nonneg_left (dist_le_one_of_mem_S zero_mem_S one_zero_mem_S) (by positivity)
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  have h_dist_tend : Filter.Tendsto (fun n => dist (evalWord (fun _ => 2) n (0, 0)) (1, 0))
      Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact squeeze_zero (fun _ => dist_nonneg) h_dist ht
  have ht2 : Filter.Tendsto (fun n => evalWord (fun _ => 2) n (0, 0))
      Filter.atTop (nhds ((1, 0) : ℝ × ℝ)) := tendsto_iff_dist_tendsto_zero.mpr h_dist_tend
  exact tendsto_nhds_unique (tendsto_evalWord_pi0 _) ht2

def U : Set (ℕ → Fin 3) := {a | ∀ k, ∃ m ≥ k, a m = 1}

lemma shift_mem_U {a : ℕ → Fin 3} (ha : a ∈ U) (n : ℕ) : shift n a ∈ U := by
  intro k
  obtain ⟨m, hm, h1⟩ := ha (k + n)
  refine ⟨m - n, by omega, ?_⟩
  dsimp [shift]
  have : m - n + n = m := by omega
  rw [this, h1]

lemma pi0_ne_one_zero {a : ℕ → Fin 3} (ha : a ∈ U) : pi0 a ≠ (1, 0) := by
  intro h
  have h_all_two : ∀ m (b : ℕ → Fin 3), pi0 b = (1, 0) → b m = 2 := by
    intro m
    induction m with
    | zero =>
        intro b hb
        rw [pi0_unfold b] at hb
        match h0 : b 0 with
        | 0 => rw [h0] at hb; exact absurd hb (f0_ne_one_zero (pi0_mem_S _))
        | 1 => rw [h0] at hb; exact absurd hb (f1_ne_one_zero (pi0_mem_S _))
        | 2 => rfl
    | succ m ih =>
        intro b hb
        rw [pi0_unfold b] at hb
        have hb0 : b 0 = 2 := by
          match h0 : b 0 with
          | 0 => rw [h0] at hb; exact absurd hb (f0_ne_one_zero (pi0_mem_S _))
          | 1 => rw [h0] at hb; exact absurd hb (f1_ne_one_zero (pi0_mem_S _))
          | 2 => rfl
        rw [hb0, ← f2_one_zero] at hb
        have h_tail : pi0 (shift 1 b) = (1, 0) := f_injective 2 hb
        exact ih (shift 1 b) h_tail
  obtain ⟨m, _, hm1⟩ := ha 0
  have hm2 := h_all_two m a h
  rw [hm1] at hm2
  contradiction

lemma pi0_ne_zero {a : ℕ → Fin 3} (ha : a ∈ U) : pi0 a ≠ (0, 0) := by
  have h_aux : ∀ m (a : ℕ → Fin 3), a ∈ U → a m = 1 → pi0 a ≠ (0, 0) := by
    intro m
    induction m with
    | zero =>
        intro a ha hm1 h0
        rw [pi0_unfold a, hm1] at h0
        have h_eq : f 1 (pi0 (shift 1 a)) = f 1 (1, 0) := by rw [f1_one_zero]; exact h0
        exact pi0_ne_one_zero (shift_mem_U ha 1) (f_injective 1 h_eq)
    | succ m ih =>
        intro a ha hm1 h0
        rw [pi0_unfold a] at h0
        match ha0 : a 0 with
        | 0 =>
            rw [ha0, ← f0_zero] at h0
            have h_tail : pi0 (shift 1 a) = (0, 0) := f_injective 0 h0
            have hm1' : (shift 1 a) m = 1 := by simp [shift, hm1]
            exact ih (shift 1 a) (shift_mem_U ha 1) hm1' h_tail
        | 1 =>
            rw [ha0, ← f1_one_zero] at h0
            have h_tail : pi0 (shift 1 a) = (1, 0) := f_injective 1 h0
            exact pi0_ne_one_zero (shift_mem_U ha 1) h_tail
        | 2 =>
            rw [ha0] at h0
            exact f2_ne_zero (pi0_mem_S _) h0
  obtain ⟨m, _, hm1⟩ := ha 0
  exact h_aux m a ha hm1

lemma pi0_eq_imp_eq_of_mem_U {a b : ℕ → Fin 3} (ha : a ∈ U) (hab : pi0 b = pi0 a) : b = a := by
  have h_shift_eq : ∀ k, pi0 (shift k b) = pi0 (shift k a) := by
    intro k
    induction k with
    | zero => simpa [shift_zero] using hab
    | succ k ih =>
        have ha_k : shift k a ∈ U := shift_mem_U ha k
        have h_unfold : f ((shift k b) 0) (pi0 (shift 1 (shift k b))) =
            f ((shift k a) 0) (pi0 (shift 1 (shift k a))) := by
          rw [← pi0_unfold (shift k b), ← pi0_unfold (shift k a), ih]
        have h_nz : f ((shift k a) 0) (pi0 (shift 1 (shift k a))) ≠ (0, 0) := by
          rw [← pi0_unfold (shift k a)]
          exact pi0_ne_zero ha_k
        have h_idx : (shift k b) 0 = (shift k a) 0 := by
          by_contra hne
          have hzero := f_inter_eq_zero (pi0_mem_S _) (pi0_mem_S _) hne h_unfold
          exact h_nz (h_unfold.symm.trans hzero)
        rw [h_idx] at h_unfold
        have h_inj := f_injective ((shift k a) 0) h_unfold
        have hs1 : shift 1 (shift k b) = shift (k + 1) b := by ext m; simp [shift]; ring_nf
        have hs2 : shift 1 (shift k a) = shift (k + 1) a := by ext m; simp [shift]; ring_nf
        rwa [hs1, hs2] at h_inj
  funext k
  have h_k := h_shift_eq k
  have ha_k : shift k a ∈ U := shift_mem_U ha k
  have h_unfold : f ((shift k b) 0) (pi0 (shift 1 (shift k b))) =
      f ((shift k a) 0) (pi0 (shift 1 (shift k a))) := by
    rw [← pi0_unfold (shift k b), ← pi0_unfold (shift k a), h_k]
  have h_nz : f ((shift k a) 0) (pi0 (shift 1 (shift k a))) ≠ (0, 0) := by
    rw [← pi0_unfold (shift k a)]
    exact pi0_ne_zero ha_k
  by_contra hne
  have hne' : (shift k b) 0 ≠ (shift k a) 0 := by
    change b (0 + k) ≠ a (0 + k)
    rwa [zero_add]
  have hzero := f_inter_eq_zero (pi0_mem_S _) (pi0_mem_S _) hne' h_unfold
  exact h_nz (h_unfold.symm.trans hzero)

lemma dense_U : Dense U := by
  rw [dense_iff_inter_open]
  intro W hW_open hW_ne
  obtain ⟨a, ha⟩ := hW_ne
  rw [isOpen_pi_iff] at hW_open
  obtain ⟨I, u, hu, hIu⟩ := hW_open a ha
  let b : ℕ → Fin 3 := fun k => if k ∈ I then a k else 1
  refine ⟨b, hIu fun k hk => ?_, fun k => ?_⟩
  · simp only [b, Finset.mem_coe.mp hk, ↓reduceIte]
    exact (hu k hk).2
  · refine ⟨max k (I.sup id + 1), le_max_left _ _, ?_⟩
    have hm_not : max k (I.sup id + 1) ∉ I := by
      intro hm
      have hle : max k (I.sup id + 1) ≤ I.sup id := Finset.le_sup (f := id) hm
      have hlt : I.sup id < max k (I.sup id + 1) :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      omega
    simp [b, hm_not]

end OMA.mo_231625

theorem OMA.solution : type_of% @OMA.S_mo_231625.main := by
  let K := {p : ℝ × ℝ // p ∈ Set.range OMA.mo_231625.pi0}
  have hK_compact : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isCompact_range OMA.mo_231625.continuous_pi0)
  let F : Fin 3 → K → K := fun i x =>
    ⟨OMA.mo_231625.f i x.1, by
      obtain ⟨a, ha⟩ := x.2
      exact ⟨OMA.S_mo_231625.prepend i a, by rw [OMA.mo_231625.pi0_prepend, ha]⟩⟩
  let π : (ℕ → Fin 3) → K := fun a => ⟨OMA.mo_231625.pi0 a, a, rfl⟩
  refine ⟨K, inferInstance, hK_compact, 3, F, π, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.mo_231625.continuous_pi0.subtype_mk _
  · rintro ⟨p, a, rfl⟩
    exact ⟨a, rfl⟩
  · intro i
    constructor
    · exact ((OMA.mo_231625.continuous_f i).comp continuous_subtype_val).subtype_mk _
    · intro x y hxy
      apply Subtype.ext
      exact OMA.mo_231625.f_injective i (congrArg Subtype.val hxy)
  · intro i a
    apply Subtype.ext
    exact OMA.mo_231625.pi0_prepend i a
  · intro A hA_closed hA_surj
    have hU_sub : OMA.mo_231625.U ⊆ A := by
      intro a ha
      have h_mem : π a ∈ π '' A := by rw [hA_surj]; trivial
      obtain ⟨b, hbA, hba⟩ := h_mem
      have h_eq : b = a := OMA.mo_231625.pi0_eq_imp_eq_of_mem_U ha (congrArg Subtype.val hba)
      rwa [← h_eq]
    have h_univ : Set.univ ⊆ A := by
      rw [← OMA.mo_231625.dense_U.closure_eq]
      exact closure_minimal hU_sub hA_closed
    exact Set.eq_univ_iff_forall.mpr fun a => h_univ trivial
  · refine ⟨π (fun _ => 0), 0, 0, 1, ?_, by decide, ?_, ?_⟩
    · apply Subtype.ext
      change OMA.mo_231625.f 0 (OMA.mo_231625.pi0 (fun _ => 0)) =
        OMA.mo_231625.pi0 (fun _ => 0)
      rw [OMA.mo_231625.pi0_const_zero, OMA.mo_231625.f0_zero]
    · exact ⟨π (fun _ => 0), by
        apply Subtype.ext
        change OMA.mo_231625.f 0 (OMA.mo_231625.pi0 (fun _ => 0)) =
          OMA.mo_231625.pi0 (fun _ => 0)
        rw [OMA.mo_231625.pi0_const_zero, OMA.mo_231625.f0_zero]⟩
    · exact ⟨π (fun _ => 2), by
        apply Subtype.ext
        change OMA.mo_231625.f 1 (OMA.mo_231625.pi0 (fun _ => 2)) =
          OMA.mo_231625.pi0 (fun _ => 0)
        rw [OMA.mo_231625.pi0_const_two, OMA.mo_231625.pi0_const_zero, OMA.mo_231625.f1_one_zero]⟩
