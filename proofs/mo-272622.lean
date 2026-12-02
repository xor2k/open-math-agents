import OMAStatements.S_mo_272622
import Mathlib

namespace OMA.P_mo_272622

open OMA.S_mo_272622

private lemma orient_orient (V : State → ℝ) (s : State) : orient V (orient V s) = s := by
  rcases s with _ | ⟨n, b⟩
  · rfl
  · by_cases h : V (leaf n) ≤ V (hub n) <;> cases b <;> simp [orient, h]

private lemma orient_weight (V : State → ℝ) (s : State) : weight (orient V s) = weight s := by
  rcases s with _ | ⟨n, b⟩ <;> rfl

private lemma orient_layer (V : State → ℝ) (s : State) : layer (orient V s) = layer s := by
  rcases s with _ | ⟨n, b⟩ <;> rfl

private lemma orient_eq_base (V : State → ℝ) (s : State) : orient V s = base ↔ s = base := by
  rcases s with _ | ⟨n, b⟩ <;> simp [orient, base]

private lemma weight_pos (s : State) : 0 < weight s := by
  rcases s with _ | ⟨n, b⟩ <;> simp only [weight, layerWeight] <;> positivity

private lemma weight_total :
    weight base + (∑' n : ℕ, (weight (leaf n) + weight (hub n))) = 1 := by
  have h := (hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left
    (1 / 4 : ℝ)
  simp only [weight, base, leaf, hub, layerWeight]
  simp_rw [← add_mul]
  have hc : (1 / 8 : ℝ) + 1 / 8 = 1 / 4 := by norm_num
  rw [hc, h.tsum_eq]
  norm_num

private lemma rowMass_cons (a : State × ℝ) (r : List (State × ℝ)) (t : State) :
    rowMass (a :: r) t = (if t = a.1 then a.2 else 0) + rowMass r t := rfl

private lemma rowMean_cons (a : State × ℝ) (r : List (State × ℝ)) (f : State → ℝ) :
    rowMean (a :: r) f = a.2 * f a.1 + rowMean r f := rfl

private lemma rowMass_hasSum (r : List (State × ℝ)) (f : State → ℝ) :
    HasSum (fun t => rowMass r t * f t) (rowMean r f) := by
  induction r with
  | nil => simp [rowMass, rowMean]
  | cons a r ih =>
    rw [rowMean_cons]
    convert (hasSum_ite_eq a.1 (a.2 * f a.1)).add ih using 1
    ext t
    rw [rowMass_cons, add_mul]
    by_cases h : t = a.1 <;> simp [h]

private lemma row_probs_pos (s : State) (a : State × ℝ) (ha : a ∈ row s) : 0 < a.2 := by
  rcases s with _ | ⟨n, b⟩
  · simp only [row, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> norm_num
  cases b
  · simp only [row, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> norm_num
  · simp only [row, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num

private lemma rowMass_nonneg (r : List (State × ℝ)) (h : ∀ a ∈ r, 0 ≤ a.2) (t : State) :
    0 ≤ rowMass r t := by
  induction r with
  | nil => simp [rowMass]
  | cons a r ih =>
    rw [rowMass_cons]
    have hr := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases ht : t = a.1
    · subst t
      simp only [if_true]
      exact add_nonneg (h a (by simp)) hr
    · simpa [ht] using hr

private lemma rowMass_ge_of_mem {r : List (State × ℝ)} (h : ∀ a ∈ r, 0 ≤ a.2)
    {a : State × ℝ} (ha : a ∈ r) : a.2 ≤ rowMass r a.1 := by
  induction r with
  | nil => simp at ha
  | cons b r ih =>
    rw [rowMass_cons]
    have hr : ∀ c ∈ r, 0 ≤ c.2 := fun c hc => h c (List.mem_cons_of_mem _ hc)
    rcases List.mem_cons.mp ha with rfl | har
    · simpa using rowMass_nonneg r hr a.1
    · have hb := h b (List.mem_cons_self ..)
      have hi := ih hr har
      by_cases he : a.1 = b.1 <;> simp only [he, if_true, if_false, zero_add]
      · rw [he] at hi
        linarith
      · exact hi

private lemma canon_nonneg (s t : State) : 0 ≤ canon s t :=
  rowMass_nonneg (row s) (fun a ha => (row_probs_pos s a ha).le) t

private lemma canon_pos_of_mem {s t : State} {p : ℝ} (h : (t, p) ∈ row s) :
    0 < canon s t :=
  (row_probs_pos s (t, p) h).trans_le
    (rowMass_ge_of_mem (fun a ha => (row_probs_pos s a ha).le) h)

private lemma canon_diagonal (s : State) : 0 < canon s s := by
  rcases s with _ | ⟨n, b⟩
  · exact canon_pos_of_mem (p := 15 / 16) (by simp [row, base])
  cases b
  · exact canon_pos_of_mem (p := 3 / 4) (by simp [row, leaf])
  · exact canon_pos_of_mem (p := 3 / 8) (by simp [row, hub])

private lemma canonMean_base (f : State → ℝ) :
    canonMean f base = (15 / 16) * f base + (1 / 16) * f (hub 0) := by
  simp [canonMean, base, row, rowMean]

private lemma canonMean_leaf (f : State → ℝ) (n : ℕ) :
    canonMean f (leaf n) = (3 / 4) * f (leaf n) + (1 / 4) * f (hub n) := by
  simp [canonMean, leaf, row, rowMean]

private lemma canonMean_hub (f : State → ℝ) (n : ℕ) :
    canonMean f (hub n) = (3 / 8) * f (hub n) + ((1 / 4) * f (leaf n) +
      ((1 / 4) * f (down n) + (1 / 8) * f (hub (n + 1)))) := by
  simp [canonMean, hub, row, rowMean]

private lemma kernelMean_hasSum (V f : State → ℝ) (s : State) :
    HasSum (fun t => kernel V s t * f t) (kernelMean V f s) := by
  let e := Function.Involutive.toPerm (orient V) (orient_orient V)
  have he : ∀ t, e t = orient V t := fun _ => rfl
  have hs := e.hasSum_iff.mpr (rowMass_hasSum (row (orient V s)) (f ∘ orient V))
  simpa only [Function.comp_def, he, orient_orient, kernel, kernelMean, canon,
    canonMean] using hs

private lemma kernel_hasSum (V : State → ℝ) (s : State) : HasSum (kernel V s) 1 := by
  have hs := kernelMean_hasSum V (fun _ => 1) s
  change HasSum (fun t => kernel V s t * 1) (canonMean (fun _ => 1) (orient V s)) at hs
  have hm : canonMean (fun _ => 1) (orient V s) = 1 := by
    rcases orient V s with _ | ⟨n, b⟩
    · change canonMean (fun _ => 1) base = 1
      norm_num [canonMean_base]
    cases b
    · change canonMean (fun _ => 1) (leaf n) = 1
      norm_num [canonMean_leaf]
    · change canonMean (fun _ => 1) (hub n) = 1
      norm_num [canonMean_hub]
  simpa only [mul_one, hm] using hs

private lemma canon_balance_base (t : State) :
    weight base * canon base t = weight t * canon t base := by
  have hn (a : ℕ × Bool) : (none : State) ≠ some a := (Option.some_ne_none a).symm
  rcases t with _ | ⟨n, b⟩
  · rfl
  cases n <;> cases b <;>
    norm_num [canon, row, rowMass, base, leaf, hub, down, weight, layerWeight, hn,
      Option.some_ne_none]

private lemma canon_balance_leaves (n m : ℕ) :
    weight (leaf n) * canon (leaf n) (leaf m) =
      weight (leaf m) * canon (leaf m) (leaf n) := by
  by_cases h : n = m
  · subst m
    rfl
  · norm_num [canon, row, rowMass, leaf, hub, h, Ne.symm h]

private lemma canon_balance_leaf_hub (n m : ℕ) :
    weight (leaf n) * canon (leaf n) (hub m) =
      weight (hub m) * canon (hub m) (leaf n) := by
  by_cases h : n = m
  · subst n
    cases m <;> norm_num [canon, row, rowMass, leaf, hub, down, base, weight, Option.some_ne_none]
  · cases m <;>
      norm_num [canon, row, rowMass, leaf, hub, down, base, h, Ne.symm h, Option.some_ne_none]

private lemma hub_eq_down (m n : ℕ) : hub m = down n ↔ n = m + 1 := by
  cases n <;> simp [hub, down, base, eq_comm]

private lemma canon_hub_hub (m n : ℕ) :
    canon (hub m) (hub n) =
      (if n = m then 3 / 8 else 0) +
      ((if m = n + 1 then 1 / 4 else 0) + (if n = m + 1 then 1 / 8 else 0)) := by
  change rowMass [(hub m, 3 / 8), (leaf m, 1 / 4), (down m, 1 / 4),
    (hub (m + 1), 1 / 8)] (hub n) = _
  simp only [rowMass_cons, hub_eq_down]
  simp [rowMass, hub, leaf]

private lemma canon_balance_hub_succ (n : ℕ) :
    weight (hub n) * canon (hub n) (hub (n + 1)) =
      weight (hub (n + 1)) * canon (hub (n + 1)) (hub n) := by
  have h₁ : n ≠ n + 1 := by omega
  have h₂ : n ≠ n + 1 + 1 := by omega
  rw [canon_hub_hub, canon_hub_hub]
  simp only [h₁, Ne.symm h₁, h₂, if_true, if_false, zero_add, add_zero, weight, hub,
    layerWeight, pow_succ]
  ring

private lemma canon_balance_hubs (n m : ℕ) :
    weight (hub n) * canon (hub n) (hub m) =
      weight (hub m) * canon (hub m) (hub n) := by
  by_cases h : n = m
  · subst m
    rfl
  by_cases h₁ : n = m + 1
  · subst n
    exact (canon_balance_hub_succ m).symm
  by_cases h₂ : m = n + 1
  · subst m
    exact canon_balance_hub_succ n
  simp [canon_hub_hub, h, Ne.symm h, h₁, h₂]

private lemma canon_balance (s t : State) :
    weight s * canon s t = weight t * canon t s := by
  rcases s with _ | ⟨n, b⟩
  · exact canon_balance_base t
  rcases t with _ | ⟨m, b'⟩
  · exact (canon_balance_base _).symm
  cases b <;> cases b'
  · exact canon_balance_leaves n m
  · exact canon_balance_leaf_hub n m
  · exact (canon_balance_leaf_hub m n).symm
  · exact canon_balance_hubs n m

private lemma kernel_balance (V : State → ℝ) (s t : State) :
    weight s * kernel V s t = weight t * kernel V t s := by
  simpa only [kernel, orient_weight] using canon_balance (orient V s) (orient V t)

private lemma weight_stationary (V : State → ℝ) (t : State) :
    HasSum (fun s => weight s * kernel V s t) (weight t) := by
  have he : (fun s => weight s * kernel V s t) = (fun s => weight t * kernel V t s) :=
    funext fun s => kernel_balance V s t
  rw [he]
  simpa only [mul_one] using (kernel_hasSum V t).mul_left (weight t)

private lemma reach_append {K : State → State → ℝ} {m n : ℕ} {s t u : State}
    (hst : Reach K m s t) (htu : Reach K n t u) : Reach K (m + n) s u := by
  induction m generalizing s with
  | zero =>
    change s = t at hst
    subst s
    simpa only [Nat.zero_add] using htu
  | succ m ih =>
    obtain ⟨z, hsz, hzt⟩ := hst
    rw [Nat.succ_add]
    exact ⟨z, hsz, ih hzt⟩

private lemma reach_reverse (V : State → ℝ) {k : ℕ} {s t : State}
    (hst : Reach (kernel V) k s t) : Reach (kernel V) k t s := by
  induction k generalizing s with
  | zero => exact (show s = t from hst).symm
  | succ k ih =>
    obtain ⟨z, hsz, hzt⟩ := hst
    have hp := mul_pos (weight_pos s) hsz
    rw [kernel_balance V s z] at hp
    have hzs := pos_of_mul_pos_right hp (weight_pos z).le
    exact reach_append (ih hzt) (show Reach (kernel V) 1 z s from ⟨s, hzs, rfl⟩)

private lemma kernel_pos_oriented (V : State → ℝ) {s t : State} (h : 0 < canon s t) :
    0 < kernel V (orient V s) (orient V t) := by
  simpa only [kernel, orient_orient] using h

private lemma hub_reaches_base (V : State → ℝ) (n : ℕ) :
    Reach (kernel V) (n + 1) (orient V (hub n)) base := by
  have hd (j : ℕ) : 0 < kernel V (orient V (hub j)) (orient V (down j)) :=
    kernel_pos_oriented V (canon_pos_of_mem (p := 1 / 4) (by simp [row, hub]))
  induction n with
  | zero => exact ⟨base, hd 0, rfl⟩
  | succ n ih => exact ⟨orient V (hub n), hd (n + 1), ih⟩

private lemma kernel_reaches_base (V : State → ℝ) (s : State) :
    ∃ k, Reach (kernel V) k s base := by
  have ho (u : State) : ∃ k, Reach (kernel V) k (orient V u) base := by
    rcases u with _ | ⟨n, b⟩
    · exact ⟨0, rfl⟩
    cases b
    · have hp : 0 < kernel V (orient V (leaf n)) (orient V (hub n)) :=
        kernel_pos_oriented V (canon_pos_of_mem (p := 1 / 4) (by simp [row, leaf]))
      exact ⟨n + 1 + 1, orient V (hub n), hp, hub_reaches_base V n⟩
    · exact ⟨n + 1, hub_reaches_base V n⟩
  simpa only [orient_orient] using ho (orient V s)

private lemma kernel_reaches (V : State → ℝ) (s t : State) :
    ∃ k, Reach (kernel V) k s t := by
  obtain ⟨m, hm⟩ := kernel_reaches_base V s
  obtain ⟨n, hn⟩ := kernel_reaches_base V t
  exact ⟨m + n, reach_append hm (reach_reverse V hn)⟩

private lemma kernel_small_base (V : State → ℝ) : KernelSmall (kernel V) {base} := by
  have hp : 0 < powered (kernel V) 1 base base := by
    rw [powered, tsum_eq_single base]
    · simpa only [powered, if_true, mul_one, kernel] using canon_diagonal (orient V base)
    · intro z hz
      simp [powered, hz]
  refine ⟨1, powered (kernel V) 1 base, ⟨base, hp⟩, ?_⟩
  intro s hs z
  rw [Set.mem_singleton_iff.mp hs]

private lemma rowMass_eq_zero {r : List (State × ℝ)} {t : State} (h : ∀ a ∈ r, t ≠ a.1) :
    rowMass r t = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [rowMass_cons, if_neg (h a (by simp)), zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

private lemma row_layer (s : State) (a : State × ℝ) (ha : a ∈ row s) :
    layer s ≤ layer a.1 + 1 := by
  rcases s with _ | ⟨n, b⟩
  · exact Nat.zero_le _
  cases b
  · simp only [row, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [layer, leaf, hub]
  · simp only [row, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp [layer, hub]
    · simp [layer, leaf]
    · cases n <;> simp [layer, down, base, hub]
    · simp [layer, hub]

private lemma kernel_layer_le (V : State → ℝ) {s t : State} (h : kernel V s t ≠ 0) :
    layer s ≤ layer t + 1 := by
  by_contra! hst
  apply h
  apply rowMass_eq_zero
  intro a ha he
  have hl := row_layer (orient V s) a ha
  simp only [← he, orient_layer] at hl
  omega

private lemma powered_zero_of_layer (V : State → ℝ) (k : ℕ) (s t : State)
    (h : layer t + k < layer s) : powered (kernel V) k s t = 0 := by
  induction k generalizing s with
  | zero =>
    have hst : s ≠ t := by
      rintro rfl
      omega
    simp [powered, hst]
  | succ k ih =>
    calc
      powered (kernel V) (k + 1) s t =
          ∑' z : State, kernel V s z * powered (kernel V) k z t := rfl
      _ = ∑' _ : State, (0 : ℝ) := by
        apply tsum_congr
        intro z
        by_cases hz : kernel V s z = 0
        · rw [hz, zero_mul]
        · have hl := kernel_layer_le V hz
          rw [ih z (by omega), mul_zero]
      _ = 0 := tsum_zero

private lemma small_layer_bound (V : State → ℝ) (C : Set State)
    (hC : KernelSmall (kernel V) C) : ∃ bound : ℕ, ∀ s ∈ C, layer s ≤ bound := by
  obtain ⟨k, mass, ⟨z, hz⟩, hmass⟩ := hC
  refine ⟨layer z + k, ?_⟩
  intro s hs
  by_contra! hl
  have hm := hmass s hs z
  rw [powered_zero_of_layer V k s z hl] at hm
  exact (not_lt_of_ge hm) hz

private lemma canonW_ge_one (s : State) : 1 ≤ canonW s := by
  rcases s with _ | ⟨n, b⟩
  · exact le_rfl
  have hp : (1 : ℝ) ≤ (3 / 2) ^ (n + 1) := one_le_pow₀ (by norm_num)
  cases b
  · exact one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 17 / 16) hp
  · exact hp

private lemma canonW_down (n : ℕ) : canonW (down n) = (3 / 2 : ℝ) ^ n := by
  cases n
  · norm_num [down, base, canonW]
  · rfl

private lemma canon_hub_drift (n : ℕ) :
    canonMean canonW (hub n) = (191 / 192) * canonW (hub n) := by
  rw [canonMean_hub, canonW_down]
  simp only [canonW, hub, leaf, pow_succ]
  ring

private lemma canon_drift (s : State) :
    canonMean canonW s ≤ (191 / 192) * canonW s + if s = base then 7 / 192 else 0 := by
  rcases s with _ | ⟨n, b⟩
  · change canonMean canonW base ≤ _
    rw [canonMean_base]
    norm_num [canonW, base, hub]
  cases b
  · change canonMean canonW (leaf n) ≤ _
    rw [canonMean_leaf]
    simp only [leaf, hub, canonW, base, reduceCtorEq, if_false, add_zero]
    have hp : 0 ≤ (3 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  · simpa [hub, base, reduceCtorEq] using (canon_hub_drift n).le

private lemma witness_drift (V : State → ℝ) (s : State) :
    1 ≤ witnessW V s ∧ kernelMean V (witnessW V) s ≤
      (191 / 192) * witnessW V s + if s = base then 7 / 192 else 0 := by
  refine ⟨canonW_ge_one _, ?_⟩
  have hw : witnessW V ∘ orient V = canonW := by
    funext t
    simp only [Function.comp_apply, witnessW, orient_orient]
  change canonMean (witnessW V ∘ orient V) (orient V s) ≤ _
  rw [hw]
  simpa only [orient_eq_base, witnessW] using canon_drift (orient V s)

private lemma oriented_leaf_le_hub (V : State → ℝ) (n : ℕ) :
    V (orient V (leaf n)) ≤ V (orient V (hub n)) := by
  change V (some (n, if V (leaf n) ≤ V (hub n) then false else !false)) ≤
    V (some (n, if V (leaf n) ≤ V (hub n) then true else !true))
  by_cases h : V (leaf n) ≤ V (hub n)
  · rw [if_pos h, if_pos h]
    exact h
  · rw [if_neg h, if_neg h]
    exact le_of_lt (lt_of_not_ge h)

private lemma candidate_leaf (V : State → ℝ) (n : ℕ) :
    V (orient V (leaf n)) ≤ kernelMean V V (orient V (leaf n)) := by
  simp only [kernelMean, orient_orient, canonMean_leaf, Function.comp_apply]
  linarith [oriented_leaf_le_hub V n]

private lemma no_candidate_drift (V : State → ℝ) (hV : ∀ s, 1 ≤ V s) (rho b : ℝ)
    (hrho : rho < 1) (C : Set State) (hC : KernelSmall (kernel V) C) :
    ¬ ∀ s, kernelMean V V s ≤ rho * V s + C.indicator (fun _ => b) s := by
  intro hD
  obtain ⟨bound, hbound⟩ := small_layer_bound V C hC
  let s := orient V (leaf bound)
  have hs : s ∉ C := by
    intro hs
    have hl := hbound s hs
    change layer (orient V (leaf bound)) ≤ bound at hl
    rw [orient_layer] at hl
    change bound + 1 ≤ bound at hl
    omega
  have hd := hD s
  rw [Set.indicator_of_notMem hs, add_zero] at hd
  have hlt : rho * V s < V s := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hrho (zero_lt_one.trans_le (hV s))
  exact (not_lt_of_ge ((candidate_leaf V bound).trans hd)) hlt

end OMA.P_mo_272622

open OMA.P_mo_272622 OMA.S_mo_272622 in
theorem OMA.solution : type_of% @OMA.S_mo_272622.main := by
  refine ⟨weight_pos, weight_total, fun V => ?_⟩
  exact ⟨fun s t => canon_nonneg (orient V s) (orient V t), kernel_hasSum V,
    kernel_balance V, weight_stationary V, kernelMean_hasSum V,
    fun s => canon_diagonal (orient V s), kernel_reaches V, kernel_small_base V,
    witness_drift V, small_layer_bound V, candidate_leaf V, no_candidate_drift V⟩
