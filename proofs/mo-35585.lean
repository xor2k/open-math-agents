import OMAStatements.S_mo_35585

/-!
# Closed connected subsets of a Hilbert space as countable unions of closed totally disconnected sets

We construct a closed, connected, nontrivial subset `C` of `l2 = lp (fun _ : ℕ => ℝ) 2`
by applying spherical inversion `x ↦ ‖x‖⁻² • x` (together with `0`) to a shifted copy of
complete Erdős space `E = {x ∈ l2 | x 0 = 1 ∧ ∀ n ≥ 1, x n ∈ {0} ∪ {1/(k+1) | k ∈ ℕ}}`.
The set `C` is the countable union of `{0}` and `{y ∈ C | 1/(n+1) ≤ ‖y‖}` (`n ∈ ℕ`),
each of which is closed and totally disconnected. Finally, we transport `C` and its pieces
to any infinite-dimensional separable real Hilbert space `H` using a countable Hilbert basis.
-/

namespace MO35585

open scoped BigOperators

abbrev l2 := lp (fun _ : ℕ => ℝ) 2

lemma two_toReal_eq : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num

lemma l2_norm_sq (x : l2) : ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  rw [two_toReal_eq] at h
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

lemma l2_summable_sq (x : l2) : Summable (fun n : ℕ => (x n) ^ 2) := by
  have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  rw [two_toReal_eq] at h
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

noncomputable def l2_mk (f : ℕ → ℝ) (hf : Summable (fun n : ℕ => (f n) ^ 2)) : l2 :=
  ⟨f, memℓp_gen <| by
    rw [two_toReal_eq]
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hf⟩

@[simp]
lemma l2_mk_apply (f : ℕ → ℝ) (hf : Summable (fun n : ℕ => (f n) ^ 2)) (n : ℕ) :
    l2_mk f hf n = f n := rfl

lemma l2_continuous_eval (n : ℕ) : Continuous (fun x : l2 => x n) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun {y} hy => ?_⟩
  have hle : ‖(y - x) n‖ ≤ ‖y - x‖ := lp.norm_apply_le_norm (by norm_num) (y - x) n
  have hsub : (y - x) n = y n - x n := lp.coeFn_sub y x ▸ rfl
  rw [Real.dist_eq, ← hsub]
  exact hle.trans_lt (by simpa [dist_eq_norm] using hy)

noncomputable def eSingle (i : ℕ) (a : ℝ) : l2 :=
  lp.single (E := fun _ : ℕ => ℝ) 2 i a

@[simp]
lemma eSingle_apply_self (i : ℕ) (a : ℝ) : eSingle i a i = a :=
  lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 i a

lemma eSingle_apply_ne (i : ℕ) (a : ℝ) {j : ℕ} (hij : j ≠ i) : eSingle i a j = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 i a hij

lemma l2_norm_eSingle (i : ℕ) (a : ℝ) : ‖eSingle i a‖ = |a| := by
  have h := lp.norm_single (E := fun _ : ℕ => ℝ) (by norm_num : (0 : ENNReal) < 2) i a
  simp only [eSingle, Real.norm_eq_abs] at h ⊢
  exact h

lemma eSingle_sub (i : ℕ) (a b : ℝ) : eSingle i a - eSingle i b = eSingle i (a - b) := by
  ext j
  have hsub : (eSingle i a - eSingle i b) j = eSingle i a j - eSingle i b j :=
    lp.coeFn_sub (eSingle i a) (eSingle i b) ▸ rfl
  rw [hsub]
  by_cases hj : j = i
  · subst hj; simp
  · simp [eSingle_apply_ne i _ hj]

def A : Set ℝ := {0} ∪ Set.range (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))

lemma zero_mem_A : (0 : ℝ) ∈ A := Or.inl rfl

lemma inv_succ_mem_A (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 1) ∈ A := Or.inr ⟨k, rfl⟩

lemma nonneg_of_mem_A {a : ℝ} (ha : a ∈ A) : 0 ≤ a := by
  rcases ha with rfl | ⟨k, rfl⟩
  · exact le_rfl
  · positivity

lemma le_one_of_mem_A {a : ℝ} (ha : a ∈ A) : a ≤ 1 := by
  rcases ha with rfl | ⟨k, rfl⟩
  · norm_num
  · rw [div_le_one (by positivity)]
    linarith

lemma not_mem_A_of_Ioo (k : ℕ) {r : ℝ}
    (h1 : 1 / ((k : ℝ) + 2) < r) (h2 : r < 1 / ((k : ℝ) + 1)) : r ∉ A := by
  intro hr
  rcases hr with rfl | ⟨m, rfl⟩
  · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  · dsimp only at h1 h2
    have h1' : (m : ℝ) + 1 < (k : ℝ) + 2 := by
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact (one_div_lt_one_div hk2 hm1).mp h1
    have h2' : (k : ℝ) + 1 < (m : ℝ) + 1 := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact (one_div_lt_one_div hm1 hk1).mp h2
    have h1'' : m + 1 < k + 2 := by exact_mod_cast h1'
    have h2'' : k + 1 < m + 1 := by exact_mod_cast h2'
    omega

lemma isClosed_A : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro r hr
  by_cases hr0 : r < 0
  · refine ⟨Set.Iio 0, fun x hx hA => ?_, isOpen_Iio, hr0⟩
    have := nonneg_of_mem_A hA
    linarith [Set.mem_Iio.mp hx]
  · by_cases hr1 : 1 < r
    · refine ⟨Set.Ioi 1, fun x hx hA => ?_, isOpen_Ioi, hr1⟩
      have := le_one_of_mem_A hA
      linarith [Set.mem_Ioi.mp hx]
    · have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le (not_lt.mp hr0) with rfl | h
        · exact False.elim (hr zero_mem_A)
        · exact h
      have hr_lt1 : r < 1 := by
        rcases eq_or_lt_of_le (not_lt.mp hr1) with rfl | h
        · exact False.elim (hr (by simpa using inv_succ_mem_A 0))
        · exact h
      have h1_lt : 1 < 1 / r := one_lt_one_div hr_pos hr_lt1
      set m : ℕ := Nat.floor (1 / r)
      have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast h1_lt.le)
      set k : ℕ := m - 1
      have hkm : (k : ℝ) + 1 = (m : ℝ) := by
        have : k + 1 = m := Nat.sub_add_cancel hm1
        exact_mod_cast this
      have hfloor_le : (m : ℝ) ≤ 1 / r := Nat.floor_le (by positivity)
      have hlt_floor : 1 / r < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / r)
      have hne : (m : ℝ) ≠ 1 / r := by
        intro heq
        apply hr
        have hreq : r = 1 / ((k : ℝ) + 1) := by
          rw [hkm, heq, one_div_one_div]
        rw [hreq]
        exact inv_succ_mem_A k
      have hm_lt : (k : ℝ) + 1 < 1 / r := by
        rw [hkm]
        exact lt_of_le_of_ne hfloor_le hne
      have hlt_k2 : 1 / r < (k : ℝ) + 2 := by
        have : (m : ℝ) + 1 = (k : ℝ) + 2 := by linarith
        linarith
      have hlow : 1 / ((k : ℝ) + 2) < r := by
        have h := (one_div_lt_one_div (by positivity : (0 : ℝ) < (k : ℝ) + 2)
          (by positivity : (0 : ℝ) < 1 / r)).mpr hlt_k2
        simpa [one_div_one_div] using h
      have hhigh : r < 1 / ((k : ℝ) + 1) := by
        have h := (one_div_lt_one_div (by positivity : (0 : ℝ) < 1 / r)
          (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr hm_lt
        simpa [one_div_one_div] using h
      exact ⟨Set.Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)),
        fun x hx => not_mem_A_of_Ioo k hx.1 hx.2, isOpen_Ioo, ⟨hlow, hhigh⟩⟩

lemma isTotallyDisconnected_A : IsTotallyDisconnected A := by
  intro S hSA hS
  have aux : ∀ u ∈ S, ∀ v ∈ S, u < v → False := by
    intro u hu v hv hlt
    have hvA : v ∈ A := hSA hv
    have huA : u ∈ A := hSA hu
    have hv_ne : v ≠ 0 := by
      have := nonneg_of_mem_A huA
      linarith
    rcases hvA with h_zero | ⟨k, rfl⟩
    · exact hv_ne h_zero
    have hu_le : u ≤ 1 / ((k : ℝ) + 2) := by
      rcases huA with rfl | ⟨m, rfl⟩
      · positivity
      · dsimp only at hlt
        have hm1 : (k : ℝ) + 1 < (m : ℝ) + 1 := by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hm1' : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          exact (one_div_lt_one_div hm1' hk1).mp hlt
        have hm2 : k + 1 < m + 1 := by exact_mod_cast hm1
        have hm3 : (k : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : k + 2 ≤ m + 1)
        exact one_div_le_one_div_of_le (by positivity) hm3
    set c : ℝ := (1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 1)) / 2
    have hgap : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hc1 : 1 / ((k : ℝ) + 2) < c := by dsimp [c]; linarith
    have hc2 : c < 1 / ((k : ℝ) + 1) := by dsimp [c]; linarith
    have hc_not_A : c ∉ A := not_mem_A_of_Ioo k hc1 hc2
    have hsub : S ⊆ Set.Iio c ∪ Set.Ioi c := by
      intro w hw
      rcases lt_trichotomy w c with h | rfl | h
      · exact Or.inl h
      · exact False.elim (hc_not_A (hSA hw))
      · exact Or.inr h
    have hnon := hS (Set.Iio c) (Set.Ioi c) isOpen_Iio isOpen_Ioi hsub
      ⟨u, hu, lt_of_le_of_lt hu_le hc1⟩ ⟨1 / ((k : ℝ) + 1), hv, hc2⟩
    rcases hnon with ⟨w, _, hwc1, hwc2⟩
    exact absurd (Set.mem_Iio.mp hwc1) (not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hwc2)))
  intro u hu v hv
  rcases lt_trichotomy u v with huv | rfl | huv
  · exact False.elim (aux u hu v hv huv)
  · rfl
  · exact False.elim (aux v hv u hu huv)

def E : Set l2 := {x | x 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → x n ∈ A}

lemma isClosed_E : IsClosed E := by
  have hEq : E = ((fun x : l2 => x 0) ⁻¹' {1}) ∩
      ⋂ (n : ℕ) (_ : 1 ≤ n), (fun x : l2 => x n) ⁻¹' A := by
    ext x
    simp [E]
  rw [hEq]
  refine IsClosed.inter (isClosed_singleton.preimage (l2_continuous_eval 0)) ?_
  refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
  exact isClosed_A.preimage (l2_continuous_eval n)

lemma isTotallyDisconnected_E : IsTotallyDisconnected E := by
  intro S hSE hS x hx y hy
  ext n
  by_cases hn : n = 0
  · subst hn
    exact (hSE hx).1.trans (hSE hy).1.symm
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hImgPre : IsPreconnected ((fun z : l2 => z n) '' S) :=
      hS.image _ (l2_continuous_eval n).continuousOn
    have hImgSub : (fun z : l2 => z n) '' S ⊆ A := by
      rintro r ⟨z, hz, rfl⟩
      exact (hSE hz).2 n hn1
    exact isTotallyDisconnected_A _ hImgSub hImgPre ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

lemma one_le_norm_of_mem_E {x : l2} (hx : x ∈ E) : 1 ≤ ‖x‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x 0
  rw [hx.1] at h
  simpa using h

lemma ne_zero_of_mem_E {x : l2} (hx : x ∈ E) : x ≠ 0 := by
  intro h0
  have := one_le_norm_of_mem_E hx
  rw [h0, norm_zero] at this
  linarith

noncomputable def trunc (z : l2) (N : ℕ) : l2 :=
  l2_mk (fun j => if j < N then z j else 0) <| by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    simp [if_neg (not_lt.mpr hj)]

lemma trunc_mem_E {z : l2} (hz : z ∈ E) {N : ℕ} (hN : 1 ≤ N) : trunc z N ∈ E := by
  refine ⟨?_, fun n hn => ?_⟩
  · simp only [trunc, l2_mk_apply, if_pos (by omega : 0 < N), hz.1]
  · simp only [trunc, l2_mk_apply]
    split_ifs
    · exact hz.2 n hn
    · exact zero_mem_A

lemma norm_sq_sub_trunc (z : l2) (N : ℕ) :
    ‖z - trunc z N‖ ^ 2 = (∑' j : ℕ, (z j) ^ 2) - ∑ j ∈ Finset.range N, (z j) ^ 2 := by
  have hsum := l2_summable_sq z
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hsub : ‖z - trunc z N‖ ^ 2 = ∑' j : ℕ, ((z - trunc z N) j) ^ 2 := l2_norm_sq (z - trunc z N)
  have hterm : ∀ j : ℕ, ((z - trunc z N) j) ^ 2 = if j < N then 0 else (z j) ^ 2 := by
    intro j
    have : (z - trunc z N) j = z j - trunc z N j := lp.coeFn_sub z (trunc z N) ▸ rfl
    rw [this]
    simp only [trunc, l2_mk_apply]
    split_ifs <;> ring
  have hshift : (∑' j : ℕ, ((z - trunc z N) j) ^ 2) = ∑' j : ℕ, (z (j + N)) ^ 2 := by
    have hs1 : Summable (fun j : ℕ => ((z - trunc z N) j) ^ 2) := l2_summable_sq (z - trunc z N)
    rw [← hs1.sum_add_tsum_nat_add N]
    have hzero : ∑ j ∈ Finset.range N, ((z - trunc z N) j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hterm j, if_pos (Finset.mem_range.mp hj)]
    rw [hzero, zero_add]
    refine tsum_congr fun j => ?_
    rw [hterm (j + N), if_neg (by omega)]
  rw [hsub, hshift]
  linarith

lemma tendsto_norm_sq_sub_trunc (z : l2) :
    Filter.Tendsto (fun N : ℕ => ‖z - trunc z N‖ ^ 2) Filter.atTop (nhds 0) := by
  have hsum := l2_summable_sq z
  have htend : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (z j) ^ 2)
      Filter.atTop (nhds (∑' j : ℕ, (z j) ^ 2)) := hsum.hasSum.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun N : ℕ => (∑' j : ℕ, (z j) ^ 2) - ∑ j ∈ Finset.range N, (z j) ^ 2)
      Filter.atTop (nhds ((∑' j : ℕ, (z j) ^ 2) - ∑' j : ℕ, (z j) ^ 2)) :=
    tendsto_const_nhds.sub htend
  rw [sub_self] at hsub
  refine hsub.congr fun N => (norm_sq_sub_trunc z N).symm

lemma erdos_no_bounded_clopen (W : Set l2)
    (hWE : W ⊆ E) (hne : W.Nonempty)
    (hbdd : ∃ M : ℝ, ∀ x ∈ W, ‖x‖ ≤ M)
    (hopen : ∀ x ∈ W, ∃ δ > 0, ∀ x' ∈ E, ‖x' - x‖ < δ → x' ∈ W)
    (hclosed : ∀ x ∈ E \ W, ∃ δ > 0, ∀ x' ∈ E, ‖x' - x‖ < δ → x' ∉ W) :
    False := by
  classical
  rcases hbdd with ⟨M, hM⟩
  rcases hne with ⟨z, hzW⟩
  have hzE : z ∈ E := hWE hzW
  rcases hopen z hzW with ⟨δ₀, hδ₀_pos, hδ₀⟩
  have htend := tendsto_norm_sq_sub_trunc z
  rw [Metric.tendsto_atTop] at htend
  rcases htend (δ₀ ^ 2) (by positivity) with ⟨N₀, hN₀⟩
  set n₀ : ℕ := max N₀ 1
  have hn₀_ge1 : 1 ≤ n₀ := le_max_right N₀ 1
  have hdist_sq : ‖z - trunc z n₀‖ ^ 2 < δ₀ ^ 2 := by
    have := hN₀ n₀ (le_max_left N₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at this
    exact this
  have hdist : ‖trunc z n₀ - z‖ < δ₀ := by
    rw [norm_sub_rev]
    nlinarith [norm_nonneg (z - trunc z n₀)]
  set x₀ : l2 := trunc z n₀
  have hx₀E : x₀ ∈ E := trunc_mem_E hzE hn₀_ge1
  have hx₀W : x₀ ∈ W := hδ₀ x₀ hx₀E hdist
  have hx₀_zero : ∀ j : ℕ, n₀ ≤ j → x₀ j = 0 := fun j hj => by
    simp [x₀, trunc, if_neg (not_lt.mpr hj)]
  let State (m : ℕ) := { x : l2 // x ∈ W ∧ ∀ j : ℕ, n₀ + m ≤ j → x j = 0 }
  have exists_step : ∀ (m : ℕ) (s : State m),
      ∃ k : ℕ, s.1 + eSingle (n₀ + m) (1 / ((k : ℝ) + 1)) ∈ W := by
    intro m s
    rcases hopen s.1 s.2.1 with ⟨δ, hδ_pos, hδ⟩
    rcases exists_nat_one_div_lt hδ_pos with ⟨k, hk⟩
    refine ⟨k, hδ _ ?_ ?_⟩
    · have hsE : s.1 ∈ E := hWE s.2.1
      refine ⟨?_, fun j hj => ?_⟩
      · have hne0 : (0 : ℕ) ≠ n₀ + m := by omega
        have hadd : (s.1 + eSingle (n₀ + m) (1 / ((k : ℝ) + 1))) 0 =
            s.1 0 + eSingle (n₀ + m) (1 / ((k : ℝ) + 1)) 0 :=
          lp.coeFn_add s.1 (eSingle (n₀ + m) (1 / ((k : ℝ) + 1))) ▸ rfl
        rw [hadd, eSingle_apply_ne _ _ hne0, add_zero, hsE.1]
      · have hadd : (s.1 + eSingle (n₀ + m) (1 / ((k : ℝ) + 1))) j =
            s.1 j + eSingle (n₀ + m) (1 / ((k : ℝ) + 1)) j :=
          lp.coeFn_add s.1 (eSingle (n₀ + m) (1 / ((k : ℝ) + 1))) ▸ rfl
        rw [hadd]
        by_cases hj' : j = n₀ + m
        · subst hj'
          rw [s.2.2 _ le_rfl, zero_add, eSingle_apply_self]
          exact inv_succ_mem_A k
        · rw [eSingle_apply_ne _ _ hj', add_zero]
          exact hsE.2 j hj
    · have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simpa [add_sub_cancel_left, l2_norm_eSingle, abs_of_pos hkpos] using hk
  let seq : ∀ m : ℕ, State m := Nat.rec ⟨x₀, hx₀W, hx₀_zero⟩ fun m s =>
    let k_m := Nat.find (exists_step m s)
    let x' := s.1 + eSingle (n₀ + m) (1 / ((k_m : ℝ) + 1))
    have hx'W : x' ∈ W := Nat.find_spec (exists_step m s)
    have hx'_zero : ∀ j : ℕ, n₀ + (m + 1) ≤ j → x' j = 0 := fun j hj => by
      have hadd : x' j = s.1 j + eSingle (n₀ + m) (1 / ((k_m : ℝ) + 1)) j :=
        lp.coeFn_add s.1 (eSingle (n₀ + m) (1 / ((k_m : ℝ) + 1))) ▸ rfl
      rw [hadd, s.2.2 j (by omega), eSingle_apply_ne _ _ (by omega), add_zero]
    ⟨x', hx'W, hx'_zero⟩
  let X : ℕ → l2 := fun m => (seq m).1
  let k : ℕ → ℕ := fun m => Nat.find (exists_step m (seq m))
  have hX_W : ∀ m, X m ∈ W := fun m => (seq m).2.1
  have hX_succ : ∀ m, X (m + 1) = X m + eSingle (n₀ + m) (1 / ((k m : ℝ) + 1)) := fun m => rfl
  have hX_min : ∀ m, 0 < k m →
      X m + eSingle (n₀ + m) (1 / (k m : ℝ)) ∉ W := by
    intro m hkm
    have hk_sub : ((k m - 1 : ℕ) : ℝ) + 1 = (k m : ℝ) := by
      have : k m - 1 + 1 = k m := Nat.sub_add_cancel hkm
      exact_mod_cast this
    rw [← hk_sub]
    have hlt : k m - 1 < Nat.find (exists_step m (seq m)) := Nat.sub_lt hkm zero_lt_one
    exact Nat.find_min (exists_step m (seq m)) hlt
  have hX_coords : ∀ m,
      (∀ j < n₀, X m j = x₀ j) ∧
      (∀ r < m, X m (n₀ + r) = 1 / ((k r : ℝ) + 1)) ∧
      (∀ j, n₀ + m ≤ j → X m j = 0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun j _ => rfl, fun r hr => absurd hr (Nat.not_lt_zero r), hx₀_zero⟩
    | succ m ih =>
      refine ⟨fun j hj => ?_, fun r hr => ?_, fun j hj => ?_⟩
      · have hadd : X (m + 1) j = X m j + eSingle (n₀ + m) (1 / ((k m : ℝ) + 1)) j := by
          rw [hX_succ m]
          exact lp.coeFn_add (X m) (eSingle (n₀ + m) (1 / ((k m : ℝ) + 1))) ▸ rfl
        rw [hadd, eSingle_apply_ne _ _ (by omega), add_zero, ih.1 j hj]
      · have hadd : X (m + 1) (n₀ + r) =
            X m (n₀ + r) + eSingle (n₀ + m) (1 / ((k m : ℝ) + 1)) (n₀ + r) := by
          rw [hX_succ m]
          exact lp.coeFn_add (X m) (eSingle (n₀ + m) (1 / ((k m : ℝ) + 1))) ▸ rfl
        rw [hadd]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
        · rw [eSingle_apply_ne _ _ (by omega), add_zero, ih.2.1 r hr']
        · rw [eSingle_apply_self, ih.2.2 (n₀ + r) le_rfl, zero_add]
      · exact (seq (m + 1)).2.2 j hj
  have hsum_bound : ∀ m : ℕ, ∑ r ∈ Finset.range m, (1 / ((k r : ℝ) + 1)) ^ 2 ≤ M ^ 2 := by
    intro m
    have hnorm : ‖X m‖ ^ 2 ≤ M ^ 2 := by
      have h1 := hM (X m) (hX_W m)
      have h0 : 0 ≤ ‖X m‖ := norm_nonneg _
      nlinarith
    have htsum : ∑ r ∈ Finset.range m, (1 / ((k r : ℝ) + 1)) ^ 2 ≤ ∑' j : ℕ, (X m j) ^ 2 := by
      have hmap : ∑ r ∈ Finset.range m, (1 / ((k r : ℝ) + 1)) ^ 2 =
          ∑ j ∈ (Finset.range m).map (addLeftEmbedding n₀), (X m j) ^ 2 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [addLeftEmbedding_apply, (hX_coords m).2.1 r (Finset.mem_range.mp hr)]
      rw [hmap]
      exact (l2_summable_sq (X m)).sum_le_tsum _ (fun j _ => sq_nonneg _)
    rw [← l2_norm_sq (X m)] at htsum
    exact htsum.trans hnorm
  have hsum_k : Summable (fun r : ℕ => (1 / ((k r : ℝ) + 1)) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hsum_bound
  have htend_k_sq : Filter.Tendsto (fun r : ℕ => (1 / ((k r : ℝ) + 1)) ^ 2) Filter.atTop (nhds 0) :=
    hsum_k.tendsto_atTop_zero
  have htend_k : Filter.Tendsto (fun r : ℕ => 1 / ((k r : ℝ) + 1)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at htend_k_sq ⊢
    intro ε hε
    rcases htend_k_sq (ε ^ 2) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun r hr => ?_⟩
    have h1 := hN r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    nlinarith
  let xStarFun : ℕ → ℝ := fun j => if j < n₀ then x₀ j else 1 / ((k (j - n₀) : ℝ) + 1)
  have hxStar_sum : Summable (fun j : ℕ => (xStarFun j) ^ 2) := by
    rw [← summable_nat_add_iff n₀]
    refine hsum_k.congr fun r => ?_
    simp [xStarFun]
  let xStar : l2 := l2_mk xStarFun hxStar_sum
  have hxStarE : xStar ∈ E := by
    refine ⟨?_, fun n hn => ?_⟩
    · simp only [xStar, l2_mk_apply, xStarFun, if_pos (by omega : 0 < n₀), hx₀E.1]
    · simp only [xStar, l2_mk_apply, xStarFun]
      split_ifs
      · exact hx₀E.2 n hn
      · exact inv_succ_mem_A (k (n - n₀))
  have hdiff_sq : ∀ m : ℕ, ‖xStar - X m‖ ^ 2 =
      (∑' r : ℕ, (1 / ((k r : ℝ) + 1)) ^ 2) - ∑ r ∈ Finset.range m, (1 / ((k r : ℝ) + 1)) ^ 2 := by
    intro m
    have h1 : ‖xStar - X m‖ ^ 2 = ∑' j : ℕ, ((xStar - X m) j) ^ 2 := l2_norm_sq _
    have hterm : ∀ j : ℕ, ((xStar - X m) j) ^ 2 =
        if j < n₀ + m then 0 else (1 / ((k (j - n₀) : ℝ) + 1)) ^ 2 := by
      intro j
      have hsub : (xStar - X m) j = xStar j - X m j := lp.coeFn_sub xStar (X m) ▸ rfl
      rw [hsub]
      by_cases hj1 : j < n₀
      · have hj2 : j < n₀ + m := by omega
        rw [if_pos hj2]
        simp [xStar, xStarFun, hj1, (hX_coords m).1 j hj1]
      · by_cases hj2 : j < n₀ + m
        · rw [if_pos hj2]
          set r := j - n₀
          have hj_eq : j = n₀ + r := by omega
          have hr_lt : r < m := by omega
          rw [hj_eq]
          simp only [xStar, l2_mk_apply, xStarFun, if_neg (by omega : ¬ n₀ + r < n₀),
            Nat.add_sub_cancel_left]
          rw [(hX_coords m).2.1 r hr_lt, sub_self, zero_pow two_ne_zero]
        · rw [if_neg hj2]
          simp only [xStar, l2_mk_apply, xStarFun, if_neg hj1]
          rw [(hX_coords m).2.2 j (by omega), sub_zero]
    have hs : Summable (fun j : ℕ => ((xStar - X m) j) ^ 2) := l2_summable_sq _
    have hshift : (∑' j : ℕ, ((xStar - X m) j) ^ 2) =
        ∑' r : ℕ, (1 / ((k (r + m) : ℝ) + 1)) ^ 2 := by
      rw [← hs.sum_add_tsum_nat_add (n₀ + m)]
      have hzero : ∑ j ∈ Finset.range (n₀ + m), ((xStar - X m) j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hterm j, if_pos (Finset.mem_range.mp hj)]
      rw [hzero, zero_add]
      refine tsum_congr fun r => ?_
      rw [hterm (r + (n₀ + m)), if_neg (by omega)]
      have hidx : r + (n₀ + m) - n₀ = r + m := by omega
      rw [hidx]
    have hsplit := hsum_k.sum_add_tsum_nat_add m
    rw [h1, hshift]
    linarith
  have htend_X : Filter.Tendsto (fun m : ℕ => ‖X m - xStar‖) Filter.atTop (nhds 0) := by
    have htend_sum : Filter.Tendsto (fun m : ℕ => ∑ r ∈ Finset.range m, (1 / ((k r : ℝ) + 1)) ^ 2)
        Filter.atTop (nhds (∑' r : ℕ, (1 / ((k r : ℝ) + 1)) ^ 2)) :=
      hsum_k.hasSum.tendsto_sum_nat
    have htend_diff : Filter.Tendsto (fun m : ℕ => ‖xStar - X m‖ ^ 2) Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := ∑' r : ℕ, (1 / ((k r : ℝ) + 1)) ^ 2)).sub htend_sum
      rw [sub_self] at h
      exact h.congr fun m => (hdiff_sq m).symm
    rw [Metric.tendsto_atTop] at htend_diff ⊢
    intro ε hε
    rcases htend_diff (ε ^ 2) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
    nlinarith [norm_nonneg (xStar - X m)]
  have hxStarW : xStar ∈ W := by
    by_contra hxStar_notW
    rcases hclosed xStar ⟨hxStarE, hxStar_notW⟩ with ⟨δ, hδ_pos, hδ⟩
    rw [Metric.tendsto_atTop] at htend_X
    rcases htend_X δ hδ_pos with ⟨m, hm⟩
    have hdist := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hδ (X m) (hWE (hX_W m)) hdist (hX_W m)
  rcases hopen xStar hxStarW with ⟨δ, hδ_pos, hδ⟩
  rw [Metric.tendsto_atTop] at htend_k htend_X
  rcases htend_k (min (1 / 2) (δ / 4)) (lt_min (by norm_num) (by linarith)) with ⟨M1, hM1⟩
  rcases htend_X (δ / 2) (by linarith) with ⟨M2, hM2⟩
  set m : ℕ := max M1 M2
  have hk_small : 1 / ((k m : ℝ) + 1) < min (1 / 2) (δ / 4) := by
    have h := hM1 m (le_max_left M1 M2)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact h
  have hkm_pos : 0 < k m := by
    by_contra h0
    have hkm0 : k m = 0 := Nat.eq_zero_of_not_pos h0
    have : (1 : ℝ) / ((k m : ℝ) + 1) = 1 := by simp [hkm0]
    have hlt := lt_of_lt_of_le hk_small (min_le_left _ _)
    linarith
  have hkm_ge1 : (1 : ℝ) ≤ k m := by exact_mod_cast hkm_pos
  have hinv_k_bound : 1 / (k m : ℝ) < δ / 2 := by
    have h1 : (k m : ℝ) + 1 ≤ 2 * (k m : ℝ) := by linarith
    have h2 : 1 / (2 * (k m : ℝ)) ≤ 1 / ((k m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    have h3 : 1 / ((k m : ℝ) + 1) < δ / 4 := lt_of_lt_of_le hk_small (min_le_right _ _)
    have h4 : 1 / (k m : ℝ) = 2 * (1 / (2 * (k m : ℝ))) := by ring
    linarith
  have hX_close : ‖X (m + 1) - xStar‖ < δ / 2 := by
    have h := hM2 (m + 1) (le_trans (le_max_right M1 M2) (Nat.le_succ m))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h
  set y : l2 := X m + eSingle (n₀ + m) (1 / (k m : ℝ))
  have hyE : y ∈ E := by
    have hXmE : X m ∈ E := hWE (hX_W m)
    refine ⟨?_, fun j hj => ?_⟩
    · have hadd : y 0 = X m 0 + eSingle (n₀ + m) (1 / (k m : ℝ)) 0 :=
        lp.coeFn_add (X m) (eSingle (n₀ + m) (1 / (k m : ℝ))) ▸ rfl
      rw [hadd, eSingle_apply_ne _ _ (by omega), add_zero, hXmE.1]
    · have hadd : y j = X m j + eSingle (n₀ + m) (1 / (k m : ℝ)) j :=
        lp.coeFn_add (X m) (eSingle (n₀ + m) (1 / (k m : ℝ))) ▸ rfl
      rw [hadd]
      by_cases hj' : j = n₀ + m
      · subst hj'
        rw [(hX_coords m).2.2 _ le_rfl, zero_add, eSingle_apply_self]
        have hk_sub : ((k m - 1 : ℕ) : ℝ) + 1 = (k m : ℝ) := by
          have : k m - 1 + 1 = k m := Nat.sub_add_cancel hkm_pos
          exact_mod_cast this
        rw [← hk_sub]
        exact inv_succ_mem_A (k m - 1)
      · rw [eSingle_apply_ne _ _ hj', add_zero]
        exact hXmE.2 j hj
  have hy_notW : y ∉ W := hX_min m hkm_pos
  have hy_diff : ‖y - X (m + 1)‖ < δ / 2 := by
    have heq : y - X (m + 1) =
        eSingle (n₀ + m) (1 / (k m : ℝ) - 1 / ((k m : ℝ) + 1)) := by
      dsimp only [y]
      rw [hX_succ m, add_sub_add_left_eq_sub, eSingle_sub]
    rw [heq, l2_norm_eSingle]
    have hpos : 0 < 1 / (k m : ℝ) - 1 / ((k m : ℝ) + 1) := by
      rw [sub_pos]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    rw [abs_of_pos hpos]
    have hpos2 : 0 < 1 / ((k m : ℝ) + 1) := by positivity
    linarith
  have hy_xStar : ‖y - xStar‖ < δ := by
    calc ‖y - xStar‖
        = ‖(y - X (m + 1)) + (X (m + 1) - xStar)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖y - X (m + 1)‖ + ‖X (m + 1) - xStar‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hy_diff hX_close
      _ = δ := by ring
  exact hy_notW (hδ y hyE hy_xStar)

noncomputable def inv (x : l2) : l2 := (‖x‖ ^ 2)⁻¹ • x

lemma norm_inv {x : l2} (hx : x ≠ 0) : ‖inv x‖ = ‖x‖⁻¹ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [inv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

lemma inv_ne_zero {x : l2} (hx : x ≠ 0) : inv x ≠ 0 := by
  intro h0
  have := norm_inv hx
  rw [h0, norm_zero] at this
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinv_pos : 0 < ‖x‖⁻¹ := inv_pos.mpr hpos
  linarith

lemma inv_inv {x : l2} (hx : x ≠ 0) : inv (inv x) = x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [inv, norm_inv hx, inv, smul_smul]
  have h1 : ((‖x‖⁻¹) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by
    field_simp
  rw [h1, one_smul]

lemma continuousAt_inv {x : l2} (hx : x ≠ 0) : ContinuousAt inv x := by
  have h1 : ContinuousAt (fun y : l2 => (‖y‖ ^ 2)⁻¹) x := by
    refine ContinuousAt.inv₀ ?_ ?_
    · exact (continuous_norm.pow 2).continuousAt
    · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  exact h1.smul continuousAt_id

lemma continuousOn_inv : ContinuousOn inv {0}ᶜ :=
  fun _ hx => (continuousAt_inv (Set.mem_compl_singleton_iff.mp hx)).continuousWithinAt

def C : Set l2 := {0} ∪ inv '' E

lemma isClosed_C : IsClosed C := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  by_cases hy0 : y = 0
  · subst hy0
    exact Or.inl rfl
  · have h_ev : ∀ᶠ n in Filter.atTop, u n ≠ 0 := by
      have hne : ({0}ᶜ : Set l2) ∈ nhds y := isOpen_compl_singleton.mem_nhds hy0
      exact hy hne
    have h_inv_mem : ∀ᶠ n in Filter.atTop, inv (u n) ∈ E := by
      filter_upwards [h_ev] with n hn
      rcases hu n with h0 | ⟨x, hxE, hxu⟩
      · exact absurd h0 hn
      · rw [← hxu, inv_inv (ne_zero_of_mem_E hxE)]
        exact hxE
    have h_inv_tend : Filter.Tendsto (fun n => inv (u n)) Filter.atTop (nhds (inv y)) :=
      (continuousAt_inv hy0).tendsto.comp hy
    have h_in_E : inv y ∈ E := isClosed_E.mem_of_tendsto h_inv_tend h_inv_mem
    exact Or.inr ⟨inv y, h_in_E, inv_inv hy0⟩

lemma nontrivial_C : C.Nontrivial := by
  let e0 : l2 := eSingle 0 1
  have he0E : e0 ∈ E := by
    refine ⟨by simp [e0], fun n hn => ?_⟩
    rw [eSingle_apply_ne 0 1 (by omega)]
    exact zero_mem_A
  have he0_norm : ‖e0‖ = 1 := by simp [e0, l2_norm_eSingle]
  have he0_inv : inv e0 = e0 := by simp [inv, he0_norm]
  refine ⟨0, Or.inl rfl, e0, Or.inr ⟨e0, he0E, he0_inv⟩, ?_⟩
  intro h
  have := congr_arg norm h
  rw [norm_zero, he0_norm] at this
  linarith

private lemma preconnected_aux {u v : Set l2}
    (hu : IsOpen u) (hv : IsOpen v) (hCuv : C ⊆ u ∪ v)
    (hdisj : ¬ (C ∩ (u ∩ v)).Nonempty) (h0v : (0 : l2) ∈ v) :
    ¬ (C ∩ u).Nonempty := by
  intro ⟨y₀, hy₀C, hy₀u⟩
  have hy₀_ne0 : y₀ ≠ 0 := by
    rintro rfl
    exact hdisj ⟨0, hy₀C, hy₀u, h0v⟩
  rcases hy₀C with h0 | ⟨x₀, hx₀E, rfl⟩
  · exact hy₀_ne0 h0
  let W : Set l2 := {x ∈ E | inv x ∈ u}
  have hWE : W ⊆ E := fun _ hx => hx.1
  have hWne : W.Nonempty := ⟨x₀, hx₀E, hy₀u⟩
  have hbdd : ∃ M : ℝ, ∀ x ∈ W, ‖x‖ ≤ M := by
    rcases Metric.isOpen_iff.mp hv 0 h0v with ⟨ε, hε_pos, hball⟩
    refine ⟨ε⁻¹, fun x hxW => ?_⟩
    by_contra hgt
    rw [not_le] at hgt
    have hx_ne0 : x ≠ 0 := ne_zero_of_mem_E hxW.1
    have hinv_norm : ‖inv x‖ < ε := by
      rw [norm_inv hx_ne0]
      exact inv_lt_of_inv_lt₀ hε_pos hgt
    have hinv_v : inv x ∈ v := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hinv_norm)
    exact hdisj ⟨inv x, Or.inr ⟨x, hxW.1, rfl⟩, hxW.2, hinv_v⟩
  have hopenW : ∀ x ∈ W, ∃ δ > 0, ∀ x' ∈ E, ‖x' - x‖ < δ → x' ∈ W := by
    intro x hxW
    have hcont : ContinuousAt inv x := continuousAt_inv (ne_zero_of_mem_E hxW.1)
    have hpre : inv ⁻¹' u ∈ nhds x := hcont.preimage_mem_nhds (hu.mem_nhds hxW.2)
    rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ_pos, hball⟩
    exact ⟨δ, hδ_pos, fun x' hx'E hdist =>
      ⟨hx'E, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)⟩⟩
  have hclosedW : ∀ x ∈ E \ W, ∃ δ > 0, ∀ x' ∈ E, ‖x' - x‖ < δ → x' ∉ W := by
    intro x ⟨hxE, hx_notW⟩
    have hinvC : inv x ∈ C := Or.inr ⟨x, hxE, rfl⟩
    have hinv_notu : inv x ∉ u := fun h => hx_notW ⟨hxE, h⟩
    have hinv_v : inv x ∈ v := by
      rcases hCuv hinvC with h | h
      · exact False.elim (hinv_notu h)
      · exact h
    have hcont : ContinuousAt inv x := continuousAt_inv (ne_zero_of_mem_E hxE)
    have hpre : inv ⁻¹' v ∈ nhds x := hcont.preimage_mem_nhds (hv.mem_nhds hinv_v)
    rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ_pos, hball⟩
    refine ⟨δ, hδ_pos, fun x' hx'E hdist hx'W => ?_⟩
    have hinv_v' : inv x' ∈ v := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)
    exact hdisj ⟨inv x', Or.inr ⟨x', hx'E, rfl⟩, hx'W.2, hinv_v'⟩
  exact erdos_no_bounded_clopen W hWE hWne hbdd hopenW hclosedW

lemma isConnected_C : IsConnected C := by
  refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
  intro u v hu hv hCuv hCu hCv
  by_contra hdisj
  have hdisj' : ¬ (C ∩ (u ∩ v)).Nonempty := hdisj
  rcases hCuv (Or.inl rfl : (0 : l2) ∈ C) with h0u | h0v
  · have hdisj_sym : ¬ (C ∩ (v ∩ u)).Nonempty := fun ⟨z, hzC, hzv, hzu⟩ =>
      hdisj' ⟨z, hzC, hzu, hzv⟩
    exact preconnected_aux hv hu (fun z hz => (hCuv hz).symm) hdisj_sym h0u hCv
  · exact preconnected_aux hu hv hCuv hdisj' h0v hCu

def F : ℕ → Set l2
  | 0 => {0}
  | n + 1 => C ∩ {y | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖y‖}

lemma F_closed_and_td (n : ℕ) : IsClosed (F n) ∧ IsTotallyDisconnected (F n) := by
  cases n with
  | zero =>
    exact ⟨isClosed_singleton, isTotallyDisconnected_singleton⟩
  | succ n =>
    refine ⟨?_, ?_⟩
    · refine isClosed_C.inter ?_
      exact isClosed_le continuous_const continuous_norm
    · intro S hSF hS y₁ hy₁ y₂ hy₂
      have hS_ne0 : S ⊆ ({0} : Set l2)ᶜ := by
        intro y hy h0
        have hyF := hSF hy
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hle := hyF.2
        rw [Set.mem_ofPred_eq, Set.mem_singleton_iff.mp h0, norm_zero] at hle
        linarith
      have hImgPre : IsPreconnected (inv '' S) :=
        hS.image inv (continuousOn_inv.mono hS_ne0)
      have hImgSub : inv '' S ⊆ E := by
        rintro x ⟨y, hyS, rfl⟩
        have hyC := (hSF hyS).1
        have hy_ne0 : y ≠ 0 := Set.mem_compl_singleton_iff.mp (hS_ne0 hyS)
        rcases hyC with h0 | ⟨x', hx'E, hx'y⟩
        · exact absurd h0 hy_ne0
        · rw [← hx'y, inv_inv (ne_zero_of_mem_E hx'E)]
          exact hx'E
      have heq := isTotallyDisconnected_E _ hImgSub hImgPre ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      have hy1_ne0 : y₁ ≠ 0 := Set.mem_compl_singleton_iff.mp (hS_ne0 hy₁)
      have hy2_ne0 : y₂ ≠ 0 := Set.mem_compl_singleton_iff.mp (hS_ne0 hy₂)
      rw [← inv_inv hy1_ne0, heq, inv_inv hy2_ne0]

lemma C_eq_iUnion_F : C = ⋃ n : ℕ, F n := by
  ext y
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · subst hy0
      exact Set.mem_iUnion.mpr ⟨0, rfl⟩
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rcases exists_nat_one_div_lt hpos with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n + 1, hy, hn.le⟩
  · intro hy
    rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
    cases n with
    | zero =>
      rw [Set.mem_singleton_iff.mp hyn]
      exact Or.inl rfl
    | succ n =>
      exact hyn.1

end MO35585

theorem OMA.solution : type_of% @OMA.S_mo_35585.main := by
  intro H _ _ _ _ hinf
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have hwinf : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Fintype w := Fintype.ofFinite w
    exact hinf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  have hwcount : Countable w := by
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
    have hD_sub : ∀ u : w, ∃ d : D, dist (d : H) (b u) < 1 / 2 := by
      intro u
      have hnon : (Metric.ball (b u) (1 / 2) ∩ D).Nonempty :=
        hD_dense.inter_open_nonempty _ Metric.isOpen_ball ⟨b u, Metric.mem_ball_self (by norm_num)⟩
      rcases hnon with ⟨d, hd_ball, hd_D⟩
      exact ⟨⟨d, hd_D⟩, Metric.mem_ball.mp hd_ball⟩
    choose g hg using hD_sub
    have hg_inj : Function.Injective g := by
      intro u v huv
      by_contra hne
      have horth := b.orthonormal
      have hsq : ‖b u - b v‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, horth.1 u, horth.1 v, horth.2 hne]
        norm_num
      have hdist_uv : 1 < dist (b u) (b v) := by
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (b u - b v)]
      have htri : dist (b u) (b v) ≤ dist (b u) (g u : H) + dist (g v : H) (b v) := by
        rw [← huv]
        exact dist_triangle _ _ _
      have h1 : dist (b u) (g u : H) < 1 / 2 := by rw [dist_comm]; exact hg u
      have h2 : dist (g v : H) (b v) < 1 / 2 := hg v
      linarith
    have : Countable D := hD_count.to_subtype
    exact hg_inj.countable
  have : Encodable w := Encodable.ofCountable w
  have : Denumerable w := Denumerable.ofEncodableOfInfinite w
  let e : w ≃ ℕ := Denumerable.eqv w
  let toW : MO35585.l2 → lp (fun _ : w => ℝ) 2 := fun x =>
    ⟨fun i => x (e i), memℓp_gen <| by
      rw [MO35585.two_toReal_eq]
      have h := (e.summable_iff (f := fun n => ‖x n‖ ^ (2 : ℝ))).mpr (by
        have hs := MO35585.l2_summable_sq x
        simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs)
      simpa [Function.comp_def] using h⟩
  let ofW : lp (fun _ : w => ℝ) 2 → MO35585.l2 := fun y =>
    ⟨fun n => y (e.symm n), memℓp_gen <| by
      rw [MO35585.two_toReal_eq]
      have hs := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      rw [MO35585.two_toReal_eq] at hs
      have h := (e.symm.summable_iff (f := fun i => ‖y i‖ ^ (2 : ℝ))).mpr hs
      simpa [Function.comp_def] using h⟩
  have htoW_iso : Isometry toW := by
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm1 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (toW x₁ - toW x₂)
    have hnorm2 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (x₁ - x₂)
    rw [hnorm1, hnorm2]
    congr 1
    have hsub : ∀ i : w, ‖(toW x₁ - toW x₂) i‖ ^ (2 : ENNReal).toReal =
        ‖(x₁ - x₂) (e i)‖ ^ (2 : ENNReal).toReal := fun i => rfl
    simp_rw [hsub]
    exact e.tsum_eq (fun n => ‖(x₁ - x₂) n‖ ^ (2 : ENNReal).toReal)
  have hofW_iso : Isometry ofW := by
    rw [isometry_iff_dist_eq]
    intro y₁ y₂
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm1 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (ofW y₁ - ofW y₂)
    have hnorm2 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (y₁ - y₂)
    rw [hnorm1, hnorm2]
    congr 1
    have hsub : ∀ n : ℕ, ‖(ofW y₁ - ofW y₂) n‖ ^ (2 : ENNReal).toReal =
        ‖(y₁ - y₂) (e.symm n)‖ ^ (2 : ENNReal).toReal := fun n => rfl
    simp_rw [hsub]
    exact e.symm.tsum_eq (fun i => ‖(y₁ - y₂) i‖ ^ (2 : ENNReal).toReal)
  let reidx : MO35585.l2 ≃ₜ lp (fun _ : w => ℝ) 2 :=
    { toFun := toW
      invFun := ofW
      left_inv := fun x => by ext n; simp [toW, ofW]
      right_inv := fun y => by ext i; simp [toW, ofW]
      continuous_toFun := htoW_iso.continuous
      continuous_invFun := hofW_iso.continuous }
  let Ψ : MO35585.l2 ≃ₜ H := reidx.trans b.repr.symm.toHomeomorph
  refine ⟨Ψ '' MO35585.C, ?_, ?_, ?_, fun n => Ψ '' MO35585.F n, ?_, ?_⟩
  · exact Ψ.isClosed_image.mpr MO35585.isClosed_C
  · exact MO35585.isConnected_C.image Ψ Ψ.continuous.continuousOn
  · exact MO35585.nontrivial_C.image Ψ.injective
  · intro n
    have ⟨hFn_closed, hFn_td⟩ := MO35585.F_closed_and_td n
    refine ⟨Ψ.isClosed_image.mpr hFn_closed, ?_⟩
    intro S hS hSpre x hx y hy
    have hpre : IsPreconnected (Ψ.symm '' S) := hSpre.image Ψ.symm Ψ.symm.continuous.continuousOn
    have hsub : Ψ.symm '' S ⊆ MO35585.F n := by
      rintro z ⟨w', hw', rfl⟩
      rcases hS hw' with ⟨z', hz', rfl⟩
      simpa using hz'
    have heq := hFn_td _ hsub hpre ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact Ψ.symm.injective heq
  · rw [MO35585.C_eq_iUnion_F, Set.image_iUnion]
