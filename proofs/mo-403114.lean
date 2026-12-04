import OMAStatements.S_mo_403114
open OMA.S_mo_403114
open Filter Topology
open scoped ContDiff

private lemma mo403114_independent {Y : Type*} (w : ℕ → Y → ℝ) (y : ℕ → Y)
    (hne : ∀ n, w n (y n) ≠ 0) (hz : ∀ n m, n < m → w m (y n) = 0) :
    LinearIndependent ℝ w := by
  classical
  rw [linearIndependent_iff']
  intro s g he n hn
  by_contra hn0
  have hex : ∃ i, i ∈ s ∧ g i ≠ 0 := ⟨n, hn, hn0⟩
  let k := Nat.find hex
  have hk : k ∈ s ∧ g k ≠ 0 := Nat.find_spec hex
  have hsum : ∑ i ∈ s, g i * w i (y k) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
      congrFun he (y k)
  rw [Finset.sum_eq_single k] at hsum
  · exact (mul_ne_zero hk.2 (hne k)) hsum
  · intro j hj hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · have hgj : g j = 0 := by
        by_contra hgj
        exact (not_lt_of_ge (Nat.find_min' hex ⟨hj, hgj⟩)) h
      rw [hgj, zero_mul]
    · rw [hz k j h, mul_zero]
  · exact fun h => (h hk.1).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403114.main) := by
  classical
  intro H
  let f : ℝ × ℝ → ℝ := fun z => expNegInvGlue (z.2 - z.1)
  have hf : ContDiff ℝ ∞ f :=
    expNegInvGlue.contDiff.comp (contDiff_snd.sub contDiff_fst)
  obtain ⟨p, q, a, b, c, d, _, _, hc, hd, hD0, he⟩ := H f hf
  let D : ℝ × ℝ → ℝ := fun z => ∑ i, c i z.1 * d i z.2
  have hD : Continuous D :=
    continuous_finsetSum _ (fun i _ =>
      ((hc i).continuous.comp continuous_fst).mul ((hd i).continuous.comp continuous_snd))
  have hopen : IsOpen (D ⁻¹' ({0} : Set ℝ)ᶜ) := isClosed_singleton.isOpen_compl.preimage hD
  have hDn : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), D z ≠ 0 := hopen.mem_nhds hD0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (he.and hDn)
  have hrect (u v : ℝ) (hu : u ∈ Set.Ioo 0 r) (hv : v ∈ Set.Ioo 0 r) :
      f (u, v) * D (u, v) = ∑ i, a i u * b i v ∧ D (u, v) ≠ 0 := by
    apply hball
    rw [Prod.dist_eq, max_lt_iff]
    change dist u 0 < r ∧ dist v 0 < r
    simpa [Real.dist_eq, abs_of_pos hu.1, abs_of_pos hv.1] using And.intro hu.2 hv.2
  let x (n : ℕ) : ℝ := r - r / ((n : ℝ) + 2)
  have hx (n : ℕ) : x n ∈ Set.Ioo 0 r := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨sub_pos.mpr (div_lt_self hr (by linarith)),
      sub_lt_self _ (div_pos hr (by linarith))⟩
  have hmono : StrictMono x := by
    intro n m hnm
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hcast : (n : ℝ) < m := Nat.cast_lt.mpr hnm
    exact sub_lt_sub_left (div_lt_div_of_pos_left hr (by linarith) (by linarith)) r
  let Y := Set.Ioo (0 : ℝ) r
  let y (n : ℕ) : Y := ⟨x (n + 1), hx (n + 1)⟩
  let B (i : Fin p) (v : Y) := b i v
  let w (n : ℕ) (v : Y) := ∑ i, a i (x n) * B i v
  have hw (n : ℕ) (v : Y) :
      f (x n, (v : ℝ)) * D (x n, (v : ℝ)) = w n v ∧
        D (x n, (v : ℝ)) ≠ 0 :=
    hrect (x n) v (hx n) v.property
  have hli : LinearIndependent ℝ w := by
    apply mo403114_independent w y
    · intro n
      rw [← (hw n (y n)).1]
      exact mul_ne_zero (ne_of_gt (expNegInvGlue.pos_of_pos
        (sub_pos.mpr (hmono (Nat.lt_succ_self n))))) (hw n (y n)).2
    · intro n m hnm
      rw [← (hw m (y n)).1]
      change expNegInvGlue (x (n + 1) - x m) * D (x m, x (n + 1)) = 0
      rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (hmono.monotone hnm)), zero_mul]
  let V := Submodule.span ℝ (Set.range B)
  have hwV (n : ℕ) : w n ∈ V := by
    have hsum : w n = ∑ i, a i (x n) • B i := by
      funext t
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  let v (n : ℕ) : V := ⟨w n, hwV n⟩
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp V.subtype
    exact hli
  have hv' := hv.comp (fun i : Fin (p + 1) => i.val) Fin.val_injective
  have : Module.Finite ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range B)
  have hlow := hv'.fintype_card_le_finrank
  have hhigh : Module.finrank ℝ V ≤ p := by
    calc
      Module.finrank ℝ V ≤ (Set.range B).toFinset.card := finrank_span_le_card (Set.range B)
      _ ≤ p := by
        simpa [Set.toFinset_range] using (Finset.card_image_le (s := Finset.univ) (f := B))
  simp only [Fintype.card_fin] at hlow
  omega
