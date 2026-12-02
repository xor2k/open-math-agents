import OMAStatements.S_mo_5181
import Mathlib

namespace OMA.P_mo_5181

open scoped ContDiff

noncomputable def lfs_st (c : ℝ → (ℝ →₀ ℝ)) (T J : ℕ → Finset ℝ → ℝ) :
    ℕ → Finset ℝ × (ℝ → ℝ)
  | 0 => (∅, 0)
  | k + 1 =>
    ((lfs_st c T J k).1 ∪ (c (T k (lfs_st c T J k).1)).support,
      Function.update (lfs_st c T J k).2 (J k (lfs_st c T J k).1)
        (((k : ℝ) - ∑ x ∈ (c (T k (lfs_st c T J k).1)).support,
            (lfs_st c T J k).2 x * c (T k (lfs_st c T J k).1) x)
          / c (T k (lfs_st c T J k).1) (J k (lfs_st c T J k).1)))

lemma lfs_mono (c : ℝ → (ℝ →₀ ℝ)) (T J : ℕ → Finset ℝ → ℝ) {n m : ℕ} (h : n ≤ m) :
    (lfs_st c T J n).1 ⊆ (lfs_st c T J m).1 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma lfs_zero (c : ℝ → (ℝ →₀ ℝ)) (T J : ℕ → Finset ℝ → ℝ)
    (hJ : ∀ k F, J k F ∈ (c (T k F)).support) (n : ℕ) (x : ℝ)
    (hx : x ∉ (lfs_st c T J n).1) : (lfs_st c T J n).2 x = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [lfs_st, Finset.mem_union, not_or] at hx ⊢
    have hne : x ≠ J k (lfs_st c T J k).1 := by
      rintro rfl; exact hx.2 (hJ _ _)
    rw [Function.update_of_ne hne]
    exact ih hx.1

lemma lfs_stable (c : ℝ → (ℝ →₀ ℝ)) (T J : ℕ → Finset ℝ → ℝ)
    (hJ2 : ∀ k F, J k F ∉ F) {n m : ℕ} (h : n ≤ m) (x : ℝ)
    (hx : x ∈ (lfs_st c T J n).1) : (lfs_st c T J m).2 x = (lfs_st c T J n).2 x := by
  induction h with
  | refl => rfl
  | step hle ih =>
    rename_i m
    simp only [lfs_st]
    have hne : x ≠ J m (lfs_st c T J m).1 := by
      rintro rfl; exact hJ2 _ _ (lfs_mono c T J hle hx)
    rw [Function.update_of_ne hne]
    exact ih

lemma lfs_sum (c : ℝ → (ℝ →₀ ℝ)) (T J : ℕ → Finset ℝ → ℝ)
    (hJ : ∀ k F, J k F ∈ (c (T k F)).support) (hJ2 : ∀ k F, J k F ∉ F) (k : ℕ) :
    ∑ x ∈ (c (T k (lfs_st c T J k).1)).support,
      (lfs_st c T J (k + 1)).2 x * c (T k (lfs_st c T J k).1) x = k := by
  set F := (lfs_st c T J k).1 with hF
  set W := (lfs_st c T J k).2 with hW
  set t := T k F
  set j := J k F
  have hj : j ∈ (c t).support := hJ k F
  have hj0 : c t j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hWj : W j = 0 := lfs_zero c T J hJ k j (hJ2 k F)
  have e1 : (lfs_st c T J (k + 1)).2 = Function.update W j
      (((k : ℝ) - ∑ x ∈ (c t).support, W x * c t x) / c t j) := rfl
  rw [e1, ← Finset.add_sum_erase _ _ hj, Function.update_self]
  have e2 : ∑ x ∈ (c t).support.erase j,
      Function.update W j (((k : ℝ) - ∑ x ∈ (c t).support, W x * c t x) / c t j) x * c t x
      = ∑ x ∈ (c t).support.erase j, W x * c t x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  have e3 : ∑ x ∈ (c t).support, W x * c t x = ∑ x ∈ (c t).support.erase j, W x * c t x := by
    rw [← Finset.add_sum_erase _ _ hj, hWj, zero_mul, zero_add]
  rw [e2, e3]
  field_simp
  ring

lemma locally_finite_support (c : ℝ → (ℝ →₀ ℝ))
    (hc : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, Continuous fun t => ψ (c t)) (t0 : ℝ) :
    ∃ δ > 0, ∃ F : Finset ℝ, ∀ t, |t - t0| < δ → (c t).support ⊆ F := by
  classical
  by_contra hneg
  have h : ∀ (k : ℕ) (F : Finset ℝ), ∃ t, |t - t0| < 1 / ((k : ℝ) + 1) ∧
      ∃ j, j ∈ (c t).support ∧ j ∉ F := by
    intro k F
    by_contra hk
    apply hneg
    refine ⟨1 / ((k : ℝ) + 1), by positivity, F, fun t ht => ?_⟩
    intro j hj
    by_contra hjF
    exact hk ⟨t, ht, j, hj, hjF⟩
  choose T hT J hJ hJ2 using h
  set st := lfs_st c T J with hst
  let W : ℝ → ℝ := fun x =>
    if hx : ∃ n, x ∈ (st n).1 then (st hx.choose).2 x else 0
  have hW : ∀ n x, x ∈ (st n).1 → W x = (st n).2 x := by
    intro n x hx
    have hex : ∃ n, x ∈ (st n).1 := ⟨n, hx⟩
    simp only [W, dif_pos hex]
    rcases le_total hex.choose n with hle | hle
    · exact (lfs_stable c T J hJ2 hle x hex.choose_spec).symm
    · exact lfs_stable c T J hJ2 hle x hx
  let ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ W
  let t' : ℕ → ℝ := fun k => T k (st k).1
  have hψ : ∀ k : ℕ, ψ (c (t' k)) = k := by
    intro k
    simp only [ψ, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [← lfs_sum c T J hJ hJ2 k]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_comm, hW (k + 1) x]
    simp only [st, lfs_st]
    exact Finset.mem_union_right _ hx
  have ht' : Filter.Tendsto t' Filter.atTop (nhds t0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |t' n - t0| < 1 / ((n : ℝ) + 1) := hT n _
      _ ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hn
      _ < ε := hN
  have hlim : Filter.Tendsto (fun k : ℕ => ψ (c (t' k))) Filter.atTop
      (nhds (ψ (c t0))) := ((hc ψ).tendsto t0).comp ht'
  simp only [hψ] at hlim
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ hlim

lemma exists_inj : ∃ ι : ℕ ⊕ (ℕ → ℕ) → ℝ, Function.Injective ι := by
  have h : Cardinal.mk (ℕ ⊕ (ℕ → ℕ)) ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_sum, Cardinal.mk_real, ← Cardinal.power_def]
    simp [Cardinal.aleph0_power_aleph0, Cardinal.aleph0_add_continuum]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  exact ⟨e, e.injective⟩

noncomputable def ι : ℕ ⊕ (ℕ → ℕ) → ℝ := Classical.choose exists_inj

lemma ι_inj : Function.Injective ι := Classical.choose_spec exists_inj

open Classical in
/-- The kernel of the quadratic form: `K (ι (inl n)) (ι (inr g)) = g n`, zero elsewhere. -/
noncomputable def K (j k : ℝ) : ℝ :=
  if h : (∃ n, ι (Sum.inl n) = j) ∧ (∃ g, ι (Sum.inr g) = k) then
    ((Classical.choose h.2) (Classical.choose h.1) : ℝ)
  else 0

lemma K_spec (n : ℕ) (g : ℕ → ℕ) : K (ι (Sum.inl n)) (ι (Sum.inr g)) = g n := by
  have h : (∃ n', ι (Sum.inl n') = ι (Sum.inl n)) ∧ (∃ g', ι (Sum.inr g') = ι (Sum.inr g)) :=
    ⟨⟨n, rfl⟩, ⟨g, rfl⟩⟩
  rw [K, dif_pos h]
  have h1 := Sum.inl_injective (ι_inj (Classical.choose_spec h.1))
  have h2 := Sum.inr_injective (ι_inj (Classical.choose_spec h.2))
  rw [h1, h2]

lemma K_left (j k : ℝ) (hj : ∀ n, ι (Sum.inl n) ≠ j) : K j k = 0 := by
  rw [K, dif_neg]
  rintro ⟨⟨n, hn⟩, -⟩
  exact hj n hn

lemma K_right (j k : ℝ) (hk : ∀ g, ι (Sum.inr g) ≠ k) : K j k = 0 := by
  rw [K, dif_neg]
  rintro ⟨-, ⟨g, hg⟩⟩
  exact hk g hg

/-- The quadratic form `q x = ∑ j k, K j k x_j x_k`. -/
noncomputable def q (x : ℝ →₀ ℝ) : ℝ :=
  x.sum fun j a => x.sum fun k b => K j k * a * b

lemma q_eq_of_subset (x : ℝ →₀ ℝ) (F : Finset ℝ) (h : x.support ⊆ F) :
    q x = ∑ j ∈ F, ∑ k ∈ F, K j k * x j * x k := by
  rw [q, Finsupp.sum_of_support_subset x h]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.sum_of_support_subset x h]
    intro k _; simp
  · intro j _; simp [Finsupp.sum]

lemma q_smooth (c : ℝ → (ℝ →₀ ℝ))
    (hc : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t : ℝ => ψ (c t)) :
    ContDiff ℝ ∞ fun t : ℝ => q (c t) := by
  rw [contDiff_iff_contDiffAt]
  intro t0
  obtain ⟨δ, hδ, F, hF⟩ := locally_finite_support c (fun ψ => (hc ψ).continuous) t0
  have hcoord : ∀ j, ContDiff ℝ ∞ fun t => c t j := fun j => hc (Finsupp.lapply j)
  have hsm : ContDiff ℝ ∞ fun t => ∑ j ∈ F, ∑ k ∈ F, K j k * c t j * c t k := by
    refine ContDiff.sum fun j _ => ContDiff.sum fun k _ => ?_
    exact (contDiff_const.mul (hcoord j)).mul (hcoord k)
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  have : Metric.ball t0 δ ∈ nhds t0 := Metric.ball_mem_nhds t0 hδ
  filter_upwards [this] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  exact q_eq_of_subset (c t) F (hF t ht)

lemma q_disc (p : Seminorm ℝ (ℝ →₀ ℝ)) : ∃ y : ℝ →₀ ℝ, p y < 1 ∧ 1 ≤ |q y| := by
  set w : ℝ → ℝ := fun j => p (Finsupp.single j 1) with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => apply_nonneg p _
  set g : ℕ → ℕ := fun n => ⌈(w (ι (Sum.inl n)) + n) ^ 2⌉₊ + 1 with hg
  set N : ℕ := ⌈w (ι (Sum.inr g))⌉₊ with hN
  set a := ι (Sum.inl N) with ha
  set b := ι (Sum.inr g) with hb
  have hab : a ≠ b := fun h => by simpa using ι_inj h
  have hgN : (1 : ℝ) ≤ (g N : ℝ) := by
    simp only [hg]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(w (ι (Sum.inl N)) + N) ^ 2⌉₊]
  have hgpos : (0 : ℝ) < g N := by linarith
  set s : ℝ := 1 / Real.sqrt (g N) with hs
  have hspos : 0 < s := by rw [hs]; positivity
  have hss : s * s = 1 / (g N : ℝ) := by
    rw [hs, div_mul_div_comm, one_mul, Real.mul_self_sqrt hgpos.le]
  have hwb : w b ≤ N := Nat.le_ceil _
  have hlt : w a + w b < Real.sqrt (g N) := by
    rw [Real.lt_sqrt (add_nonneg (hw0 a) (hw0 b))]
    calc (w a + w b) ^ 2 ≤ (w a + (N : ℝ)) ^ 2 := by
            have := hw0 a; have := hw0 b; gcongr
      _ ≤ (⌈(w a + (N : ℝ)) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ < (g N : ℝ) := by simp only [hg, ha]; push_cast; linarith
  refine ⟨Finsupp.single a s + Finsupp.single b s, ?_, ?_⟩
  · have e1 : Finsupp.single a s = s • Finsupp.single a (1 : ℝ) := by simp
    have e2 : Finsupp.single b s = s • Finsupp.single b (1 : ℝ) := by simp
    calc p (Finsupp.single a s + Finsupp.single b s)
        ≤ p (Finsupp.single a s) + p (Finsupp.single b s) := map_add_le_add p _ _
      _ = s * (w a + w b) := by
          rw [e1, e2, map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hspos.le]; ring
      _ < s * Real.sqrt (g N) := by gcongr
      _ = 1 := by rw [hs]; field_simp
  · have hsupp : (Finsupp.single a s + Finsupp.single b s).support ⊆ {a, b} := by
      intro x hx
      rw [Finsupp.mem_support_iff] at hx
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      rw [if_neg hne.1.symm, if_neg hne.2.symm] at hx
      simp at hx
    rw [q_eq_of_subset _ _ hsupp]
    have hKaa : K a a = 0 := K_right a a fun g' h => by simpa using ι_inj h
    have hKba : K b a = 0 := K_left b a fun n h => by simpa using ι_inj h
    have hKbb : K b b = 0 := K_left b b fun n h => by simpa using ι_inj h
    have hKab : K a b = g N := K_spec N g
    rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, hKaa, hKba, hKbb, hKab]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab,
      Finsupp.single_eq_of_ne hab.symm]
    have h1 : (g N : ℝ) * (s * s) = 1 := by rw [hss]; field_simp
    ring_nf
    rw [abs_of_nonneg (by positivity)]
    nlinarith [h1]

end OMA.P_mo_5181

open OMA.P_mo_5181 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5181.main) := by
  intro h
  obtain ⟨p, hp⟩ := h q (fun c hc => q_smooth c hc) 0 1 one_pos
  obtain ⟨y, hy1, hy2⟩ := q_disc p
  have h0 : q 0 = 0 := by simp [q]
  have := hp y (by simpa using hy1)
  rw [h0, sub_zero] at this
  linarith
