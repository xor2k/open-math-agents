import OMAStatements.S_mo_98703
import Mathlib

open OMA.S_mo_98703
open Set Filter
open scoped BigOperators Topology

namespace OMA.Mo98703Proof

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def uniform (n : ℕ) : Mat n :=
  fun _ _ => (n : ℝ)⁻¹

lemma uniform_pos {n : ℕ} (i j : Fin n) : 0 < uniform n i j := by
  apply inv_pos.mpr
  exact_mod_cast Nat.zero_lt_of_lt i.isLt

lemma uniform_mem (n : ℕ) : uniform n ∈ doublyStochastic ℝ (Fin n) := by
  have hs (i : Fin n) : (∑ _j : Fin n, (n : ℝ)⁻¹) = 1 := by
    have hn : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.zero_lt_of_lt i.isLt
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using (mul_inv_cancel₀ hn.ne')
  exact mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j => (uniform_pos i j).le, hs, hs⟩

lemma continuous_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun P : Mat n => P i j) :=
  (continuous_id : Continuous (id : Mat n → Mat n)).matrix_elem i j

lemma compact_stochastic (n : ℕ) :
    IsCompact (doublyStochastic ℝ (Fin n) : Set (Mat n)) := by
  let S : Set (Mat n) := doublyStochastic ℝ (Fin n)
  have heq : S =
      (⋂ i, ⋂ j, {P : Mat n | 0 ≤ P i j}) ∩
        ((⋂ i, {P : Mat n | (∑ j, P i j) = 1}) ∩
         (⋂ j, {P : Mat n | (∑ i, P i j) = 1})) := by
    ext P
    simp [S, mem_doublyStochastic_iff_sum]
  have hrow (i : Fin n) : Continuous (fun P : Mat n => ∑ j, P i j) :=
    continuous_finsetSum _ fun j _ => continuous_entry i j
  have hcol (j : Fin n) : Continuous (fun P : Mat n => ∑ i, P i j) :=
    continuous_finsetSum _ fun i _ => continuous_entry i j
  have hclosed : IsClosed S := by
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_entry i j)).inter
        ((isClosed_iInter fun i => isClosed_eq (hrow i) continuous_const).inter
         (isClosed_iInter fun j => isClosed_eq (hcol j) continuous_const))
  have hbox : IsCompact {P : Mat n | ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1} := by
    exact isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  apply hbox.of_isClosed_subset hclosed
  intro P hP
  obtain ⟨hn, hr, _⟩ := mem_doublyStochastic_iff_sum.mp
    (show P ∈ doublyStochastic ℝ (Fin n) from hP)
  change ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1
  intro i j
  refine ⟨hn i j, ?_⟩
  calc
    P i j ≤ ∑ k, P i k :=
      Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j)
    _ = 1 := hr i

lemma likelihood_continuous {n : ℕ} (C : Mat n) (hc : ∀ i j, 0 ≤ C i j) :
    Continuous (emissionLikelihood C) := by
  unfold emissionLikelihood
  apply continuous_finsetProd Finset.univ
  intro i _
  apply continuous_finsetProd Finset.univ
  intro j _
  exact (Real.continuous_rpow_const (hc i j)).comp (continuous_entry i j)

noncomputable def logValue {n : ℕ} (C P : Mat n) : ℝ :=
  ∑ i, ∑ j, C i j * Real.log (P i j)

lemma likelihood_exp {n : ℕ} {C P : Mat n}
    (h : ∀ i j, C i j ≠ 0 → 0 < P i j) :
    emissionLikelihood C P = Real.exp (logValue C P) := by
  simp only [emissionLikelihood, logValue, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  change (P i j) ^ (C i j) = Real.exp (C i j * Real.log (P i j))
  by_cases hc : C i j = 0
  · simp [hc]
  · rw [Real.rpow_def_of_pos (h i j hc), mul_comm (Real.log (P i j)) (C i j)]

lemma likelihood_zero {n : ℕ} {C P : Mat n} (i j : Fin n)
    (hp : P i j = 0) (hc : C i j ≠ 0) :
    emissionLikelihood C P = 0 := by
  unfold emissionLikelihood
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hp]
  exact Real.zero_rpow hc

def Balanced {n : ℕ} (D : Mat n) : Prop :=
  (∀ i, (∑ j, D i j) = 0) ∧ (∀ j, (∑ i, D i j) = 0)

lemma balanced_add {n : ℕ} {D E : Mat n} (hd : Balanced D) (he : Balanced E) :
    Balanced (D + E) := by
  constructor
  · intro i
    simp only [Matrix.add_apply, Finset.sum_add_distrib, hd.1 i, he.1 i, add_zero]
  · intro j
    simp only [Matrix.add_apply, Finset.sum_add_distrib, hd.2 j, he.2 j, add_zero]

lemma balanced_smul {n : ℕ} {D : Mat n} (hd : Balanced D) (t : ℝ) :
    Balanced (t • D) := by
  constructor
  · intro i
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hd.1 i, mul_zero]
  · intro j
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hd.2 j, mul_zero]

lemma balanced_sub {n : ℕ} {P Q : Mat n}
    (hp : P ∈ doublyStochastic ℝ (Fin n)) (hq : Q ∈ doublyStochastic ℝ (Fin n)) :
    Balanced (P - Q) := by
  obtain ⟨_, hpr, hpc⟩ := mem_doublyStochastic_iff_sum.mp hp
  obtain ⟨_, hqr, hqc⟩ := mem_doublyStochastic_iff_sum.mp hq
  constructor
  · intro i
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hpr i, hqr i, sub_self]
  · intro j
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hpc j, hqc j, sub_self]

noncomputable def cost {n : ℕ} (W : Mat n) : Mat n →ₗ[ℝ] ℝ where
  toFun D := ∑ i, ∑ j, W i j * D i j
  map_add' D E := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t D := by
    change (∑ i, ∑ j, W i j * (t * D i j)) = t * (∑ i, ∑ j, W i j * D i j)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring

lemma row_single {n : ℕ} (i j k : Fin n) :
    (∑ l, Matrix.single i j (1 : ℝ) k l) = if i = k then 1 else 0 := by
  by_cases h : i = k <;> simp [Matrix.single_apply, h]

lemma col_single {n : ℕ} (i j l : Fin n) :
    (∑ k, Matrix.single i j (1 : ℝ) k l) = if j = l then 1 else 0 := by
  by_cases h : j = l <;> simp [Matrix.single_apply, h]

lemma cost_single {n : ℕ} (W : Mat n) (i j : Fin n) :
    cost W (Matrix.single i j 1) = W i j := by
  change (∑ k, ∑ l, W k l * Matrix.single i j (1 : ℝ) k l) = W i j
  calc
    _ = ∑ k, (if i = k then W k j else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : i = k <;> simp [Matrix.single_apply, h, mul_ite]
    _ = W i j := by simp

set_option maxHeartbeats 3000000 in
lemma directional_le {n : ℕ} {C P : Mat n}
    (hp : P ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ Q ∈ doublyStochastic ℝ (Fin n),
      emissionLikelihood C Q ≤ emissionLikelihood C P)
    (hs : ∀ i j, C i j ≠ 0 → 0 < P i j)
    (D : Mat n) (hd : Balanced D) (hz : ∀ i j, P i j = 0 → 0 ≤ D i j) :
    cost (fun i j => C i j / P i j) D ≤ 0 := by
  obtain ⟨hn, hr, hcol⟩ := mem_doublyStochastic_iff_sum.mp hp
  let line (t : ℝ) : Mat n := P + t • D
  have line_apply (t : ℝ) (i j : Fin n) :
      line t i j = P i j + t * D i j := by
    simp only [line, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have he (i j : Fin n) : ∀ᶠ t : ℝ in 𝓝 0, 0 < P i j → 0 < line t i j := by
    by_cases h : 0 < P i j
    · have hopen : IsOpen {t : ℝ | 0 < P i j + t * D i j} :=
        isOpen_lt continuous_const
          (continuous_const.add (continuous_id.mul continuous_const))
      have hzero : (0 : ℝ) ∈ {t : ℝ | 0 < P i j + t * D i j} := by
        simpa using h
      have ht : ∀ᶠ t : ℝ in 𝓝 0, 0 < P i j + t * D i j :=
        hopen.mem_nhds hzero
      exact ht.mono fun t ht _ => by simpa only [line_apply] using ht
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, 0 < P i j → 0 < line t i j :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (he i)
  have hright : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, t ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  have hloc : IsLocalMaxOn (fun t => logValue C (line t)) (Set.Ioi (0 : ℝ)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, logValue C (line t) ≤ logValue C (line 0)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hevent, hright] with t ht ht0
    have htpos : 0 < t := ht0
    have hfeas : line t ∈ doublyStochastic ℝ (Fin n) := by
      apply mem_doublyStochastic_iff_sum.mpr
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        by_cases hij : P i j = 0
        · rw [line_apply, hij, zero_add]
          exact mul_nonneg htpos.le (hz i j hij)
        · exact (ht i j (lt_of_le_of_ne (hn i j) (fun h => hij h.symm))).le
      · intro i
        simp only [line_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
          hr i, hd.1 i, mul_zero, add_zero]
      · intro j
        simp only [line_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
          hcol j, hd.2 j, mul_zero, add_zero]
    have hpos : ∀ i j, C i j ≠ 0 → 0 < line t i j :=
      fun i j hij => ht i j (hs i j hij)
    have h := hmax (line t) hfeas
    rw [likelihood_exp hpos, likelihood_exp hs, Real.exp_le_exp] at h
    simpa [line] using h
  have hderiv : HasDerivAt (fun t => logValue C (line t))
      (cost (fun i j => C i j / P i j) D) 0 := by
    change HasDerivAt (fun t : ℝ => ∑ i, ∑ j, C i j * Real.log (line t i j))
      (∑ i, ∑ j, (C i j / P i j) * D i j) 0
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    by_cases hc : C i j = 0
    · simpa only [hc, zero_mul, zero_div] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · have hlin : HasDerivAt (fun t : ℝ => line t i j) (D i j) 0 := by
        simpa only [line_apply, id_eq, one_mul] using
          (((hasDerivAt_id (0 : ℝ)).mul_const (D i j)).const_add (P i j))
      have hne : line 0 i j ≠ 0 := by
        simpa only [line_apply, zero_mul, add_zero] using (hs i j hc).ne'
      have h := (hlin.log hne).const_mul (C i j)
      have hval : C i j * (D i j / line 0 i j) = (C i j / P i j) * D i j := by
        simp only [line_apply, zero_mul, add_zero, div_eq_mul_inv]
        ring
      rwa [hval] at h
  have htan : (1 : ℝ) ∈ posTangentConeAt (Set.Ioi (0 : ℝ)) 0 :=
    one_mem_posTangentConeAt_iff_frequently.mpr hright.frequently
  have h := hloc.hasFDerivWithinAt_nonpos hderiv.hasFDerivAt.hasFDerivWithinAt htan
  simpa using h

set_option maxHeartbeats 3000000 in
lemma potentials {n : ℕ} (P W : Mat n) (hp : P ∈ doublyStochastic ℝ (Fin n))
    (hd : ∀ D : Mat n, Balanced D → (∀ i j, P i j = 0 → 0 ≤ D i j) → cost W D ≤ 0) :
    ∃ α β : Fin n → ℝ, ∀ i j,
      W i j ≤ α i + β j ∧ (P i j ≠ 0 → α i + β j = W i j) := by
  classical
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨r⟩ := hn
    let g := cost W
    let S : Set (Mat n × ℝ) := {z | (∀ i j, P i j = 0 → 0 < z.1 i j) ∧ 0 < z.2}
    let T : Set (Mat n × ℝ) := {z | Balanced z.1 ∧ z.2 = g z.1}
    have hTzero : (0 : Mat n × ℝ) ∈ T := by
      change Balanced (0 : Mat n) ∧ (0 : ℝ) = g 0
      exact ⟨by simp [Balanced], by simp⟩
    have hTadd {x y : Mat n × ℝ} (hx : x ∈ T) (hy : y ∈ T) : x + y ∈ T := by
      change Balanced x.1 ∧ x.2 = g x.1 at hx
      change Balanced y.1 ∧ y.2 = g y.1 at hy
      refine ⟨balanced_add hx.1 hy.1, ?_⟩
      change x.2 + y.2 = g (x.1 + y.1)
      rw [g.map_add, hx.2, hy.2]
    have hTsmul (a : ℝ) {x : Mat n × ℝ} (hx : x ∈ T) : a • x ∈ T := by
      change Balanced x.1 ∧ x.2 = g x.1 at hx
      refine ⟨balanced_smul hx.1 a, ?_⟩
      change a * x.2 = g (a • x.1)
      rw [g.map_smul, smul_eq_mul, hx.2]
    have hTconv : Convex ℝ T := by
      apply convex_iff_add_mem.mpr
      intro x hx y hy a b _ _ _
      exact hTadd (hTsmul a hx) (hTsmul b hy)
    have hSconv : Convex ℝ S := by
      apply convex_iff_add_mem.mpr
      intro x hx y hy a b ha hb hab
      change (∀ i j, P i j = 0 → 0 < x.1 i j) ∧ 0 < x.2 at hx
      change (∀ i j, P i j = 0 → 0 < y.1 i j) ∧ 0 < y.2 at hy
      have hcomb (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
        by_cases h : a = 0
        · have hb' : 0 < b := by linarith
          simpa [h] using mul_pos hb' hv
        · exact add_pos_of_pos_of_nonneg
            (mul_pos (lt_of_le_of_ne ha (fun he => h he.symm)) hu) (mul_nonneg hb hv.le)
      exact ⟨fun i j hij => hcomb _ _ (hx.1 i j hij) (hy.1 i j hij),
        hcomb _ _ hx.2 hy.2⟩
    have hSopen : IsOpen S := by
      have heq : S = (⋂ i, ⋂ j, {z : Mat n × ℝ | P i j = 0 → 0 < z.1 i j}) ∩
          {z : Mat n × ℝ | 0 < z.2} := by
        ext z
        simp [S]
      rw [heq]
      refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_).inter
        (isOpen_lt continuous_const continuous_snd)
      by_cases h : P i j = 0
      · simpa [h] using
          (isOpen_lt continuous_const ((continuous_entry i j).comp continuous_fst) :
            IsOpen {z : Mat n × ℝ | 0 < z.1 i j})
      · simpa [h] using (isOpen_univ : IsOpen (Set.univ : Set (Mat n × ℝ)))
    have hdis : Disjoint S T := by
      apply Set.disjoint_left.mpr
      intro z hz ht
      change (∀ i j, P i j = 0 → 0 < z.1 i j) ∧ 0 < z.2 at hz
      change Balanced z.1 ∧ z.2 = g z.1 at ht
      have hle : g z.1 ≤ 0 := hd z.1 ht.1 (fun i j hij => (hz.1 i j hij).le)
      exact (not_lt_of_ge hle) (ht.2 ▸ hz.2)
    obtain ⟨f, u, hfS, hfT⟩ := geometric_hahn_banach_open hSconv hSopen hTconv hdis
    have hu : u ≤ 0 := by simpa using hfT 0 hTzero
    have hfneg (z : Mat n × ℝ) (hz : z ∈ S) : f z < 0 := (hfS z hz).trans_le hu
    have hfzero (z : Mat n × ℝ) (hz : z ∈ T) : f z = 0 := by
      by_contra h
      let a := (u - 1) / f z
      have hle := hfT (a • z) (hTsmul a hz)
      rw [f.map_smul, smul_eq_mul] at hle
      have ha : a * f z = u - 1 := div_mul_cancel₀ _ h
      linarith
    let v := uniform n - P
    have hv : Balanced v := balanced_sub (uniform_mem n) hp
    have hvpos (i j : Fin n) (h : P i j = 0) : 0 < v i j := by
      simpa only [v, Matrix.sub_apply, h, sub_zero] using uniform_pos i j
    have hvS : (v, (1 : ℝ)) ∈ S := ⟨hvpos, zero_lt_one⟩
    have hsplit (d : Mat n) (t : ℝ) : f (d, t) = f (d, 0) + t * f (0, 1) := by
      have heq : (d, t) = (d, (0 : ℝ)) + t • ((0 : Mat n), (1 : ℝ)) := by
        apply Prod.ext
        · change d = d + t • (0 : Mat n)
          simp
        · change t = 0 + t * 1
          simp
      rw [heq, f.map_add, f.map_smul, smul_eq_mul]
    let b := -f (0, 1)
    have hb : 0 < b := by
      have h₁ := hfneg (v, 1) hvS
      have h₂ := hfzero (v, g v) (show (v, g v) ∈ T from ⟨hv, rfl⟩)
      rw [hsplit] at h₁ h₂
      have hgv : g v ≤ 0 := hd v hv (fun i j hij => (hvpos i j hij).le)
      have ht : 0 < 1 - g v := sub_pos.mpr (hgv.trans_lt zero_lt_one)
      have hprod : 0 < (1 - g v) * b := by
        dsimp only [b]
        nlinarith only [h₁, h₂]
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.le h)) hprod
    have hle (d : Mat n) (h : ∀ i j, P i j = 0 → 0 ≤ d i j) : f (d, 0) ≤ 0 := by
      by_contra! hpos
      let t := (1 - f (v, 1)) / f (d, 0)
      have hvneg := hfneg (v, 1) hvS
      have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have hm : (v, (1 : ℝ)) + t • (d, (0 : ℝ)) ∈ S := by
        refine ⟨?_, ?_⟩
        · intro i j hij
          change 0 < v i j + t * d i j
          exact add_pos_of_pos_of_nonneg (hvpos i j hij) (mul_nonneg ht (h i j hij))
        · change 0 < 1 + t * 0
          simp
      have hh := hfneg _ hm
      rw [f.map_add, f.map_smul, smul_eq_mul] at hh
      have ht' : t * f (d, 0) = 1 - f (v, 1) := div_mul_cancel₀ _ hpos.ne'
      linarith
    have hbalance (d : Mat n) (h : Balanced d) : g d - f (d, 0) / b = 0 := by
      have he := hfzero (d, g d) (show (d, g d) ∈ T from ⟨h, rfl⟩)
      rw [hsplit] at he
      have hmul : f (d, 0) = g d * b := by
        dsimp only [b]
        nlinarith only [he]
      rw [hmul]
      field_simp [hb.ne'] <;> ring
    let B (i j : Fin n) : Mat n := Matrix.single i j 1
    let k (i j : Fin n) : ℝ := W i j - f (B i j, 0) / b
    have hB (i j : Fin n) : f (B i j, 0) ≤ 0 := by
      apply hle
      intro a c _
      simp only [B, Matrix.single_apply]
      split <;> norm_num
    have hBzero (i j : Fin n) (hij : P i j ≠ 0) : f (B i j, 0) = 0 := by
      apply le_antisymm (hB i j)
      have hneg : f (-B i j, 0) ≤ 0 := by
        apply hle
        intro a c hac
        have hne : ¬ (i = a ∧ j = c) := by
          rintro ⟨rfl, rfl⟩
          exact hij hac
        simp [B, hne]
      have he : (-B i j, (0 : ℝ)) = -(B i j, (0 : ℝ)) := by
        apply Prod.ext
        · rfl
        · change (0 : ℝ) = -0
          simp
      rw [he, f.map_neg] at hneg
      exact neg_nonpos.mp hneg
    have hquad (i j : Fin n) : k i j + k r r = k i r + k r j := by
      let d := B i j + B r r - B i r - B r j
      have hbal : Balanced d := by
        constructor
        · intro a
          simp only [d, Matrix.add_apply, Matrix.sub_apply, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, B, row_single]
          ring
        · intro a
          simp only [d, Matrix.add_apply, Matrix.sub_apply, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, B, col_single]
          ring
      have h := hbalance d hbal
      have he : (d, (0 : ℝ)) =
          (B i j, (0 : ℝ)) + (B r r, 0) - (B i r, 0) - (B r j, 0) := by
        apply Prod.ext
        · rfl
        · change (0 : ℝ) = 0 + 0 - 0 - 0
          simp
      rw [he] at h
      simp only [d, g, B, map_add, map_sub, cost_single] at h
      dsimp only [k, B]
      linear_combination h
    refine ⟨fun i => k i r, fun j => k r j - k r r, ?_⟩
    intro i j
    have he : k i r + (k r j - k r r) = k i j := by linarith [hquad i j]
    change W i j ≤ k i r + (k r j - k r r) ∧
      (P i j ≠ 0 → k i r + (k r j - k r r) = W i j)
    rw [he]
    constructor
    · have h := div_nonpos_of_nonpos_of_nonneg (hB i j) hb.le
      dsimp only [k]
      linarith
    · intro hij
      simp [k, hBzero i j hij]
  · exact ⟨fun _ => 0, fun _ => 0, fun i => (hn ⟨i⟩).elim⟩

lemma multipliers_of_maximum {n : ℕ} {C P : Mat n} (hc : ∀ i j, 0 ≤ C i j)
    (hp : P ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ Q ∈ doublyStochastic ℝ (Fin n),
      emissionLikelihood C Q ≤ emissionLikelihood C P) :
    ∃ α β : Fin n → ℝ, ∀ i j, 0 ≤ α i + β j ∧ C i j = P i j * (α i + β j) := by
  have hs (i j : Fin n) (hij : C i j ≠ 0) : 0 < P i j := by
    by_contra! h
    have hzero := likelihood_zero (C := C) (P := P) i j
      (le_antisymm h ((mem_doublyStochastic_iff_sum.mp hp).1 i j)) hij
    have ht := hmax (uniform n) (uniform_mem n)
    rw [hzero, likelihood_exp (fun i j _ => uniform_pos i j)] at ht
    exact (not_le_of_gt (Real.exp_pos _)) ht
  let W : Mat n := fun i j => C i j / P i j
  obtain ⟨α, β, hm⟩ := potentials P W hp (directional_le hp hmax hs)
  refine ⟨α, β, fun i j => ⟨?_, ?_⟩⟩
  · exact (div_nonneg (hc i j) ((mem_doublyStochastic_iff_sum.mp hp).1 i j)).trans
      (hm i j).1
  · by_cases h : P i j = 0
    · have hz : C i j = 0 := by
        by_contra hn
        exact (hs i j hn).ne' h
      simp [h, hz]
    · rw [(hm i j).2 h]
      change C i j = P i j * (C i j / P i j)
      field_simp [h]

lemma log_bound {c x y l : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ l)
    (he : c = x * l) (h : c ≠ 0 → 0 < y) :
    c * Real.log y - c * Real.log x ≤ l * (y - x) := by
  by_cases hz : c = 0
  · rw [hz, zero_mul, zero_mul, sub_self]
    by_cases hzero : x = 0
    · simpa [hzero] using mul_nonneg hl hy
    · have hlzero : l = 0 := (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hzero
      simp [hlzero]
  · have hxne : x ≠ 0 := by
      intro hzero
      exact hz (by simpa [hzero] using he)
    have hxpos : 0 < x := lt_of_le_of_ne hx hxne.symm
    have hypos := h hz
    calc
      _ = c * Real.log (y / x) := by rw [Real.log_div hypos.ne' hxne]; ring
      _ ≤ c * (y / x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hypos hxpos)) hc
      _ = _ := by rw [he]; field_simp [hxne] <;> ring

lemma maximum_of_multipliers {n : ℕ} {C P : Mat n} (hc : ∀ i j, 0 ≤ C i j)
    (hp : P ∈ doublyStochastic ℝ (Fin n))
    (hm : ∃ α β : Fin n → ℝ, ∀ i j,
      0 ≤ α i + β j ∧ C i j = P i j * (α i + β j)) :
    ∀ Q ∈ doublyStochastic ℝ (Fin n), emissionLikelihood C Q ≤ emissionLikelihood C P := by
  obtain ⟨α, β, hm⟩ := hm
  intro Q hQ
  have hp0 := (mem_doublyStochastic_iff_sum.mp hp).1
  have hq0 := (mem_doublyStochastic_iff_sum.mp hQ).1
  have hPpos (i j : Fin n) (h : C i j ≠ 0) : 0 < P i j := by
    apply lt_of_le_of_ne (hp0 i j)
    intro he
    exact h (by simpa [he.symm] using (hm i j).2)
  by_cases hQpos : ∀ i j, C i j ≠ 0 → 0 < Q i j
  · rw [likelihood_exp hQpos, likelihood_exp hPpos, Real.exp_le_exp]
    apply sub_nonpos.mp
    have hd := balanced_sub hQ hp
    calc
      logValue C Q - logValue C P =
          ∑ i, ∑ j, (C i j * Real.log (Q i j) - C i j * Real.log (P i j)) := by
        simp only [logValue, Finset.sum_sub_distrib]
      _ ≤ ∑ i, ∑ j, (α i + β j) * (Q - P) i j := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          log_bound (hc i j) (hp0 i j) (hq0 i j) (hm i j).1 (hm i j).2 (hQpos i j)
      _ = 0 := by
        simp only [add_mul, Finset.sum_add_distrib]
        have ha : (∑ i, ∑ j, α i * (Q - P) i j) = 0 := by
          simp only [← Finset.mul_sum, hd.1, mul_zero, Finset.sum_const_zero]
        have hb : (∑ i, ∑ j, β j * (Q - P) i j) = 0 := by
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, hd.2, mul_zero, Finset.sum_const_zero]
        rw [ha, hb, add_zero]
  · push Not at hQpos
    obtain ⟨i, j, hij, hle⟩ := hQpos
    rw [likelihood_zero i j (le_antisymm hle (hq0 i j)) hij, likelihood_exp hPpos]
    exact (Real.exp_pos _).le

end OMA.Mo98703Proof

open OMA.Mo98703Proof

theorem OMA.solution : type_of% @OMA.S_mo_98703.main := by
  intro n C hc
  constructor
  · exact (compact_stochastic n).exists_isMaxOn ⟨uniform n, uniform_mem n⟩
      (likelihood_continuous C hc).continuousOn
  · intro P hp
    exact ⟨multipliers_of_maximum hc hp, maximum_of_multipliers hc hp⟩
