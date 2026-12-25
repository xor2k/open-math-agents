import OMAStatements.S_mo_343828
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_343828 Filter Topology

section classical

lemma root_false {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A]
    [LinearOrderedCommGroupWithZero Γ] (V : Valuation A Γ) (P : Polynomial K) (hP : P.Monic) (h : A)
    (h0 : V (Polynomial.aeval h P) = 0) (hne : V h ≠ 0)
    (hlt : ∀ i < P.natDegree, V (algebraMap K A (P.coeff i)) * V h ^ i < V h ^ P.natDegree) :
    False := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_smul] at h0
  have h1 : V (∑ i ∈ Finset.range P.natDegree, P.coeff i • h ^ i) < V (h ^ P.natDegree) := by
    apply V.map_sum_lt
    · rw [map_pow]; exact pow_ne_zero _ hne
    · intro i hi
      rw [Algebra.smul_def, map_mul, map_pow, map_pow]
      exact hlt i (Finset.mem_range.1 hi)
  rw [add_comm, V.map_add_eq_of_lt_left h1, map_pow] at h0
  exact pow_ne_zero _ hne h0

lemma coeff_lt {K : Type*} [NormedField K] (P : Polynomial K) (h : spectralValue P < 1)
    (i : ℕ) (hi : i < P.natDegree) : ‖P.coeff i‖ < 1 := by
  have h1 : spectralValueTerms P i < 1 := (le_ciSup (spectralValueTerms_bddAbove P) i).trans_lt h
  contrapose! h1
  rw [spectralValueTerms_of_lt_natDegree _ hi]
  apply Real.one_le_rpow h1
  rw [one_div_nonneg, sub_nonneg, Nat.cast_le]
  exact hi.le

lemma key {K A L Γ : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A] [Field L] [Algebra K L] [FiniteDimensional K L]
    [LinearOrderedCommGroupWithZero Γ] (φ : A →ₐ[K] L) (hφ : Function.Surjective φ)
    (V : Valuation A Γ) (hs : ∀ f, V f = 0 ↔ φ f = 0)
    (h1 : ∀ c : K, ‖c‖ ≤ 1 → V (algebraMap K A c) ≤ 1)
    (h2 : ∀ c : K, ‖c‖ < 1 → V (algebraMap K A c) < 1) (h : A) :
    V h ≤ 1 ↔ spectralNorm K L (φ h) ≤ 1 := by
  have hz : ∀ a : A, V (Polynomial.aeval a (minpoly K (φ a))) = 0 := by
    intro a
    rw [hs, ← Polynomial.aeval_algHom_apply, minpoly.aeval]
  have hm : ∀ x : L, (minpoly K x).Monic := fun x => minpoly.monic (Algebra.IsIntegral.isIntegral x)
  constructor
  · intro hV
    by_contra hc
    rw [not_le] at hc
    have hx0 : φ h ≠ 0 := by
      intro h0
      rw [h0, spectralNorm_zero] at hc
      linarith
    obtain ⟨h', hh'⟩ := hφ (φ h)⁻¹
    have hinv : spectralNorm K L (φ h') < 1 := by
      have e : spectralMulAlgNorm K L (φ h) * spectralMulAlgNorm K L (φ h') = 1 := by
        rw [← map_mul, hh', mul_inv_cancel₀ hx0, map_one]
      rw [spectralMulAlgNorm_def, spectralMulAlgNorm_def] at e
      by_contra hcc
      rw [not_lt] at hcc
      nlinarith
    have hVh : V h * V h' = 1 := by
      have e : V (h * h' - 1) = 0 := by
        rw [hs, map_sub, map_mul, hh', mul_inv_cancel₀ hx0, map_one, sub_self]
      have e2 : V (h * h' - 1) < V 1 := by rw [e, map_one]; exact zero_lt_one
      have := V.map_add_eq_of_lt_left e2
      rwa [add_sub_cancel, map_mul, map_one] at this
    have hge : 1 ≤ V h' := by
      rw [← hVh]
      exact mul_le_of_le_one_left' hV
    refine root_false V _ (hm (φ h')) h' (hz h') (zero_lt_one.trans_le hge).ne' ?_
    intro i hi
    have := h2 _ (coeff_lt _ hinv i hi)
    calc _ < 1 * V h' ^ i := by
          apply mul_lt_mul_of_pos_right this
          exact pow_pos (zero_lt_one.trans_le hge) _
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ hge hi.le
  · intro hn
    by_contra hc
    rw [not_le] at hc
    have hco := (spectralValue_le_one_iff (hm (φ h))).1 hn
    refine root_false V _ (hm (φ h)) h (hz h) (zero_lt_one.trans hc).ne' ?_
    intro i hi
    calc _ ≤ 1 * V h ^ i := mul_le_mul_left (h1 _ (hco i)) _
      _ < _ := by rw [one_mul]; exact pow_lt_pow_right₀ hc hi

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [TopologicalSpace A] [Algebra K A] {Ap : Set A}

lemma vle_iff (hc : Continuous (algebraMap K A)) (hb : ∀ c : K, ‖c‖ ≤ 1 → algebraMap K A c ∈ Ap)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] (φ : A →ₐ[K] L)
    (hφ : Function.Surjective φ) (v : Spa A Ap) (hs : ∀ f, φ f = 0 ↔ v.rel.vle f 0) (h : A) :
    v.rel.vle h 1 ↔ spectralNorm K L (φ h) ≤ 1 := by
  letI := v.rel
  have hV : ∀ x y : A, v.rel.vle x y ↔ ValuativeRel.valuation A x ≤ ValuativeRel.valuation A y :=
    fun x y => Valuation.Compatible.vle_iff_le x y
  have h1 : ∀ c : K, ‖c‖ ≤ 1 → ValuativeRel.valuation A (algebraMap K A c) ≤ 1 := by
    intro c hc1
    have := (hV _ _).1 (v.bound _ (hb c hc1))
    rwa [map_one] at this
  rw [hV, map_one]
  refine key φ hφ _ ?_ h1 ?_ h
  · intro f
    rw [hs, hV, map_zero, le_zero_iff]
  · intro c hc1
    have ho := (v.cont 1 v.rel.not_vle_one_zero).preimage hc
    have h0 : (0 : K) ∈ algebraMap K A ⁻¹' {f | ¬ v.rel.vle 1 f} := by
      simpa using v.rel.not_vle_one_zero
    have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1
    obtain ⟨n, hn⟩ := (ht.eventually (ho.mem_nhds h0)).exists
    have hn' : ¬ v.rel.vle 1 (algebraMap K A (c ^ n)) := hn
    rw [hV, map_one, map_pow, map_pow] at hn'
    by_contra hcc
    exact hn' (one_le_pow₀ (not_lt.1 hcc))

lemma exists_inv {m : Ideal A} (hm : m.IsMaximal) {g : A} (hg : g ∉ m) : ∃ h, g * h - 1 ∈ m := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.exists_inv (I := m) (a := Ideal.Quotient.mk m g)
    (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨h, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy, map_one, sub_self]

lemma reduce (v : Spa A Ap) (m : Ideal A) (hs : ∀ f, f ∈ m ↔ v.rel.vle f 0) (f g h : A)
    (hh : g * h - 1 ∈ m) : v.rel.vle f g ↔ v.rel.vle (f * h) 1 := by
  letI := v.rel
  have hV : ∀ x y : A, v.rel.vle x y ↔ ValuativeRel.valuation A x ≤ ValuativeRel.valuation A y :=
    fun x y => Valuation.Compatible.vle_iff_le x y
  have hgh : ValuativeRel.valuation A g * ValuativeRel.valuation A h = 1 := by
    have e : ValuativeRel.valuation A (g * h - 1) = 0 := by
      rwa [hs, hV, map_zero, le_zero_iff] at hh
    have e2 : ValuativeRel.valuation A (g * h - 1) < ValuativeRel.valuation A 1 := by
      rw [e, map_one]; exact zero_lt_one
    have := (ValuativeRel.valuation A).map_add_eq_of_lt_left e2
    rwa [add_sub_cancel, map_mul, map_one] at this
  have hpos : 0 < ValuativeRel.valuation A h := by
    rw [zero_lt_iff]
    intro h0
    rw [h0, mul_zero] at hgh
    exact zero_ne_one hgh
  rw [hV, hV, map_mul, map_one, ← hgh, mul_le_mul_iff_left₀ hpos]

lemma uniq (hc : Continuous (algebraMap K A)) (hb : ∀ c : K, ‖c‖ ≤ 1 → algebraMap K A c ∈ Ap)
    (v w : Spa A Ap) (m : Ideal A) (hv : ClassicalAt K v m) (hw : ClassicalAt K w m) : v = w := by
  obtain ⟨hm, hf, hsv⟩ := hv
  obtain ⟨-, -, hsw⟩ := hw
  have hrel : v.rel = w.rel := by
    apply ValuativeRel.ext
    funext f g
    apply propext
    by_cases hg : g ∈ m
    · have t : ∀ u : Spa A Ap, (∀ f, f ∈ m ↔ u.rel.vle f 0) → (u.rel.vle f g ↔ f ∈ m) := by
        intro u hu
        letI := u.rel
        rw [hu]
        exact ⟨fun h => u.rel.vle_trans h ((hu g).1 hg),
          fun h => u.rel.vle_trans h (ValuativeRel.zero_vle g)⟩
      exact (t v hsv).trans (t w hsw).symm
    · obtain ⟨h, hh⟩ := exists_inv hm hg
      letI : Field (A ⧸ m) := Ideal.Quotient.field m
      have hφ : Function.Surjective (Ideal.Quotient.mkₐ K m) := Ideal.Quotient.mkₐ_surjective K m
      have hz : ∀ f, Ideal.Quotient.mkₐ K m f = 0 ↔ f ∈ m := fun f =>
        Ideal.Quotient.eq_zero_iff_mem
      exact (reduce v m hsv f g h hh).trans
        ((vle_iff hc hb (Ideal.Quotient.mkₐ K m) hφ v (fun f => (hz f).trans (hsv f)) _).trans
        ((vle_iff hc hb (Ideal.Quotient.mkₐ K m) hφ w (fun f => (hz f).trans (hsw f)) _).symm.trans
          (reduce w m hsw f g h hh).symm))
  cases v; cases w; cases hrel; rfl

lemma closed (hc : Continuous (algebraMap K A)) (hb : ∀ c : K, ‖c‖ ≤ 1 → algebraMap K A c ∈ Ap)
    (v : Spa A Ap) (m : Ideal A) (hv : ClassicalAt K v m) : IsClosed {v} := by
  rw [← closure_subset_iff_isClosed]
  intro w hw
  rw [mem_closure_iff] at hw
  obtain ⟨hm, hf, hsv⟩ := hv
  letI := w.rel
  have h1 : ∀ f ∈ m, w.rel.vle f 0 := by
    intro f hfm
    by_contra hn
    obtain ⟨u, hu, rfl⟩ := hw {u | u.rel.vle f f ∧ ¬ u.rel.vle f 0}
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, f, rfl⟩) ⟨ValuativeRel.vle_refl f, hn⟩
    exact hu.2 ((hsv f).1 hfm)
  refine (uniq hc hb v w m ⟨hm, hf, hsv⟩ ⟨hm, hf, fun f => ⟨h1 f, fun h => ?_⟩⟩).symm
  by_contra hfm
  obtain ⟨g, hg⟩ := exists_inv hm hfm
  apply w.rel.not_vle_one_zero
  have a1 : w.rel.vle (f * g) 0 := by simpa using w.rel.mul_vle_mul_left h g
  have a2 : w.rel.vle ((f * g - 1) * (-1)) 0 := by
    simpa using w.rel.mul_vle_mul_left (h1 _ hg) (-1)
  have := w.rel.vle_add a1 a2
  convert this using 1
  ring

end classical

section tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

lemma nsub (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have := IsUltrametricDist.norm_add_le_max a (-b)
  rwa [norm_neg, ← sub_eq_add_neg] at this

def Lead (f : PowerSeries K) (s : ℝ) (n : ℕ) : Prop :=
  ‖PowerSeries.coeff n f‖ = s ∧ (∀ i, ‖PowerSeries.coeff i f‖ ≤ s) ∧
    ∀ i < n, ‖PowerSeries.coeff i f‖ < s

lemma Lead.uniq {f : PowerSeries K} {s t : ℝ} {n m : ℕ} (h : Lead f s n) (h' : Lead f t m) :
    s = t ∧ n = m := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  have e : s = t := le_antisymm (a ▸ b' n) (a' ▸ b m)
  refine ⟨e, ?_⟩
  rcases lt_trichotomy n m with h | h | h
  · have := c' n h; linarith
  · exact h
  · have := c m h; linarith

lemma exists_lead (f : Tate K) : ∃ s n, Lead f.1 s n := by
  have hf : Tendsto (fun n => ‖PowerSeries.coeff n f.1‖) atTop (𝓝 0) := f.2
  have hk : ∃ k, ∀ i, ‖PowerSeries.coeff i f.1‖ ≤ ‖PowerSeries.coeff k f.1‖ := by
    by_cases h : ∀ i, PowerSeries.coeff i f.1 = 0
    · exact ⟨0, fun i => by rw [h, h]⟩
    · push Not at h
      obtain ⟨j, hj⟩ := h
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually_lt_const (norm_pos_iff.2 hj))
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.range (N + j + 1))
        (fun n => ‖PowerSeries.coeff n f.1‖) ⟨0, by simp⟩
      refine ⟨k, fun i => ?_⟩
      by_cases hi : i < N
      · exact hk i (Finset.mem_range.2 (by omega))
      · exact (hN i (not_lt.1 hi)).le.trans (hk j (Finset.mem_range.2 (by omega)))
  obtain ⟨k, hk⟩ := hk
  classical
  have hex : ∃ n, ‖PowerSeries.coeff n f.1‖ = ‖PowerSeries.coeff k f.1‖ := ⟨k, rfl⟩
  exact ⟨_, Nat.find hex, Nat.find_spec hex, hk,
    fun i hi => lt_of_le_of_ne (hk i) (Nat.find_min hex hi)⟩

noncomputable def S (f : Tate K) : ℝ := (exists_lead f).choose
noncomputable def N (f : Tate K) : ℕ := (exists_lead f).choose_spec.choose
lemma hL (f : Tate K) : Lead f.1 (S f) (N f) := (exists_lead f).choose_spec.choose_spec

lemma S_nonneg (f : Tate K) : 0 ≤ S f := (hL f).1 ▸ norm_nonneg _

lemma S_zero : S (0 : Tate K) = 0 ∧ N (0 : Tate K) = 0 :=
  (hL 0).uniq ⟨by simp, by simp, by simp⟩

lemma S_one : S (1 : Tate K) = 1 ∧ N (1 : Tate K) = 0 := by
  refine (hL 1).uniq ⟨by simp, fun i => ?_, by simp⟩
  change ‖PowerSeries.coeff i (1 : PowerSeries K)‖ ≤ 1
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp

lemma S_eq_zero {f : Tate K} (h : S f = 0) : f = 0 := by
  apply Subtype.ext
  ext i
  have := (hL f).2.1 i
  rw [h] at this
  simpa using this

lemma S_pos {f : Tate K} (h : f ≠ 0) : 0 < S f :=
  lt_of_le_of_ne (S_nonneg f) fun e => h (S_eq_zero e.symm)

lemma lead_mul {f g : PowerSeries K} {s t : ℝ} {n m : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hf : Lead f s n) (hg : Lead g t m) : Lead (f * g) (s * t) (n + m) := by
  have hle : ∀ i j, ‖PowerSeries.coeff i f * PowerSeries.coeff j g‖ ≤ s * t := fun i j => by
    rw [norm_mul]
    exact mul_le_mul (hf.2.1 i) (hg.2.1 j) (norm_nonneg _) hs.le
  have hlt : ∀ i j, (i < n ∨ j < m) → ‖PowerSeries.coeff i f * PowerSeries.coeff j g‖ < s * t := by
    intro i j h
    rw [norm_mul]
    rcases h with h | h
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hf.2.2 i h) (hg.2.1 j) (norm_nonneg _) ht
    · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hf.2.1 i) (hg.2.2 j h) (norm_nonneg _) hs
  have hsum : ∀ T : Finset (ℕ × ℕ), (∀ p ∈ T, p.1 < n ∨ p.2 < m) →
      ‖∑ p ∈ T, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ < s * t := by
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simpa using mul_pos hs ht
    · obtain ⟨p, hp, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)
      exact h.trans_lt (hlt _ _ (hT p hp))
  have hall : ∀ i, ‖PowerSeries.coeff i (f * g)‖ ≤ s * t := by
    intro i
    rw [PowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_pos hs ht).le
      fun p _ => hle _ _
  refine ⟨le_antisymm (hall _) ?_, hall, ?_⟩
  · have hmem : (n, m) ∈ Finset.HasAntidiagonal.antidiagonal (n + m) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hr := hsum ((Finset.HasAntidiagonal.antidiagonal (n + m)).erase (n, m)) (by
      rintro ⟨i, j⟩ hp
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, Ne, Prod.mk.injEq] at hp
      dsimp only at hp ⊢
      omega)
    set r := ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + m)).erase (n, m),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g
    have hmain : ‖PowerSeries.coeff n f * PowerSeries.coeff m g‖ = s * t := by
      rw [norm_mul, hf.1, hg.1]
    by_contra hc
    rw [not_le] at hc
    have := nsub (PowerSeries.coeff n f * PowerSeries.coeff m g + r) r
    rw [add_sub_cancel_right, hmain] at this
    exact absurd (this.trans_lt (max_lt hc hr)) (lt_irrefl _)
  · intro i hi
    rw [PowerSeries.coeff_mul]
    apply hsum
    rintro ⟨a, b⟩ hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    omega

lemma SN_mul {f g : Tate K} (hf : f ≠ 0) (hg : g ≠ 0) :
    S (f * g) = S f * S g ∧ N (f * g) = N f + N g :=
  (hL (f * g)).uniq (lead_mul (S_pos hf) (S_pos hg) (hL f) (hL g))

lemma S_mul (f g : Tate K) : S (f * g) = S f * S g := by
  by_cases hf : f = 0
  · subst hf; rw [zero_mul, S_zero.1, zero_mul]
  by_cases hg : g = 0
  · subst hg; rw [mul_zero, S_zero.1, mul_zero]
  exact (SN_mul hf hg).1

lemma norm_coeff_add (f g : Tate K) (i : ℕ) : ‖PowerSeries.coeff i (f + g).1‖ ≤
    max ‖PowerSeries.coeff i f.1‖ ‖PowerSeries.coeff i g.1‖ := by
  change ‖PowerSeries.coeff i (f.1 + g.1)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma S_add {f g : Tate K} {t : ℝ} (hf : S f ≤ t) (hg : S g ≤ t) : S (f + g) ≤ t := by
  rw [← (hL (f + g)).1]
  exact (norm_coeff_add f g _).trans
    (max_le (((hL f).2.1 _).trans hf) (((hL g).2.1 _).trans hg))

lemma near {f h : Tate K} (H : ∀ n, ‖PowerSeries.coeff n h.1 - PowerSeries.coeff n f.1‖ < S h) :
    S f = S h ∧ N f = N h := by
  have hb : ∀ i, ‖PowerSeries.coeff i f.1‖ ≤
      max ‖PowerSeries.coeff i h.1‖ ‖PowerSeries.coeff i h.1 - PowerSeries.coeff i f.1‖ := by
    intro i
    have := nsub (PowerSeries.coeff i h.1) (PowerSeries.coeff i h.1 - PowerSeries.coeff i f.1)
    rwa [sub_sub_cancel] at this
  have hle : ∀ i, ‖PowerSeries.coeff i f.1‖ ≤ S h := fun i =>
    (hb i).trans (max_le ((hL h).2.1 i) (H i).le)
  refine (hL f).uniq ⟨le_antisymm (hle _) ?_, hle, fun i hi =>
    (hb i).trans_lt (max_lt ((hL h).2.2 i hi) (H i))⟩
  by_contra hc
  rw [not_le] at hc
  have := IsUltrametricDist.norm_add_le_max
    (PowerSeries.coeff (N h) h.1 - PowerSeries.coeff (N h) f.1) (PowerSeries.coeff (N h) f.1)
  rw [sub_add_cancel, (hL h).1] at this
  exact absurd (this.trans_lt (max_lt (H _) hc)) (lt_irrefl _)

noncomputable def relG : ValuativeRel (Tate K) where
  vle f g := S f ≤ S g
  vle_total f g := le_total _ _
  vle_trans h h' := le_trans h h'
  vle_add h h' := S_add h h'
  mul_vle_mul_left h z := by
    rw [S_mul, S_mul]; exact mul_le_mul_of_nonneg_right h (S_nonneg z)
  vle_mul_cancel {x y z} hz h := by
    rw [S_zero.1, not_le] at hz
    rw [S_mul, S_mul] at h
    exact le_of_mul_le_mul_right h hz
  not_vle_one_zero := by rw [S_zero.1, S_one.1]; norm_num
  vle_mul_comm {x y} := by rw [mul_comm]

def W (f g : Tate K) : Prop := S f < S g ∨ (S f = S g ∧ N g ≤ N f)

lemma W.le {f g : Tate K} (h : W f g) : S f ≤ S g := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

lemma W.lt {f g : Tate K} (h : W f g) {i : ℕ} (hi : i < N g) :
    ‖PowerSeries.coeff i f.1‖ < S g := by
  rcases h with h | h
  · exact ((hL f).2.1 i).trans_lt h
  · rw [← h.1]; exact (hL f).2.2 i (hi.trans_le h.2)

lemma zero_W (f : Tate K) : W 0 f := by
  by_cases hf : f = 0
  · subst hf; exact Or.inr ⟨rfl, le_rfl⟩
  · left; rw [S_zero.1]; exact S_pos hf

lemma W_zero {f : Tate K} (h : W f 0) : f = 0 :=
  S_eq_zero (le_antisymm (h.le.trans S_zero.1.le) (S_nonneg f))

noncomputable def relW : ValuativeRel (Tate K) where
  vle := W
  vle_total f g := by
    unfold W
    rcases lt_trichotomy (S f) (S g) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (N f) (N g) with h' | h'
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
      · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl h)
  vle_trans {z y x} h h' := by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inl (h.trans_eq h'.1)
    · exact Or.inl (h.1.trans_lt h')
    · exact Or.inr ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  vle_add {x y z} h h' := by
    rcases (S_add h.le h'.le).lt_or_eq with e | e
    · exact Or.inl e
    · refine Or.inr ⟨e, ?_⟩
      by_contra hc
      rw [not_le] at hc
      have := (norm_coeff_add x y (N (x + y))).trans_lt (max_lt (h.lt hc) (h'.lt hc))
      rw [(hL (x + y)).1, e] at this
      exact lt_irrefl _ this
  mul_vle_mul_left {x y} h z := by
    by_cases hz : z = 0
    · subst hz; rw [mul_zero, mul_zero]; exact zero_W 0
    by_cases hx : x = 0
    · subst hx; rw [zero_mul]; exact zero_W _
    by_cases hy : y = 0
    · subst hy; exact absurd (W_zero h) hx
    unfold W
    rw [(SN_mul hx hz).1, (SN_mul hx hz).2, (SN_mul hy hz).1, (SN_mul hy hz).2]
    rcases h with h | h
    · exact Or.inl (mul_lt_mul_of_pos_right h (S_pos hz))
    · exact Or.inr ⟨by rw [h.1], by omega⟩
  vle_mul_cancel {x y z} hz h := by
    have hz : z ≠ 0 := by rintro rfl; exact hz (zero_W 0)
    by_cases hx : x = 0
    · subst hx; exact zero_W _
    by_cases hy : y = 0
    · subst hy; rw [zero_mul] at h
      exact absurd (W_zero h) (by
        intro e
        have := S_mul x z
        rw [e, S_zero.1] at this
        exact (mul_pos (S_pos hx) (S_pos hz)).ne this)
    unfold W at h
    rw [(SN_mul hx hz).1, (SN_mul hx hz).2, (SN_mul hy hz).1, (SN_mul hy hz).2] at h
    rcases h with h | h
    · exact Or.inl (lt_of_mul_lt_mul_right h (S_nonneg z))
    · exact Or.inr ⟨mul_right_cancel₀ (S_pos hz).ne' h.1, by omega⟩
  not_vle_one_zero h := by
    have := h.le
    rw [S_zero.1, S_one.1] at this
    norm_num at this
  vle_mul_comm {x y} := by rw [mul_comm]; exact Or.inr ⟨rfl, le_rfl⟩

lemma S_le_one {f : Tate K} (hf : f ∈ unitBall K) : S f ≤ 1 := (hL f).1 ▸ hf _

noncomputable def ptG : Spa (Tate K) (unitBall K) where
  rel := relG
  cont g hg := by
    change ¬ S g ≤ S 0 at hg
    rw [S_zero.1, not_le] at hg
    change ∀ f ∈ {f : Tate K | ¬ S g ≤ S f}, ∃ ε > 0, ∀ h : Tate K,
      (∀ n, ‖PowerSeries.coeff n h.1 - PowerSeries.coeff n f.1‖ < ε) → h ∈ {f : Tate K | ¬ S g ≤ S f}
    intro f hf
    refine ⟨S g, hg, fun h hh hgh => hf ?_⟩
    rw [(near fun n => (hh n).trans_le hgh).1]
    exact hgh
  bound f hf := by
    change S f ≤ S 1
    rw [S_one.1]
    exact S_le_one hf

noncomputable def ptW : Spa (Tate K) (unitBall K) where
  rel := relW
  cont g hg := by
    have hg : 0 < S g := S_pos (by rintro rfl; exact hg (zero_W 0))
    change ∀ f ∈ {f : Tate K | ¬ W g f}, ∃ ε > 0, ∀ h : Tate K,
      (∀ n, ‖PowerSeries.coeff n h.1 - PowerSeries.coeff n f.1‖ < ε) → h ∈ {f : Tate K | ¬ W g f}
    intro f hf
    refine ⟨S g, hg, fun h hh hgh => hf ?_⟩
    have := near fun n => (hh n).trans_le (W.le hgh)
    unfold W
    rw [this.1, this.2]
    exact hgh
  bound f hf := by
    change W f 1
    unfold W
    rw [S_one.1, S_one.2]
    rcases (S_le_one hf).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, Nat.zero_le _⟩

lemma not_closed : ¬ IsClosed {(ptG : Spa (Tate K) (unitBall K))} := by
  intro hc
  have hsp : ∀ U : Set (Spa (Tate K) (unitBall K)), IsOpen U → ptW ∈ U → ptG ∈ U := by
    intro U hU
    induction hU with
    | basic s hs =>
      obtain ⟨f, g, rfl⟩ := hs
      rintro ⟨h1, h2⟩
      refine ⟨W.le h1, fun h => h2 ?_⟩
      have : g = 0 := S_eq_zero (le_antisymm (le_trans h S_zero.1.le) (S_nonneg g))
      subst this
      exact zero_W 0
    | univ => exact fun _ => trivial
    | inter s t _ _ h1 h2 => exact fun h => ⟨h1 h.1, h2 h.2⟩
    | sUnion T _ ih => rintro ⟨t, ht, h⟩; exact ⟨t, ht, ih t ht h⟩
  have hne : (ptW : Spa (Tate K) (unitBall K)) ≠ ptG := by
    intro e
    let X : Tate K := ⟨PowerSeries.X, by
      change Tendsto (fun n => ‖PowerSeries.coeff n (PowerSeries.X : PowerSeries K)‖) atTop (𝓝 0)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 1] with n hn
      rw [PowerSeries.coeff_X, if_neg (by omega), norm_zero]⟩
    have hX : S X = 1 ∧ N X = 1 := by
      refine (hL X).uniq ⟨by simp [X], fun i => ?_, fun i hi => ?_⟩
      · change ‖PowerSeries.coeff i (PowerSeries.X : PowerSeries K)‖ ≤ 1
        rw [PowerSeries.coeff_X]
        split_ifs <;> simp
      · change ‖PowerSeries.coeff i (PowerSeries.X : PowerSeries K)‖ < 1
        rw [PowerSeries.coeff_X, if_neg (by omega)]
        simp
    have h1 : (ptG : Spa (Tate K) (unitBall K)).rel.vle 1 X := by
      change S 1 ≤ S X
      rw [hX.1, S_one.1]
    rw [← e] at h1
    change W 1 X at h1
    unfold W at h1
    rw [hX.1, hX.2, S_one.1, S_one.2] at h1
    rcases h1 with h | h
    · exact lt_irrefl _ h
    · exact absurd h.2 (by norm_num)
  exact hsp _ hc.isOpen_compl hne rfl

noncomputable def ev : Tate K →+* K := (PowerSeries.constantCoeff (R := K)).comp (Tate K).val.toRingHom

lemma ev_apply (f : Tate K) : ev f = PowerSeries.coeff 0 f.1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; rfl

lemma ev_alg (c : K) : ev (algebraMap K (Tate K) c) = c := by
  change PowerSeries.constantCoeff (algebraMap K (PowerSeries K) c) = c
  simp

noncomputable def rel0 : ValuativeRel (Tate K) where
  vle f g := ‖ev f‖ ≤ ‖ev g‖
  vle_total f g := le_total _ _
  vle_trans h h' := le_trans h h'
  vle_add h h' := by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
  mul_vle_mul_left h z := by
    rw [map_mul, map_mul, norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  vle_mul_cancel {x y z} hz h := by
    rw [map_zero, norm_zero, not_le] at hz
    rw [map_mul, map_mul, norm_mul, norm_mul] at h
    exact le_of_mul_le_mul_right h hz
  not_vle_one_zero := by rw [map_zero, map_one, norm_zero, norm_one]; norm_num
  vle_mul_comm {x y} := by rw [mul_comm]

noncomputable def pt0 : Spa (Tate K) (unitBall K) where
  rel := rel0
  cont g hg := by
    change ¬ ‖ev g‖ ≤ ‖ev 0‖ at hg
    rw [map_zero, norm_zero, not_le] at hg
    change ∀ f ∈ {f : Tate K | ¬ ‖ev g‖ ≤ ‖ev f‖}, ∃ ε > 0, ∀ h : Tate K,
      (∀ n, ‖PowerSeries.coeff n h.1 - PowerSeries.coeff n f.1‖ < ε) →
        h ∈ {f : Tate K | ¬ ‖ev g‖ ≤ ‖ev f‖}
    intro f hf
    refine ⟨‖ev g‖, hg, fun h hh hgh => ?_⟩
    have h0 := hh 0
    rw [← ev_apply, ← ev_apply] at h0
    have := IsUltrametricDist.norm_add_le_max (ev h - ev f) (ev f)
    rw [sub_add_cancel] at this
    exact absurd (this.trans_lt (max_lt h0 (not_le.1 hf))) (not_lt.2 hgh)
  bound f hf := by
    change ‖ev f‖ ≤ ‖ev 1‖
    rw [map_one, norm_one, ev_apply]
    exact hf 0

lemma classical0 : ClassicalAt K (pt0 : Spa (Tate K) (unitBall K)) (RingHom.ker (ev (K := K))) := by
  refine ⟨RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, ev_alg c⟩, ?_, fun f => ?_⟩
  · apply Module.Finite.of_surjective (Algebra.linearMap K (Tate K ⧸ RingHom.ker (ev (K := K))))
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨ev a, ?_⟩
    change Ideal.Quotient.mk _ (algebraMap K (Tate K) (ev a)) = _
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, ev_alg, sub_self]
  · change _ ↔ ‖ev f‖ ≤ ‖ev 0‖
    rw [RingHom.mem_ker, map_zero, norm_zero, norm_le_zero_iff]

lemma coeff_alg (c : K) (n : ℕ) :
    PowerSeries.coeff n (algebraMap K (Tate K) c).1 = if n = 0 then c else 0 := by
  change PowerSeries.coeff n (algebraMap K (PowerSeries K) c) = _
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  simp

lemma cont_alg : Continuous (algebraMap K (Tate K)) := by
  rw [continuous_def]
  intro U hU
  rw [Metric.isOpen_iff]
  intro c hc
  obtain ⟨ε, hε, h⟩ := hU _ hc
  refine ⟨ε, hε, fun d hd => h _ fun n => ?_⟩
  rw [coeff_alg, coeff_alg]
  rw [Metric.mem_ball, dist_eq_norm] at hd
  split_ifs
  · exact hd
  · simpa using hε

lemma alg_mem (c : K) (hc : ‖c‖ ≤ 1) : algebraMap K (Tate K) c ∈ unitBall K := by
  intro n
  rw [coeff_alg]
  split_ifs
  · exact hc
  · simp

end tate

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_343828.main := by
  intro K _ _ _
  exact ⟨fun A _ _ _ Ap hc hb => ⟨OMA_Helpers.closed hc hb, OMA_Helpers.uniq hc hb⟩,
    OMA_Helpers.cont_alg, OMA_Helpers.alg_mem, ⟨_, _, OMA_Helpers.classical0⟩,
    ⟨_, OMA_Helpers.not_closed⟩⟩
