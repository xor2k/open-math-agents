import OMAStatements.S_mo_456388
open OMA.S_mo_456388
open Filter
open scoped Topology

namespace OMA.Mo456388
open ContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A]

lemma norm_add_cut (b c e : A) (he : star e = e) (hen : ‖e‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ t) (ht : 0 ≤ t) (hbe : ‖b - e * b‖ ≤ t) :
    ‖b + (c - e * c)‖ ≤ 1 + 3 * t ^ 2 := by
  let d := c - e * c
  have hd : ‖d‖ ≤ 2 * t := by
    calc
      ‖d‖ ≤ ‖c‖ + ‖e * c‖ := norm_sub_le _ _
      _ ≤ ‖c‖ + ‖e‖ * ‖c‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ 2 * t := by nlinarith [norm_nonneg c, mul_nonneg (sub_nonneg.mpr hen) (norm_nonneg c)]
  have hcross : ‖star b * d‖ ≤ t * t := by
    have h : star b * d = star (b - e * b) * c := by
      simp only [d, mul_sub, star_sub, star_mul, he, sub_mul, mul_assoc]
    rw [h]
    exact (norm_mul_le _ _).trans (by rw [norm_star]; gcongr)
  have hc' : ‖star d * b‖ ≤ t * t := by
    rw [← norm_star (star d * b), star_mul, star_star]
    exact hcross
  have hsq : ‖b + d‖ ^ 2 ≤ 1 + 6 * t ^ 2 := by
    calc
      ‖b + d‖ ^ 2 = ‖star (b + d) * (b + d)‖ := by rw [CStarRing.norm_star_mul_self, pow_two]
      _ = ‖(star b * b + star b * d) + (star d * b + star d * d)‖ := by rw [star_add, add_mul, mul_add, mul_add]
      _ ≤ (‖star b * b‖ + ‖star b * d‖) + (‖star d * b‖ + ‖star d * d‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ _ := by
        rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self]
        nlinarith [sq_nonneg t, norm_nonneg b, norm_nonneg d,
          mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1 + ‖b‖ by positivity),
          mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 2 * t + ‖d‖ by positivity)]
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖b + d‖ + (1 + 3 * t ^ 2) by positivity)]

lemma phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst z
    exact ⟨1, by simp, by simp⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

lemma cut_small (S : Submodule ℂ A) (f : StrongDual ℂ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : A, b ∈ S ∧ ∃ t : ℝ, 0 < t ∧
      ∀ e : A, star e = e → ‖e‖ ≤ 1 → ‖b - e * b‖ ≤ t →
        (∀ a ∈ S, e * a ∈ S) → ∀ a ∈ S, ‖f (a - e * a)‖ ≤ ε * ‖a‖ := by
  let F : StrongDual ℂ S := f.comp S.subtypeL
  let M := ‖F‖
  let t := ε / (12 * (M + ε + 1))
  have hM : 0 ≤ M := norm_nonneg F
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 3 * M * t ≤ ε / 4 := by
    dsimp [t]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 12 * (M + ε + 1) by positivity)]
    nlinarith
  obtain ⟨v, hv, hfv⟩ : ∃ v : S, ‖v‖ ≤ 1 ∧ M - t * ε / 4 < ‖F v‖ := by
    by_contra! H
    have hp : 0 ≤ M - t * ε / 4 := by simpa using H 0 (by simp)
    have h := F.opNorm_le_of_unit_norm hp (fun v hv => H v hv.le)
    change M ≤ _ at h
    linarith [mul_pos ht hε]
  obtain ⟨u, hu, huz⟩ := phase (F v)
  let b : S := u • v
  have hb : ‖(b : A)‖ ≤ 1 := by change ‖u • v‖ ≤ 1; simpa [norm_smul, hu] using hv
  have hbval : f (b : A) = (‖F v‖ : ℂ) := by change F (u • v) = _; simpa using huz
  refine ⟨b, b.property, t, ht, ?_⟩
  intro e he hen hbe heS
  let G : StrongDual ℂ S := (f.comp (ContinuousLinearMap.id ℂ A - mul ℂ A e)).comp S.subtypeL
  have hG : ‖G‖ ≤ ε := by
    apply G.opNorm_le_of_unit_norm hε.le
    intro a ha
    obtain ⟨w, hw, hwz⟩ := phase (G a)
    let c : S := ((t : ℂ) * w) • a
    have hc : ‖(c : A)‖ ≤ t := by
      change ‖((t : ℂ) * w) • a‖ ≤ t
      simp [norm_smul, hw, ha, Real.norm_of_nonneg ht.le]
    have hcs : (c : A) - e * (c : A) ∈ S := S.sub_mem c.property (heS _ c.property)
    let q : S := b + ⟨_, hcs⟩
    have hq : ‖q‖ ≤ 1 + 3 * t ^ 2 := norm_add_cut _ _ _ he hen hb hc ht.le hbe
    have hqv : F q = (‖F v‖ : ℂ) + (t : ℂ) * (‖G a‖ : ℂ) := by
      change f ((b : A) + ((c : A) - e * (c : A))) = _
      rw [map_add, hbval]
      change _ + G c = _
      rw [show G c = ((t : ℂ) * w) * G a by simp [c], mul_assoc, hwz]
    have hBound := (F.le_opNorm q).trans (mul_le_mul_of_nonneg_left hq hM)
    rw [hqv, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hBound
    change ‖F v‖ + t * ‖G a‖ ≤ M * (1 + 3 * t ^ 2) at hBound
    apply (le_of_mul_le_mul_left ?_ ht)
    nlinarith [mul_le_mul_of_nonneg_right ht' ht.le, mul_pos ht hε]
  intro a ha
  exact (G.le_opNorm ⟨a, ha⟩).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))

lemma make_cuts (y : ℕ → StrongDual ℂ A) (Z : ℕ → A → A)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ e : ℕ → A, (∀ n, star (e n) = e n) ∧ (∀ n, ‖e n‖ ≤ 1) ∧
      (∀ n a, ‖y n (a - e n * a)‖ ≤ δ n * ‖a‖) ∧
      ∀ i j, i < j →
        ‖e i - e j * e i‖ < δ j ∧ ‖Z i (e i) - e j * Z i (e i)‖ < δ j := by
  classical
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let l := CStarAlgebra.approximateUnit A
  have hl := CStarAlgebra.increasingApproximateUnit A
  let : NeBot l := hl.neBot
  have hlim (b : A) : Tendsto (fun e : A => ‖b - e * b‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b)).sub (hl.tendsto_mul_right b)).norm
  have H (n : ℕ) (s : Finset A) : ∃ e : A, star e = e ∧ ‖e‖ ≤ 1 ∧
      (∀ a, ‖y n (a - e * a)‖ ≤ δ n * ‖a‖) ∧
      ∀ b ∈ s, ‖b - e * b‖ < δ n := by
    obtain ⟨b, _, t, ht, hb⟩ := cut_small (⊤ : Submodule ℂ A) (y n) (hδ n)
    have h₁ : ∀ᶠ e in l, ‖b - e * b‖ < t := (hlim b).eventually_lt_const ht
    have h₂ : ∀ᶠ e in l, ∀ b ∈ s, ‖b - e * b‖ < δ n := by
      exact (Filter.eventually_all_finset s).2 (fun b _ => (hlim b).eventually_lt_const (hδ n))
    obtain ⟨e, hs, hn, hbt, hst⟩ := (hl.eventually_star_eq.and
      (hl.eventually_norm.and (h₁.and h₂))).exists
    exact ⟨e, hs, hn, fun a => hb e hs hn hbt.le (by simp) a (by simp), hst⟩
  choose c hc using H
  let s : ℕ → Finset A := Nat.rec ∅ (fun n v => insert (c n v) (insert (Z n (c n v)) v))
  let e (n : ℕ) := c n (s n)
  have hstep (n : ℕ) : s (n + 1) = insert (e n) (insert (Z n (e n)) (s n)) := rfl
  have hm : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  refine ⟨e, fun n => (hc n (s n)).1, fun n => (hc n (s n)).2.1,
    fun n => (hc n (s n)).2.2.1, ?_⟩
  intro i j hij
  have hsub := hm (Nat.succ_le_of_lt hij)
  exact ⟨(hc j (s j)).2.2.2 _ (hsub (by rw [hstep]; simp)),
    (hc j (s j)).2.2.2 _ (hsub (by rw [hstep]; simp))⟩

lemma cut_tendsto {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {e : ℕ → A} {a : A}
    (h : ∀ᶠ n in atTop, ‖a - e n * a‖ ≤ δ n) :
    Tendsto (fun n => e n * a) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hδ.eventually_lt_const hε] with n hn hn'
  rw [dist_comm, dist_eq_norm]
  exact hn.trans_lt hn'

lemma weak_of_cuts (e z : ℕ → A) (he : ∀ n, star (e n) = e n) (hen : ∀ n, ‖e n‖ ≤ 1)
    (he' : ∀ i, Tendsto (fun n => e n * e i) atTop (𝓝 (e i)))
    (hz' : ∀ i, Tendsto (fun n => e n * z i) atTop (𝓝 (z i)))
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ n, ‖z n‖ ≤ C)
    (hw : ∀ i (f : StrongDual ℂ A), Tendsto (fun n => f (e i * z n)) atTop (𝓝 0)) :
    WeaklyNull z := by
  let S : Submodule ℂ A :=
    { carrier := {a | Tendsto (fun n => e n * a) atTop (𝓝 a)}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simpa [mul_add] using Tendsto.add ha hb
      smul_mem' := by
        intro c a ha
        simpa [mul_smul_comm] using Tendsto.const_smul ha c }
  have hclosed (i : ℕ) (a : A) : e i * a ∈ S := by
    change Tendsto (fun n => e n * (e i * a)) atTop (𝓝 (e i * a))
    simpa only [mul_assoc] using (he' i).mul (tendsto_const_nhds (x := a))
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hη : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨b, hb, t, ht, hbt⟩ := cut_small S f hη
  have hb' : Tendsto (fun n => e n * b) atTop (𝓝 b) := hb
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp hb' t ht).exists
  have hi' : ‖b - e i * b‖ ≤ t := by
    rw [← dist_eq_norm, dist_comm]
    exact hi.le
  filter_upwards [(Metric.tendsto_nhds.mp (hw i f)) (ε / 2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have hh := hbt (e i) (he i) (hen i) hi' (fun a _ => hclosed i a) (z n) (hz' n)
  calc
    ‖f (z n)‖ = ‖f (z n - e i * z n) + f (e i * z n)‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by
      have hh' := mul_le_mul_of_nonneg_left (hz n) hη.le
      have hbnd : (ε / (2 * (C + 1))) * C ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 2 * (C + 1) by positivity)]
        nlinarith
      linarith

lemma small_error {r : ℕ → ℂ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ‖r n‖ ≤ d n) : Tendsto r atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h, hd.eventually_lt_const hε] with n hn hn'
  simpa only [dist_zero_right] using hn.trans_lt hn'

lemma mul_bound (a : A) : ‖mul ℂ A a‖ ≤ ‖a‖ :=
  (mul ℂ A a).opNorm_le_bound (norm_nonneg _) (norm_mul_le a)

end OMA.Mo456388

open OMA.Mo456388 ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_456388.main := by
  classical
  intro A _ hDP y x hy hx hw
  have H (n : ℕ) (a : A) : ∃ c : A, ∀ f : StrongDual ℂ A,
      x n (f.comp (mul ℂ A a)) = f c := by
    obtain ⟨b, c, hc⟩ := hx n a
    exact ⟨c, fun f => (hc f).2⟩
  choose Z hZ using H
  obtain ⟨C, hC⟩ := banach_steinhaus (g := x) (by
    intro f
    obtain ⟨C, hC⟩ := (hw f).norm.isBoundedUnder_le.bddAbove_range
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩)
  have hC₀ : 0 ≤ C := (norm_nonneg (x 0)).trans (hC 0)
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨e, he, hen, hycut, hcut⟩ := make_cuts y Z δ (by intro n; dsimp [δ]; positivity)
  let z (n : ℕ) := Z n (e n)
  have hz (n : ℕ) : ‖z n‖ ≤ C := by
    apply NormedSpace.norm_le_dual_bound ℂ _ hC₀
    intro f
    rw [← hZ n (e n) f]
    calc
      _ ≤ ‖x n‖ * ‖f.comp (mul ℂ A (e n))‖ := (x n).le_opNorm _
      _ ≤ C * ‖f‖ := by
        have h := (f.opNorm_comp_le (mul ℂ A (e n))).trans
          (mul_le_of_le_one_right (norm_nonneg f) ((mul_bound _).trans (hen n)))
        exact mul_le_mul (hC n) h (norm_nonneg _) hC₀
  have hlarge (i : ℕ) : ∀ᶠ n in atTop, i < n :=
    (eventually_ge_atTop (i+1)).mono fun n hn => hn
  have hzw : WeaklyNull z := by
    refine weak_of_cuts e z he hen ?_ ?_ hC₀ hz ?_
    · intro i
      exact cut_tendsto hδ ((hlarge i).mono fun n hn => (hcut i n hn).1.le)
    · intro i
      exact cut_tendsto hδ ((hlarge i).mono fun n hn => (hcut i n hn).2.le)
    · intro i f
      have hval (n : ℕ) : f (e i * z n) =
          x n (f.comp (mul ℂ A (e i))) +
          x n (f.comp (mul ℂ A (e i * e n - e i))) := by
        rw [← map_add]
        change (f.comp (mul ℂ A (e i))) (Z n (e n)) = _
        rw [← hZ]
        congr 1
        ext a
        simp [mul_assoc]
      have herror : Tendsto (fun n => x n (f.comp (mul ℂ A (e i * e n - e i)))) atTop (𝓝 0) := by
        apply small_error (d := fun n => (C * ‖f‖) * δ n)
        · simpa using hδ.const_mul (C * ‖f‖)
        · filter_upwards [hlarge i] with n hn
          have hdiff : ‖e i * e n - e i‖ ≤ δ n := by
            rw [← norm_star, star_sub, star_mul, he i, he n, norm_sub_rev]
            exact (hcut i n hn).1.le
          calc
            _ ≤ ‖x n‖ * ‖f.comp (mul ℂ A (e i * e n - e i))‖ := (x n).le_opNorm _
            _ ≤ C * ‖f‖ * δ n := by
              rw [mul_assoc]
              exact mul_le_mul (hC n) ((f.opNorm_comp_le _).trans
                (mul_le_mul_of_nonneg_left ((mul_bound _).trans hdiff) (norm_nonneg _)))
                (norm_nonneg _) hC₀
      simpa only [hval, add_zero] using (hw (f.comp (mul ℂ A (e i)))).add herror
  let J := NormedSpace.inclusionInDoubleDual ℂ A
  have hJ : WeaklyNull (fun n => J (z n)) := fun f => hzw (f.comp J)
  have hpair : Tendsto (fun n => y n (z n)) atTop (𝓝 0) := hDP y _ hy hJ
  let r (n : ℕ) : StrongDual ℂ A := y n - (y n).comp (mul ℂ A (e n))
  have hr (n : ℕ) : ‖r n‖ ≤ δ n := by
    refine (r n).opNorm_le_bound (by dsimp [δ]; positivity) fun a => ?_
    simpa [r] using hycut n a
  have herror : Tendsto (fun n => x n (r n)) atTop (𝓝 0) := by
    apply small_error (d := fun n => C * δ n)
    · simpa using hδ.const_mul C
    · exact Eventually.of_forall fun n => ((x n).le_opNorm _).trans
        (mul_le_mul (hC n) (hr n) (norm_nonneg _) hC₀)
  have hval (n : ℕ) : x n (y n) = y n (z n) + x n (r n) := by
    rw [← hZ n (e n) (y n), ← map_add]
    congr 1
    dsimp [r]
    abel
  simpa only [hval, add_zero] using hpair.add herror
