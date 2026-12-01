import OMAStatements.S_mo_293843

namespace OMA.Mo293843

open OMA.S_mo_293843
open Set Filter Function Metric MeasureTheory
open scoped ENNReal NNReal Topology Cardinal

private def codes (d N : ℕ) : ℕ → Finset ℕ
  | 0 => Finset.range (10 ^ N)
  | k + 1 => ((codes d N k) ×ˢ ((Finset.range 10).erase d)).image
      (fun p => 10 * p.1 + p.2)

private lemma codes_card {d N : ℕ} (hd : d < 10) (k : ℕ) :
    (codes d N k).card ≤ 10 ^ N * 9 ^ k := by
  induction k with
  | zero => simp [codes]
  | succ k ih =>
    rw [codes, pow_succ, ← Nat.mul_assoc]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.mpr hd)]
    simpa using Nat.mul_le_mul_right 9 ih

private lemma decimal_floor_div (x : ℝ) (n : ℕ) :
    ⌊(10 : ℝ) ^ (n + 1) * x⌋₊ / 10 = ⌊(10 : ℝ) ^ n * x⌋₊ := by
  rw [← Nat.floor_div_ofNat, pow_succ]
  congr 1
  ring

private lemma floor_mem_codes {d N : ℕ} {x : ℝ} (hx : x ∈ Ico 0 1)
    (h : ∀ n ≥ N, decimalDigit x n ≠ d) (k : ℕ) :
    ⌊(10 : ℝ) ^ (N + k) * x⌋₊ ∈ codes d N k := by
  induction k with
  | zero =>
    simp only [codes, Nat.add_zero, Finset.mem_range]
    exact (Nat.floor_lt (mul_nonneg (by positivity) hx.1 : 0 ≤ (10 : ℝ) ^ N * x)).2
      (by push_cast; simpa using mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < (10 : ℝ) ^ N))
  | succ k ih =>
    let q := ⌊(10 : ℝ) ^ (N + k + 1) * x⌋₊
    change q ∈ _
    rw [codes, Finset.mem_image]
    refine ⟨(q / 10, q % 10), ?_, Nat.div_add_mod q 10⟩
    rw [Finset.mem_product, Finset.mem_erase, Finset.mem_range]
    exact ⟨(decimal_floor_div x (N + k)).symm ▸ ih, h (N+k) (by omega), Nat.mod_lt _ (by decide)⟩

private def cell (l j : ℕ) : Set ℝ :=
  Icc ((j : ℝ) / 10 ^ l) ((j + 1 : ℝ) / 10 ^ l)

private lemma mem_cell_floor {x : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    x ∈ cell l ⌊(10 : ℝ) ^ l * x⌋₊ := by
  have hp : (0 : ℝ) < 10 ^ l := by positivity
  have hpx : 0 ≤ (10 : ℝ) ^ l * x := by positivity
  exact ⟨(div_le_iff₀ hp).2 (by rw [mul_comm x]; exact Nat.floor_le hpx),
    (le_div_iff₀ hp).2 (by rw [mul_comm x]; exact (Nat.lt_floor_add_one _).le)⟩

private lemma cell_dist {x y : ℝ} {l j : ℕ} (hx : x ∈ cell l j)
    (hy : y ∈ cell l j) : dist x y ≤ 1 / 10 ^ l := by
  have he : (j + 1 : ℝ) / 10 ^ l = (j : ℝ) / 10 ^ l + 1 / 10 ^ l := add_div _ _ _
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩

private def omitted (d N : ℕ) : Set ℝ :=
  Icc 0 1 ∩ ⋂ k : ℕ, ⋃ j : ↥(codes d N k), cell (N + k) j

private lemma omitted_closed (d N : ℕ) : IsClosed (omitted d N) :=
  isClosed_Icc.inter (isClosed_iInter fun _ => isClosed_iUnion_of_finite fun _ => isClosed_Icc)

private lemma mem_omitted {d N : ℕ} {x : ℝ} (hx : x ∈ Ico 0 1)
    (h : ∀ n ≥ N, decimalDigit x n ≠ d) : x ∈ omitted d N := by
  refine ⟨⟨hx.1, hx.2.le⟩, mem_iInter.2 fun k => ?_⟩
  exact mem_iUnion.2 ⟨⟨_, floor_mem_codes hx h k⟩, mem_cell_floor hx.1 _⟩

private lemma not_recurrent_mem_omitted {x : ℝ} (hx : x ∈ Ico 0 1)
    (h : ¬ recurrentDigits x) : ∃ d : Fin 10, ∃ N, x ∈ omitted d N := by
  unfold recurrentDigits at h
  push Not at h
  obtain ⟨d,N,h⟩ := h
  exact ⟨d,N,mem_omitted hx h⟩

private lemma param_mem_grid {x : ℝ} {K : ℕ} (hx : x ∈ Ico 0 (K : ℝ)) (l : ℕ) :
    ∃ j : Fin (K * 10 ^ l), x ∈ cell l j := by
  refine ⟨⟨_, (Nat.floor_lt (mul_nonneg (by positivity) hx.1)).2 ?_⟩,
    mem_cell_floor hx.1 _⟩
  push_cast
  rw [mul_comm (K : ℝ)]
  exact mul_lt_mul_of_pos_left hx.2 (by positivity)

/- At scale 10^(-(N+k)), each omitted-digit coordinate has at most 10^N * 9^k
cells. The volume bound for the image of the product tends to zero when the number
of such coordinates outweighs the dimension of the parameter space. -/
private lemma image_omitted_null {a m K d N : ℕ} (hd : d < 10)
    (hm : (10 : ℝ) ^ a * (9 / 10) ^ m < 1)
    {s : Set ((Fin a → ℝ) × (Fin m → ℝ))}
    (hs : ∀ z ∈ s, (∀ i, z.1 i + K ∈ Ico 0 (((2*K+1 : ℕ) : ℝ))) ∧ (∀ i, z.2 i ∈ omitted d N))
    {f : (Fin a → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {L : ℝ≥0}
    (hf : LipschitzOnWith L f s) : volume (f '' s) = 0 := by
  classical
  have bound (k : ℕ) : volume (f '' s) ≤ ENNReal.ofReal
      (((2*K+1 : ℝ) * 10 ^ (N+k)) ^ a * (10 ^ N * 9 ^ k) ^ m *
        (2 * L / 10 ^ (N+k)) ^ m) := by
    let J := (Fin a → Fin ((2*K+1) * 10 ^ (N+k))) ×
      (Fin m → ↥(codes d N k))
    let S (j : J) : Set ((Fin a → ℝ) × (Fin m → ℝ)) :=
      {z ∈ s | (∀ i, z.1 i + K ∈ cell (N+k) (j.1 i)) ∧
        ∀ i, z.2 i ∈ cell (N+k) (j.2 i)}
    have cover : s ⊆ ⋃ j, S j := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := hs z hz
      choose j₁ hj₁ using fun i => param_mem_grid (h₁ i) (N+k)
      choose j₂ hj₂ using fun i => mem_iUnion.1 (mem_iInter.1 (h₂ i).2 k)
      exact mem_iUnion.2 ⟨(j₁,j₂),hz,hj₁,hj₂⟩
    let center (j : J) : Fin m → ℝ := if h : (S j).Nonempty then f h.some else 0
    have hc (j : J) : f '' S j ⊆ closedBall (center j) ((L : ℝ) / 10 ^ (N+k)) := by
      rintro _ ⟨x,hx,rfl⟩
      have hh : (S j).Nonempty := ⟨x,hx⟩
      simp only [center, dif_pos hh, mem_closedBall]
      have hy := hh.some_mem
      have hdist : dist x hh.some ≤ 1 / 10 ^ (N+k) := by
        rw [Prod.dist_eq, max_le_iff]
        refine ⟨(dist_pi_le_iff (by positivity)).2 fun i => ?_,
          (dist_pi_le_iff (by positivity)).2 fun i => cell_dist (hx.2.2 i) (hy.2.2 i)⟩
        simpa [Real.dist_eq] using cell_dist (hx.2.1 i) (hy.2.1 i)
      calc
        _ ≤ (L : ℝ) * dist x hh.some := hf.dist_le_mul _ hx.1 _ hy.1
        _ ≤ _ := by rw [← mul_one_div]; gcongr
    have hvol (j : J) : volume (closedBall (center j) ((L : ℝ) / 10 ^ (N+k))) =
        ENNReal.ofReal ((2 * L / 10 ^ (N+k)) ^ m) := by
      rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin, mul_div_assoc]
    have hcard : Fintype.card J ≤ (((2*K+1) * 10 ^ (N+k)) ^ a) * (10 ^ N * 9 ^ k) ^ m := by
      simp only [J, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      gcongr
      exact codes_card hd k
    calc
      volume (f '' s) ≤ volume (⋃ j : J, closedBall (center j) ((L : ℝ) / 10 ^ (N+k))) := by
        apply measure_mono
        rintro _ ⟨x,hx,rfl⟩
        obtain ⟨j,hj⟩ := mem_iUnion.1 (cover hx)
        exact mem_iUnion.2 ⟨j,hc j ⟨x,hj,rfl⟩⟩
      _ ≤ ∑ j : J, volume (closedBall (center j) ((L : ℝ) / 10 ^ (N+k))) :=
        measure_iUnion_fintype_le _ _
      _ ≤ _ := by
        simp only [hvol, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hc' := (Nat.cast_le (α := ℝ)).2 hcard
        push_cast at hc'
        gcongr
  have he (k : ℕ) :
      ((2*K+1 : ℝ) * 10 ^ (N+k)) ^ a * (10 ^ N * 9 ^ k) ^ m *
          (2 * L / 10 ^ (N+k)) ^ m =
      (((2*K+1 : ℝ) * 10 ^ N) ^ a * (2 * L) ^ m) *
        ((10 : ℝ) ^ a * (9 / 10) ^ m) ^ k := by
    have hh : ((10 : ℝ) ^ N * 9 ^ k) * (2 * L / 10 ^ (N+k)) =
        (2 * L) * (9 / 10 : ℝ) ^ k := by
      rw [pow_add, div_pow]
      field_simp
    rw [mul_assoc, ← mul_pow, hh]
    simp only [pow_add, mul_pow, ← pow_mul]
    ring
  simp only [he] at bound
  apply le_antisymm _ bot_le
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (10 : ℝ) ^ a * (9 / 10) ^ m) hm
  have ht' := tendsto_const_nhds.mul ht
    (a := (((2*K+1 : ℝ) * 10 ^ N) ^ a * (2 * L) ^ m))
  simpa using ge_of_tendsto (ENNReal.tendsto_ofReal ht')
    (Eventually.of_forall bound)

private abbrev RootDomain (a : ℕ) := ((Fin a → ℝ) × ℝ) × ℝ

private lemma root_chart {a : ℕ} {F : RootDomain a → ℝ}
    (hF : ContDiff ℝ 1 F) {x : RootDomain a} (hx : F x = 0)
    (hreg : deriv (fun t => F (x.1,t)) x.2 ≠ 0) :
    ∃ (r : ℝ) (L : ℝ≥0) (g : (Fin a → ℝ) × ℝ → ℝ), 0 < r ∧
      LipschitzOnWith L g (closedBall x.1 r) ∧
      ∀ y ∈ closedBall x r, F y = 0 → g y.1 = y.2 := by
  let c := deriv (fun t => F (x.1,t)) x.2
  have hd : HasDerivAt (fun t => F (x.1,t)) c x.2 :=
    (((hF.differentiable (by simp)).comp
      (by fun_prop)).differentiableAt).hasDerivAt
  have hD : fderiv ℝ F x ∘L ContinuousLinearMap.inr ℝ _ _ =
      (ContinuousLinearMap.id ℝ ℝ).smulRight c := by
    have H := (hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x.2
      ((hasFDerivAt_const (x := x.2) (c := x.1)).prodMk (hasFDerivAt_id x.2))
    have hmap : (0 : ℝ →L[ℝ] (Fin a → ℝ) × ℝ).prod (ContinuousLinearMap.id ℝ ℝ) =
        ContinuousLinearMap.inr ℝ _ _ := by ext v <;> rfl
    rw [hmap] at H
    exact H.fderiv.symm.trans hd.hasFDerivAt.fderiv
  have hinv : (fderiv ℝ F x ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
    rw [hD]
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
      (M₁ := ℝ) (Units.mk0 c hreg)
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change c * v = v * c
    exact mul_comm _ _
  let g := hF.contDiffAt.implicitFunction one_ne_zero hinv
  have hg := hF.contDiffAt.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  obtain ⟨L, u, hu, hLip⟩ :=
    (hF.contDiffAt.contDiffAt_implicitFunction one_ne_zero hinv).exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.eventually_nhds_iff.1 hg
  let r := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hr₁' : r < r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hr₂' : r < r₂ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)
  refine ⟨r,L,g,hr,hLip.mono ((closedBall_subset_ball hr₁').trans h₁),?_⟩
  intro y hy he
  exact (h₂ ((closedBall_subset_ball hr₂') hy)).mp (he.trans hx.symm)

private lemma closed_null_empty_interior {m : ℕ} {S : Set (Fin m → ℝ)}
    (h : volume S = 0) : interior S = ∅ := by
  by_contra hn
  exact (isOpen_interior.measure_ne_zero volume (nonempty_iff_ne_empty.mpr hn))
    (measure_mono_null interior_subset h)

private abbrev Config (a m : ℕ) := ((Fin a → ℝ) × (Fin m → ℝ)) × (Fin m → ℝ)

/- The implicit function theorem expresses a simple root as a locally Lipschitz function
of the coefficients and the angle. Bounded closed pieces of these charts give compact
null sets of tuples of roots. -/
private lemma regular_root_cover {a m : ℕ} {F : RootDomain a → ℝ}
    (hF : ContDiff ℝ 1 F) (hm : (10 : ℝ) ^ a * (9 / 10) ^ m < 1)
    {d N : ℕ} (hd : d < 10) :
    ∃ C : ℕ → Set (Fin m → ℝ), (∀ n, IsClosed (C n) ∧ interior (C n) = ∅) ∧
      ∀ (p : Fin a → ℝ) (u t : Fin m → ℝ),
        (∀ i, u i ∈ omitted d N ∧ F ((p,u i), t i) = 0 ∧
          deriv (fun v => F ((p,u i),v)) (t i) ≠ 0) → t ∈ ⋃ n, C n := by
  classical
  let S : Set (RootDomain a) := {x | F x = 0 ∧ deriv (fun t => F (x.1,t)) x.2 ≠ 0}
  choose r L g hr hLip hroot using fun x : S => root_chart hF x.2.1 x.2.2
  obtain ⟨B,hBS,hBc,hB⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := S) (f := fun x => if h : x ∈ S then ball x (r ⟨x,h⟩) else ∅)
    (fun x hx => by simpa [hx] using
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr ⟨x,hx⟩)) :
        ball x (r ⟨x,hx⟩) ∈ 𝓝[S] x))
  let _ : Countable B := hBc.to_subtype
  let center (b : B) : S := ⟨b, hBS b.2⟩
  let ev (i : Fin m) (x : Config a m) : RootDomain a := ((x.1.1,x.1.2 i),x.2 i)
  let A (q : Fin m → B) (K : ℕ) : Set (Config a m) :=
    closedBall 0 (K : ℝ) ∩ ⋂ i : Fin m,
      {x | x.1.2 i ∈ omitted d N ∧ F (ev i x) = 0 ∧
        ev i x ∈ closedBall (center (q i)).val (r (center (q i)))}
  let D (q : Fin m → B) (K : ℕ) := Prod.snd '' A q K
  have hcompact (q : Fin m → B) (K : ℕ) : IsCompact (A q K) := by
    have hc (i : Fin m) : Continuous (ev i) := by dsimp [ev]; fun_prop
    apply (isCompact_closedBall (0 : Config a m) (K : ℝ)).of_isClosed_subset _ inter_subset_left
    apply isClosed_closedBall.inter (isClosed_iInter fun i => ?_)
    exact ((omitted_closed d N).preimage (by fun_prop)).inter
      ((isClosed_eq (hF.continuous.comp (hc i)) continuous_const).inter
        (isClosed_closedBall.preimage (hc i)))
  have hnull (q : Fin m → B) (K : ℕ) : volume (D q K) = 0 := by
    let T := Prod.fst '' A q K
    let f (z : (Fin a → ℝ) × (Fin m → ℝ)) (i : Fin m) := g (center (q i)) (z.1,z.2 i)
    have hmem {x : Config a m} (hx : x ∈ A q K) (i : Fin m) :
        (x.1.1,x.1.2 i) ∈ closedBall (center (q i)).val.1 (r (center (q i))) :=
      (mem_closedBall).2 ((le_max_left _ _).trans (mem_closedBall.1 (mem_iInter.1 hx.2 i).2.2))
    have heq {x : Config a m} (hx : x ∈ A q K) : f x.1 = x.2 := by
      funext i
      exact hroot _ _ (mem_iInter.1 hx.2 i).2.2 (mem_iInter.1 hx.2 i).2.1
    have hD : D q K = f '' T := by
      ext t
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.1, ⟨x,hx,rfl⟩, heq hx⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨x,hx,(heq hx).symm⟩
    rw [hD]
    apply image_omitted_null (K := K) hd hm
    · rintro _ ⟨x,hx,rfl⟩
      refine ⟨fun i => ?_, fun i => (mem_iInter.1 hx.2 i).1⟩
      have hball : dist x 0 ≤ (K : ℝ) := hx.1
      have hp : dist x.1.1 0 ≤ (K : ℝ) :=
        (le_max_left _ _).trans ((le_max_left _ _).trans hball)
      have hi := (dist_pi_le_iff (by positivity)).1 hp i
      simp only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le] at hi
      push_cast
      constructor <;> linarith [hi.1,hi.2]
    · let K' : ℝ≥0 := ∑ i : Fin m, L (center (q i))
      refine (lipschitzOnWith_iff_dist_le_mul (K := K')).2 ?_
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      apply (dist_pi_le_iff (by positivity)).2
      intro i
      have hle : L (center (q i)) ≤ K' :=
        Finset.single_le_sum (f := fun j : Fin m => L (center (q j)))
          (fun _ _ => zero_le) (Finset.mem_univ _)
      calc
        _ ≤ (L (center (q i)) : ℝ) * dist (x.1.1,x.1.2 i) (y.1.1,y.1.2 i) :=
          (hLip (center (q i))).dist_le_mul _ (hmem hx i) _ (hmem hy i)
        _ ≤ _ := by
          gcongr
          rw [Prod.dist_eq, Prod.dist_eq]
          exact max_le_max le_rfl (dist_le_pi_dist _ _ i)
  obtain ⟨e,he⟩ := exists_injective_nat ((Fin m → B) × ℕ)
  let C (n : ℕ) : Set (Fin m → ℝ) :=
    if h : ∃ j, e j = n then D h.choose.1 h.choose.2 else ∅
  have hC (j : (Fin m → B) × ℕ) : C (e j) = D j.1 j.2 := by
    have h : ∃ k, e k = e j := ⟨j,rfl⟩
    simp only [C, dif_pos h, he h.choose_spec]
  refine ⟨C, fun n => ?_, ?_⟩
  · by_cases h : ∃ j, e j = n
    · rw [← h.choose_spec,hC]
      exact ⟨((hcompact _ _).image continuous_snd).isClosed,closed_null_empty_interior (hnull _ _)⟩
    · change IsClosed (if h : ∃ j, e j = n then D h.choose.1 h.choose.2 else ∅) ∧
        interior (if h : ∃ j, e j = n then D h.choose.1 h.choose.2 else ∅) = ∅
      rw [dif_neg h]; simp
  · intro p u t h
    have hz (i : Fin m) : ((p,u i),t i) ∈ S := ⟨(h i).2.1,(h i).2.2⟩
    have hb (i : Fin m) : ∃ b : B, ((p,u i),t i) ∈
        ball (center b).val (r (center b)) := by
      obtain ⟨b,hb⟩ := mem_iUnion.1 (hB (hz i))
      obtain ⟨hbc,hb'⟩ := mem_iUnion.1 hb
      exact ⟨⟨b,hbc⟩, by simpa [center,hBS hbc] using hb'⟩
    choose q hq using hb
    obtain ⟨K,hK⟩ := exists_nat_ge (dist (((p,u),t) : Config a m) 0)
    refine mem_iUnion.2 ⟨e (q,K),?_⟩
    rw [hC]
    exact ⟨((p,u),t),⟨hK,mem_iInter.2 fun i =>
      ⟨(h i).1,(h i).2.1,ball_subset_closedBall (hq i)⟩⟩,rfl⟩

private lemma perturb_values {β : Type} [Fintype β] {m : ℕ}
    (i : Fin m → β) (hi : Injective i) (q : β → ℝ) (y : Fin m → ℝ) :
    ∃ q' : β → ℝ, q' ∘ i = y ∧ dist q' q ≤ dist y (q ∘ i) := by
  classical
  let q' : β → ℝ := Function.extend i y q
  have he : q' ∘ i = y := Function.extend_comp hi _ _
  refine ⟨q',he,(dist_pi_le_iff dist_nonneg).2 fun b => ?_⟩
  by_cases hb : b ∈ range i
  · obtain ⟨j,rfl⟩ := hb
    change dist ((q' ∘ i) j) ((q ∘ i) j) ≤ _
    rw [he]
    exact dist_le_pi_dist _ _ _
  · rw [show q' b = q b from Function.extend_apply' _ _ _ hb, dist_self]
    exact dist_nonneg

private abbrev Branch := ℕ → Bool
private def branchPrefix (n : ℕ) (x : Branch) (i : Fin n) : Bool := x i

private lemma finite_prefix_injective {m : ℕ} {x : Fin m → Branch} (hx : Injective x) :
    ∃ n, Injective (branchPrefix n ∘ x) := by
  have h (i j : Fin m) : ∀ᶠ n : ℕ in atTop, branchPrefix n (x i) = branchPrefix n (x j) → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hne := hx.ne hij
      have ⟨k,hk⟩ : ∃ k, x i k ≠ x j k := by
        by_contra! h
        exact hne (funext h)
      refine eventually_atTop.2 ⟨k+1, fun n hn he => ?_⟩
      exact False.elim (hk (congrFun he ⟨k,by omega⟩))
  exact ((eventually_all.2 fun i => eventually_all.2 (h i)).exists).imp
    fun _ h => fun i j he => h i j he

private noncomputable def prefixMap (n : ℕ) (q : (Fin n → Bool) → ℝ) : C(Branch, ℝ) :=
  ⟨q ∘ branchPrefix n, (continuous_of_discreteTopology : Continuous q).comp
    (continuous_pi fun i => continuous_apply (i : ℕ))⟩

private def finiteMaps : Set C(Branch, ℝ) :=
  {f | ∃ n q, f = prefixMap n q}

private lemma finiteMaps_refine {f : C(Branch, ℝ)} (hf : f ∈ finiteMaps) (n : ℕ) :
    ∃ l ≥ n, ∃ q, f = prefixMap l q := by
  obtain ⟨k,q,rfl⟩ := hf
  let l := max k n
  exact ⟨l,le_max_right _ _,fun b => q (fun i => b (Fin.castLE (le_max_left k n) i)),rfl⟩

/- On a fixed finite partition of Cantor space, the values on distinct cylinders can be
perturbed independently. Baire's theorem allows these finite avoidance conditions to
hold at every partition level. -/
private lemma generic_branches {ι : Type} [Countable ι] (m : ι → ℕ)
    (R : (i : ι) → Set (Fin (m i) → ℝ))
    (hR : ∀ i, IsClosed (R i) ∧ interior (R i) = ∅) :
    ∃ f : Branch → ℝ, ∀ i x, Injective x → (f ∘ x) ∉ R i := by
  classical
  let X := ↥(closure finiteMaps)
  let _ : CompleteSpace X := isClosed_closure.completeSpace_coe
  let _ : Nonempty X := ⟨⟨prefixMap 0 (fun _ => 0), subset_closure ⟨0,_,rfl⟩⟩⟩
  let good (i : ι) (n : ℕ) : Set X :=
    {f | ∀ x : Fin (m i) → Branch, Injective (branchPrefix n ∘ x) → ((f : C(Branch, ℝ)) ∘ x) ∉ R i}
  have hgood (i : ι) (n : ℕ) : Dense (interior (good i n)) := by
    rw [Metric.dense_iff]
    intro f ε hε
    obtain ⟨f₀,hf₀,hfε⟩ := Metric.mem_closure_iff.1 f.2 (ε / 2) (half_pos hε)
    obtain ⟨l,hln,q,hq⟩ := finiteMaps_refine hf₀ n
    let B := Fin l → Bool
    let J := {a : Fin (m i) → B // Injective a}
    let V : Set (B → ℝ) := ⋂ j : J, (fun v => v ∘ j.val) ⁻¹' (R i)ᶜ
    have hVopen (j : J) : IsOpen ((fun v : B → ℝ => v ∘ j.val) ⁻¹' (R i)ᶜ) :=
      (hR i).1.isOpen_compl.preimage (Pi.continuous_precomp j.val)
    have hVdense (j : J) : Dense ((fun v : B → ℝ => v ∘ j.val) ⁻¹' (R i)ᶜ) := by
      rw [Metric.dense_iff]
      intro v δ hδ
      obtain ⟨y,hy,hy'⟩ := Metric.dense_iff.1
        (interior_eq_empty_iff_dense_compl.1 (hR i).2) (v ∘ j.val) δ hδ
      obtain ⟨w,hw,hvw⟩ := perturb_values j.val j.2 v y
      exact ⟨w,lt_of_le_of_lt hvw hy,(show w ∘ j.val ∉ R i from hw ▸ hy')⟩
    have hVo : IsOpen V := isOpen_iInter_of_finite hVopen
    have hVd : Dense V := dense_iInter_of_isOpen hVopen hVdense
    obtain ⟨q',hq'ε,hq'⟩ := Metric.dense_iff.1 hVd q (ε/2) (half_pos hε)
    let g : X := ⟨prefixMap l q', subset_closure ⟨l,q',rfl⟩⟩
    refine ⟨g, ?_, ?_⟩
    · change dist (prefixMap l q') f.val < ε
      have hd : dist (prefixMap l q') f₀ < ε / 2 := by
        rw [hq]
        refine ((ContinuousMap.dist_le_iff_of_nonempty).2 fun x => ?_).trans_lt hq'ε
        exact dist_le_pi_dist _ _ (branchPrefix l x)
      linarith [dist_triangle (prefixMap l q') f₀ f.val, dist_comm f.val f₀]
    · rw [mem_interior_iff_mem_nhds]
      obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.1 (hVo.mem_nhds hq')
      refine Metric.mem_nhds_iff.2 ⟨δ,hδ,?_⟩
      intro f' hf' x hx
      have hx' : Injective (branchPrefix l ∘ x) := by
        intro j k he
        apply hx
        funext b
        exact congrFun he (Fin.castLE hln b)
      obtain ⟨v,hv,hd⟩ := perturb_values _ hx' q' ((f' : C(Branch, ℝ)) ∘ x)
      have hd' : dist ((f' : C(Branch, ℝ)) ∘ x) (q' ∘ branchPrefix l ∘ x) ≤ dist f' g :=
        (dist_pi_le_iff dist_nonneg).2 fun j => by
          exact ContinuousMap.dist_apply_le_dist (f := f'.val) (g := g.val) (x j)
      have ht := mem_iInter.1 (hδV (show v ∈ ball q' δ from
        hd.trans_lt (hd'.trans_lt hf'))) ⟨branchPrefix l ∘ x,hx'⟩
      exact hv ▸ (show v ∘ (branchPrefix l ∘ x) ∉ R i from ht)
  have hd : Dense (⋂ p : ι × ℕ, interior (good p.1 p.2)) :=
    dense_iInter_of_isOpen (fun _ => isOpen_interior) fun p => hgood p.1 p.2
  obtain ⟨f,hf⟩ := hd.nonempty
  refine ⟨(f : C(Branch, ℝ)), fun i x hx => ?_⟩
  obtain ⟨n,hn⟩ := finite_prefix_injective hx
  exact (interior_subset (mem_iInter.1 hf (i,n)) : f ∈ good i n) x hn

open Polynomial

private noncomputable def polyFamily (j : ℕ) (z : RootDomain 10) : ℝ :=
  ∑ i : Fin 5, (z.1.1 (Fin.castAdd 5 i) -
      Real.cos (2 * Real.pi * z.1.2) ^ 2 * z.1.1 (Fin.natAdd 5 i)) *
    (i.val.descFactorial j : ℝ) * z.2 ^ (i.val - j)

private lemma polyFamily_smooth (j : ℕ) : ContDiff ℝ 1 (polyFamily j) := by
  unfold polyFamily
  fun_prop

private noncomputable def polyParams (P Q : ℝ[X]) : Fin 10 → ℝ :=
  fun i => Fin.addCases (motive := fun _ => ℝ) (fun i : Fin 5 => P.coeff i)
    (fun i : Fin 5 => Q.coeff i) i

private lemma polyFamily_eval {P Q : ℝ[X]} (hP : P.natDegree ≤ 4) (hQ : Q.natDegree ≤ 4)
    (j : ℕ) (u t : ℝ) :
    polyFamily j ((polyParams P Q,u),t) =
      (derivative^[j] (P - C (Real.cos (2 * Real.pi * u) ^ 2) * Q)).eval t := by
  set k := Real.cos (2 * Real.pi * u) ^ 2
  have he : P - C k * Q =
      ∑ i : Fin 5, C (P.coeff i - k * Q.coeff i) * X ^ (i : ℕ) := by
    conv_lhs =>
      rw [P.as_sum_range_C_mul_X_pow' (n := 5) (by omega),
        Q.as_sum_range_C_mul_X_pow' (n := 5) (by omega), Finset.mul_sum,
        ← Finset.sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => C (P.coeff i - k * Q.coeff i) * X ^ i)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sub, map_mul, sub_mul, mul_assoc]
  rw [he, iterate_derivative_sum, Polynomial.eval_finsetSum]
  simp only [polyFamily, polyParams, Fin.addCases_left, Fin.addCases_right, iterate_derivative_C_mul,
    iterate_derivative_X_pow_eq_C_mul, eval_mul, eval_C, eval_pow, eval_X, k]
  simp only [mul_assoc]

private lemma polynomial_regular_derivative {P : ℝ[X]} (hP : P ≠ 0) {t : ℝ}
    (ht : P.eval t = 0) :
    ∃ j : ℕ, (derivative^[j] P).eval t = 0 ∧
      (derivative^[j+1] P).eval t ≠ 0 := by
  induction n : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    have hD : P.derivative ≠ 0 := by
      intro hzero
      have hC := eq_C_of_derivative_eq_zero hzero
      have he : P.coeff 0 = 0 := by
        rw [hC, eval_C] at ht
        exact ht
      exact hP (by rw [hC, he, map_zero])
    by_cases h : P.derivative.eval t = 0
    · obtain ⟨j,h₁,h₂⟩ := ih _ ((natDegree_derivative_lt (derivative_ne_zero.1 hD)).trans_eq n)
        hD h rfl
      exact ⟨j+1, by simpa [Function.iterate_succ_apply] using h₁,
        by simpa [Function.iterate_succ_apply] using h₂⟩
    · exact ⟨0, ht, h⟩

private def diagonal : Set (Fin 2 → ℝ) := {z | z 0 = z 1}

private lemma diagonal_closed : IsClosed diagonal :=
  isClosed_eq (continuous_apply 0) (continuous_apply 1)

private lemma diagonal_empty_interior : interior diagonal = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro z hz
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  let y := Function.update z 0 (z 0 + ε / 2)
  have hy : y ∈ ball z ε := by
    apply (dist_pi_lt_iff hε).2
    intro i
    fin_cases i <;> simp [y, abs_of_pos hε, hε]
  have he : y 0 = y 1 := hball hy
  have hz' : z 0 = z 1 := (interior_subset hz : z ∈ diagonal)
  simp [y,hz'] at he
  linarith

/- A Cantor set can meet each exceptional set for a fixed rational function in only countably
many points. For a finite tuple of regular roots, the same polynomial coefficients occur in
every equation, while each omitted decimal digit removes choices independently. -/
private lemma universal_parameters :
    ∃ f : Branch → ℝ, Injective f ∧
      ∀ P Q : ℝ[X], P.natDegree ≤ 4 → Q.natDegree ≤ 4 →
        (∀ k : ℝ, P ≠ C k * Q) →
        {b : Branch | ∃ u ∈ Ico (0 : ℝ) 1, ¬ recurrentDigits u ∧
          P.eval (f b) = Real.cos (2 * Real.pi * u) ^ 2 * Q.eval (f b)}.Countable := by
  classical
  have hlim := tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (9 / 10 : ℝ) < 1)) (a := (10 : ℝ)^10)
  have hm' : ∀ᶠ m : ℕ in atTop, (10 : ℝ)^10 * (9 / 10)^m < 1 :=
    (show Tendsto (fun m : ℕ => (10 : ℝ)^10 * (9 / 10)^m) atTop (𝓝 0) by
      simpa using hlim).eventually_lt_const (by norm_num)
  obtain ⟨m,hm⟩ := hm'.exists
  choose D hD hcover using fun (d : Fin 10) (N j : ℕ) =>
    regular_root_cover (polyFamily_smooth j) hm (N := N) d.isLt
  let I := Option (Fin 10 × ℕ × ℕ × ℕ)
  let arity : I → ℕ := fun i => i.elim 2 (fun _ => m)
  let R : (i : I) → Set (Fin (arity i) → ℝ)
    | none => diagonal
    | some (d,N,j,n) => D d N j n
  obtain ⟨f,hf⟩ := generic_branches arity R (fun i => by
    rcases i with _ | ⟨d,N,j,n⟩
    · exact ⟨diagonal_closed, diagonal_empty_interior⟩
    · exact hD d N j n)
  refine ⟨f, ?_, ?_⟩
  · intro x y he
    by_contra hne
    let a : Fin 2 → Branch := ![x,y]
    have ha : Injective a := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [a]
    exact hf none a ha (show f x = f y from he)
  · intro P Q hP hQ hne
    let p := polyParams P Q
    let B (d : Fin 10) (N j : ℕ) : Set Branch :=
      {b | ∃ u ∈ omitted d N, polyFamily j ((p,u),f b) = 0 ∧
        deriv (fun v => polyFamily j ((p,u),v)) (f b) ≠ 0}
    have hB (d : Fin 10) (N j : ℕ) : (B d N j).Countable := by
      by_contra h
      have hi : (B d N j).Infinite := fun hfin => h hfin.countable
      let a : Fin m → Branch := fun i => hi.natEmbedding _ i
      have ha : Injective a := fun i k he =>
        Fin.ext ((hi.natEmbedding _).injective (Subtype.ext he))
      choose u hu using fun i : Fin m => (hi.natEmbedding _ i).2
      obtain ⟨n,hn⟩ := mem_iUnion.1 (hcover d N j p u (f ∘ a) hu)
      exact hf (some (d,N,j,n)) a ha hn
    refine (countable_iUnion fun d => countable_iUnion fun N =>
      countable_iUnion fun j => hB d N j).mono ?_
    rintro b ⟨u,hu,hu',he⟩
    obtain ⟨d,N,hd⟩ := not_recurrent_mem_omitted hu hu'
    let A := P - C (Real.cos (2 * Real.pi * u)^2) * Q
    have hA : A ≠ 0 := sub_ne_zero.mpr (hne _)
    have ht : A.eval (f b) = 0 := by simp [A, he]
    obtain ⟨j,h₁,h₂⟩ := polynomial_regular_derivative hA ht
    have hfun : (fun v => polyFamily j ((p,u),v)) = fun v => (derivative^[j] A).eval v :=
      funext (polyFamily_eval hP hQ j u)
    refine mem_iUnion.2 ⟨d,mem_iUnion.2 ⟨N,mem_iUnion.2 ⟨j,u,hd,?_ ,?_⟩⟩⟩
    · exact (polyFamily_eval hP hQ j u (f b)).trans h₁
    · rw [hfun, ((derivative^[j] A).hasDerivAt (f b)).deriv,
        ← Function.iterate_succ_apply' (f := derivative) (n := j) (x := A)]
      exact h₂

open scoped RealInnerProductSpace

private noncomputable def dotPoly (a b c d : Plane) : ℝ[X] :=
  monomial 0 ⟪a,c⟫ + monomial 1 (⟪a,d⟫ + ⟪b,c⟫) + monomial 2 ⟪b,d⟫

private lemma dotPoly_eval (a b c d : Plane) (t : ℝ) :
    (dotPoly a b c d).eval t = ⟪a + t • b,c + t • d⟫ := by
  simp [dotPoly, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma dotPoly_degree (a b c d : Plane) : (dotPoly a b c d).natDegree ≤ 2 := by
  unfold dotPoly
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ (natDegree_monomial_le _)
  exact (natDegree_add_le _ _).trans
    (max_le (natDegree_monomial_le _ |>.trans (by decide)) (natDegree_monomial_le _ |>.trans (by decide)))

private lemma dotPoly_swap (a b c d : Plane) : dotPoly a b c d = dotPoly c d a b := by
  simp only [dotPoly]
  rw [real_inner_comm c a, real_inner_comm d a, real_inner_comm c b, real_inner_comm d b]
  rw [add_comm ⟪d,a⟫]

private lemma dotPoly_mul_coeff_four (a b c d a' b' c' d' : Plane) :
    (dotPoly a b c d * dotPoly a' b' c' d').coeff 4 = ⟪b,d⟫ * ⟪b',d'⟫ := by
  simp [dotPoly, add_mul, mul_add, monomial_mul_monomial, coeff_monomial]

private noncomputable def vectorNumerator (a b c d : Plane) : ℝ[X] := dotPoly a b c d ^ 2
private noncomputable def vectorDenominator (a b c d : Plane) : ℝ[X] :=
  dotPoly a b a b * dotPoly c d c d

private lemma numerator_degree (a b c d : Plane) : (vectorNumerator a b c d).natDegree ≤ 4 :=
  natDegree_pow_le.trans (by have := dotPoly_degree a b c d; omega)

private lemma denominator_degree (a b c d : Plane) : (vectorDenominator a b c d).natDegree ≤ 4 :=
  natDegree_mul_le.trans (by
    have := dotPoly_degree a b a b
    have := dotPoly_degree c d c d
    omega)

private lemma numerator_eval (a b c d : Plane) (t : ℝ) :
    (vectorNumerator a b c d).eval t = ⟪a + t • b,c + t • d⟫ ^ 2 := by
  simp [vectorNumerator, dotPoly_eval]

private lemma denominator_eval (a b c d : Plane) (t : ℝ) :
    (vectorDenominator a b c d).eval t = ‖a + t • b‖ ^ 2 * ‖c + t • d‖ ^ 2 := by
  simp [vectorDenominator, dotPoly_eval]

private lemma two_moving_nonproportional (a c v : Plane) (hv : v ≠ 0)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : vectorNumerator a (α • v) c (β • v) ≠ vectorDenominator a (α • v) c (β • v)) :
    ∀ k : ℝ, vectorNumerator a (α • v) c (β • v) ≠
      C k * vectorDenominator a (α • v) c (β • v) := by
  intro k he
  have hc := congrArg (fun P : ℝ[X] => P.coeff 4) he
  simp only [vectorNumerator, vectorDenominator, pow_two (dotPoly _ _ _ _), coeff_C_mul,
    dotPoly_mul_coeff_four, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hc
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hm : (α * α * ‖v‖ ^ 2) * (β * β * ‖v‖ ^ 2) ≠ 0 := by positivity
  have hk : k = 1 := by
    apply mul_right_cancel₀ hm
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hc
    calc
      _ = k * ((α ^ 2 * ‖v‖ ^ 2) * (β ^ 2 * ‖v‖ ^ 2)) := by ring
      _ = _ := hc.symm
      _ = _ := by ring
  exact h (by simpa [hk] using he)

private lemma one_moving_nonproportional {a c d : Plane}
    (hinner : ⟪a,d⟫ ≠ 0) (hc : ∀ t : ℝ, c + t • d ≠ 0) :
    ∀ k : ℝ, vectorNumerator a 0 c d ≠ C k * vectorDenominator a 0 c d := by
  intro k he
  let t := -⟪a,c⟫ / ⟪a,d⟫
  have hroot : ⟪a,c+t • d⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right]
    dsimp [t]
    field_simp
    ring
  have hA : a ≠ 0 := fun h => hinner (by simp [h])
  have hpos : 0 < ‖a‖ ^ 2 * ‖c + t • d‖ ^ 2 := by
    have := norm_pos_iff.mpr hA
    have := norm_pos_iff.mpr (hc t)
    positivity
  have ht := congrArg (fun P : ℝ[X] => P.eval t) he
  simp only [numerator_eval, denominator_eval, eval_mul, eval_C, smul_zero, add_zero, hroot,
    zero_pow (by decide : 2 ≠ 0)] at ht
  have hk : k = 0 := (mul_eq_zero.mp ht.symm).resolve_right hpos.ne'
  have hn : dotPoly a 0 c d ≠ 0 := by
    intro hz
    have hz' := congrArg (fun P : ℝ[X] => P.coeff 1) hz
    exact hinner (by simpa [dotPoly, coeff_monomial] using hz')
  exact (pow_ne_zero 2 hn) (by simpa [vectorNumerator, hk] using he)

private lemma plane_inner (a b : Plane) :
    ⟪a,b⟫ = b 0 * a 0 + b 1 * a 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rfl

private lemma exists_direction {S : Set Plane} (hS : Cardinal.mk S < 𝔠)
    {p : Plane} (hp : p ∉ S) :
    ∃ v : Plane, v ≠ 0 ∧ (∀ x ∈ S, ∀ t : ℝ, p + t • v ≠ x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x-y,v⟫ ≠ 0 := by
  classical
  let A := range (fun x : S => (x.val - p) 1 / (x.val - p) 0)
  let B := range (fun z : S × S => -(z.1.val - z.2.val) 0 / (z.1.val - z.2.val) 1)
  have hA : Cardinal.mk A < 𝔠 := Cardinal.mk_range_le.trans_lt hS
  have hB : Cardinal.mk B < 𝔠 := by
    refine Cardinal.mk_range_le.trans_lt ?_
    simpa using Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hS hS
  have hAB : Cardinal.mk (A ∪ B : Set ℝ) < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hA hB)
  have hab : A ∪ B ≠ univ := fun h => hAB.ne (by rw [h, Cardinal.mk_univ, Cardinal.mk_real])
  obtain ⟨s,hs⟩ := Set.nonempty_compl.2 hab
  let v : Plane := WithLp.toLp 2 ![(1 : ℝ),s]
  have hv₀ : v 0 = 1 := rfl
  have hv₁ : v 1 = s := rfl
  refine ⟨v,fun h => by have := congrArg (fun a : Plane => a 0) h; simp [hv₀] at this, ?_, ?_⟩
  · intro x hx t he
    have ht : t ≠ 0 := by
      intro ht
      exact hp (by simpa [← he, ht] using hx)
    have hxp : x - p = t • v := by rw [← he, add_sub_cancel_left]
    have h₀ : (x-p) 0 = t := by simp [hxp, hv₀]
    have h₁ : (x-p) 1 = t * s := by simp [hxp, hv₁]
    apply hs
    left
    refine ⟨⟨x,hx⟩,?_⟩
    change (x-p) 1 / (x-p) 0 = s
    rw [h₁,h₀]
    field_simp
  · intro x hx y hy hxy hzero
    rw [plane_inner, hv₀, hv₁, one_mul] at hzero
    have h₁ : (x-y) 1 ≠ 0 := by
      intro h₁
      have h₀ : (x-y) 0 = 0 := by simpa [h₁] using hzero
      apply hxy
      apply sub_eq_zero.mp
      ext i
      fin_cases i <;> assumption
    apply hs
    right
    refine ⟨(⟨x,hx⟩,⟨y,hy⟩),?_⟩
    change -(x-y) 0 / (x-y) 1 = s
    apply (div_eq_iff h₁).2
    linarith

private def basePoint {S : Set Plane} (p : Plane) : S ⊕ Bool → Plane :=
  Sum.elim Subtype.val (fun _ => p)

private def slope {S : Set Plane} : S ⊕ Bool → ℝ
  | .inl _ => 0
  | .inr false => -1
  | .inr true => 1

private noncomputable def movingPoint {S : Set Plane} (p v : Plane)
    (a : S ⊕ Bool) (t : ℝ) : Plane := basePoint p a + (t * slope a) • v

private lemma movingPoint_sub {S : Set Plane} (p v : Plane) (a b : S ⊕ Bool) (t : ℝ) :
    movingPoint p v a t - movingPoint p v b t =
      basePoint p a - basePoint p b + t • ((slope a - slope b) • v) := by
  simp only [movingPoint, add_sub_add_comm, ← sub_smul, ← mul_sub, smul_smul]

private lemma equal_slopes_old {S : Set Plane} {a b : S ⊕ Bool}
    (hne : a ≠ b) (h : slope a = slope b) :
    ∃ x y : S, a = .inl x ∧ b = .inl y := by
  rcases a with x | (_ | _) <;> rcases b with y | (_ | _)
  all_goals first | exact ⟨x,y,rfl,rfl⟩ | exact (hne rfl).elim | norm_num [slope] at h

private def allOld {S : Set Plane} (a b c : S ⊕ Bool) : Prop :=
  ∃ x y z : S, a = .inl x ∧ b = .inl y ∧ c = .inl z

private noncomputable def fraction {S : Set Plane} (p v : Plane)
    (a b c : S ⊕ Bool) (t : ℝ) : ℝ :=
  EuclideanGeometry.angle (movingPoint p v a t) (movingPoint p v b t)
    (movingPoint p v c t) / (2 * Real.pi)

private def noncollinear {S : Set Plane} (p v : Plane)
    (a b c : S ⊕ Bool) (t : ℝ) : Prop :=
  ¬ Collinear ℝ ({movingPoint p v a t, movingPoint p v b t, movingPoint p v c t} : Set Plane)

private lemma fraction_in_unit {S : Set Plane} (p v : Plane)
    (a b c : S ⊕ Bool) (t : ℝ) : fraction p v a b c t ∈ Ico (0 : ℝ) 1 := by
  unfold fraction
  refine ⟨div_nonneg (EuclideanGeometry.angle_nonneg _ _ _) (by positivity), ?_⟩
  apply (div_lt_iff₀ (by positivity)).2
  have := EuclideanGeometry.angle_le_pi (movingPoint p v a t) (movingPoint p v b t)
    (movingPoint p v c t)
  linarith [Real.pi_pos]

private lemma angle_polynomials {S : Set Plane} {p v : Plane} (hv : v ≠ 0)
    (hline : ∀ x ∈ S, ∀ t : ℝ, p + t • v ≠ x)
    (horth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x-y,v⟫ ≠ 0)
    {a b c : S ⊕ Bool} (hnew : ¬ allOld a b c) {t₀ : ℝ}
    (hnc : noncollinear p v a b c t₀) :
    ∃ P Q : ℝ[X], P.natDegree ≤ 4 ∧ Q.natDegree ≤ 4 ∧
      (∀ k : ℝ, P ≠ C k * Q) ∧
      ∀ t : ℝ, P.eval t = Real.cos (2 * Real.pi * fraction p v a b c t)^2 * Q.eval t := by
  have hab : a ≠ b := by
    rintro rfl
    exact hnc (by simpa using collinear_pair ℝ (movingPoint p v a t₀) (movingPoint p v c t₀))
  have hcb : c ≠ b := by
    rintro rfl
    exact hnc (by simpa using collinear_pair ℝ (movingPoint p v a t₀) (movingPoint p v c t₀))
  let A := basePoint p a - basePoint p b
  let B := basePoint p c - basePoint p b
  let α := slope a - slope b
  let β := slope c - slope b
  let P := vectorNumerator A (α • v) B (β • v)
  let Q := vectorDenominator A (α • v) B (β • v)
  have he (t : ℝ) : P.eval t =
      Real.cos (2 * Real.pi * fraction p v a b c t)^2 * Q.eval t := by
    have hπ : 2 * Real.pi ≠ 0 := by positivity
    have hc : 2 * Real.pi * fraction p v a b c t =
        EuclideanGeometry.angle (movingPoint p v a t) (movingPoint p v b t)
          (movingPoint p v c t) := by
      unfold fraction
      field_simp
    rw [hc]
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm
      (movingPoint p v a t - movingPoint p v b t) (movingPoint p v c t - movingPoint p v b t)
    change Real.cos (EuclideanGeometry.angle (movingPoint p v a t) (movingPoint p v b t)
      (movingPoint p v c t)) * _ = _ at h
    rw [movingPoint_sub, movingPoint_sub] at h
    change _ = ⟪A + t • (α • v),B + t • (β • v)⟫ at h
    simp only [P,Q,numerator_eval,denominator_eval,← h]
    ring
  refine ⟨P,Q,numerator_degree _ _ _ _,denominator_degree _ _ _ _,?_,he⟩
  have hfixed (x y : S) (hxy : x ≠ y) (s : ℝ) (hs : s ≠ 0) :
      ∀ k : ℝ, vectorNumerator (x.val-y.val) 0 (p-y.val) (s • v) ≠
        C k * vectorDenominator (x.val-y.val) 0 (p-y.val) (s • v) := by
    refine one_moving_nonproportional ?_ ?_
    · rw [real_inner_smul_right]
      exact mul_ne_zero hs (horth x x.2 y y.2 (fun h => hxy (Subtype.ext h)))
    · intro t h
      apply hline y y.2 (t*s)
      apply sub_eq_zero.mp
      simpa only [smul_smul, sub_add_eq_add_sub] using h
  by_cases hα : α = 0
  · have hs : slope a = slope b := sub_eq_zero.mp hα
    obtain ⟨x,y,rfl,rfl⟩ := equal_slopes_old hab hs
    cases c with
    | inl z => exact (hnew ⟨x,y,z,rfl,rfl,rfl⟩).elim
    | inr z =>
      have hβ : β ≠ 0 := by cases z <;> norm_num [β,slope]
      simpa only [P,Q,A,B,hα,zero_smul,basePoint,Sum.elim_inl,Sum.elim_inr] using
        hfixed x y (fun h => hab (congrArg Sum.inl h)) β hβ
  · by_cases hβ : β = 0
    · have hs : slope c = slope b := sub_eq_zero.mp hβ
      obtain ⟨x,y,rfl,rfl⟩ := equal_slopes_old hcb hs
      cases a with
      | inl z => exact (hnew ⟨z,y,x,rfl,rfl,rfl⟩).elim
      | inr z =>
        have h₁ := hfixed x y (fun h => hcb (congrArg Sum.inl h)) α hα
        intro k hk
        apply h₁ k
        simp only [P,Q,A,B,hβ,zero_smul,basePoint,Sum.elim_inl,Sum.elim_inr,
          vectorNumerator,vectorDenominator] at hk ⊢
        rw [dotPoly_swap (x.val-y.val) 0 (p-y.val) (α • v), mul_comm
          (dotPoly (x.val-y.val) 0 (x.val-y.val) 0)]
        exact hk
    · apply two_moving_nonproportional _ _ _ hv hα hβ
      intro hPQ
      let x := movingPoint p v a t₀
      let y := movingPoint p v b t₀
      let z := movingPoint p v c t₀
      have hxy : x ≠ y := by
        intro h
        exact hnc (by simpa [x,y,z,← h] using collinear_pair ℝ x z)
      have hzy : z ≠ y := by
        intro h
        exact hnc (by simpa [x,y,z,← h] using collinear_pair ℝ x z)
      have hpos : Q.eval t₀ ≠ 0 := by
        have hval : Q.eval t₀ = ‖x - y‖ ^ 2 * ‖z - y‖ ^ 2 := by
          simp only [Q,denominator_eval,x,y,z,movingPoint_sub]
          rfl
        rw [hval]
        exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))
          (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzy)))
      have hPQ' : P = Q := hPQ
      have hc : Real.cos (2 * Real.pi * fraction p v a b c t₀)^2 = 1 :=
        mul_right_cancel₀ hpos ((he t₀).symm.trans (by rw [hPQ',one_mul]))
      have hπ : 2 * Real.pi ≠ 0 := by positivity
      have hx : 2 * Real.pi * fraction p v a b c t₀ = EuclideanGeometry.angle x y z := by
        unfold fraction
        field_simp
        rfl
      rw [hx] at hc
      have hs := EuclideanGeometry.sin_ne_zero_of_not_collinear hnc
      have ht := Real.sin_sq_add_cos_sq (EuclideanGeometry.angle x y z)
      exact (pow_ne_zero 2 hs) (by linarith)

private def Good (S : Set Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ Collinear ℝ ({a,b,c} : Set Plane) →
    recurrentDigits (EuclideanGeometry.angle a b c / (2 * Real.pi))

private lemma good_mono {S T : Set Plane} (h : S ⊆ T) (hT : Good T) : Good S :=
  fun a ha b hb c hc => hT a (h ha) b (h hb) c (h hc)

open Cardinal

private lemma branch_card : Cardinal.mk Branch = 𝔠 := by
  rw [mk_arrow, lift_id, lift_id, mk_bool, mk_nat]
  rfl

private lemma plane_card : Cardinal.mk Plane = 𝔠 := by
  rw [mk_congr (WithLp.equiv 2 (Fin 2 → ℝ)), mk_arrow, lift_id, lift_id, mk_real,
    mk_fintype, Fintype.card_fin]
  rw [power_natCast, pow_two, continuum_mul_self]

/- A line through the prescribed midpoint supplies the two new endpoints. Each triple
involving a new endpoint excludes only countably many parameters on the Cantor set. -/
private lemma midpoint_extension {S : Set Plane} (hS : Cardinal.mk S < 𝔠) (hgood : Good S)
    (p : Plane) :
    ∃ e : Bool → Plane, Good (S ∪ range e) ∧ midpoint ℝ (e false) (e true) = p := by
  classical
  by_cases hp : p ∈ S
  · refine ⟨fun _ => p, good_mono ?_ hgood, midpoint_self _ _⟩
    rintro a (ha | ⟨_,rfl⟩)
    · exact ha
    · exact hp
  obtain ⟨v,hv,hline,horth⟩ := exists_direction hS hp
  obtain ⟨f,_,hf⟩ := universal_parameters
  let L := S ⊕ Bool
  let bad (q : L × L × L) : Set Branch :=
    {w | ¬ allOld q.1 q.2.1 q.2.2 ∧ noncollinear p v q.1 q.2.1 q.2.2 (f w) ∧
      ¬ recurrentDigits (fraction p v q.1 q.2.1 q.2.2 (f w))}
  have hbad (q : L × L × L) : (bad q).Countable := by
    by_cases h : (bad q).Nonempty
    · obtain ⟨w,hw⟩ := h
      obtain ⟨P,Q,hP,hQ,hne,he⟩ := angle_polynomials hv hline horth hw.1 hw.2.1
      refine (hf P Q hP hQ hne).mono fun u hu => ?_
      exact ⟨_,fraction_in_unit _ _ _ _ _ _,hu.2.2,he (f u)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact countable_empty
  have hL : Cardinal.mk L < 𝔠 := by
    change Cardinal.mk (S ⊕ Bool) < 𝔠
    rw [mk_sum, lift_id, lift_id, mk_bool]
    exact add_lt_of_lt aleph0_le_continuum hS (nat_lt_continuum 2)
  have hJ : Cardinal.mk (L × L × L) < 𝔠 := by
    simp only [mk_prod, lift_id]
    exact mul_lt_of_lt aleph0_le_continuum hL (mul_lt_of_lt aleph0_le_continuum hL hL)
  have hU : Cardinal.mk (⋃ q, bad q) < 𝔠 :=
    (mk_iUnion_le bad).trans_lt (mul_lt_of_lt aleph0_le_continuum hJ
      ((ciSup_le' fun q => le_aleph0_iff_set_countable.2 (hbad q)).trans_lt aleph0_lt_continuum))
  have hproper : (⋃ q, bad q) ≠ Set.univ := fun h =>
    hU.ne (by rw [h,mk_univ,branch_card])
  obtain ⟨w,hw⟩ := Set.nonempty_compl.2 hproper
  let e (b : Bool) : Plane := movingPoint (S := S) p v (.inr b) (f w)
  have hrep {x : Plane} (hx : x ∈ S ∪ range e) :
      ∃ a : S ⊕ Bool, movingPoint p v a (f w) = x := by
    rcases hx with hx | ⟨b,rfl⟩
    · exact ⟨.inl ⟨x,hx⟩, by simp [movingPoint,basePoint,slope]⟩
    · exact ⟨.inr b, rfl⟩
  refine ⟨e, ?_, ?_⟩
  · intro a ha b hb c hc hn
    obtain ⟨a,rfl⟩ := hrep ha
    obtain ⟨b,rfl⟩ := hrep hb
    obtain ⟨c,rfl⟩ := hrep hc
    by_cases h : allOld a b c
    · obtain ⟨x,y,z,rfl,rfl,rfl⟩ := h
      simp only [movingPoint,basePoint,Sum.elim_inl,slope,mul_zero,zero_smul,add_zero] at hn ⊢
      exact hgood x x.2 y y.2 z z.2 hn
    · by_contra hb
      exact hw (mem_iUnion.2 ⟨(a,b,c),h,hn,hb⟩)
  · rw [midpoint_eq_smul_add]
    simp only [e,movingPoint,basePoint,Sum.elim_inr,slope,mul_neg,mul_one,neg_smul,invOf_eq_inv]
    module

private def selected (I : Set Plane) (F : Plane → Bool → Plane) : Set Plane :=
  range fun i : I × Bool => F i.1.val i.2

private lemma good_selected_of_stages {r : Plane → Plane → Prop} [IsWellOrder Plane r]
    (F : Plane → Bool → Plane) (I : Set Plane)
    (h : ∀ i ∈ I, Good (selected {j | r j i} F ∪ range (F i))) :
    Good (selected I F) := by
  intro a ha b hb c hc hn
  obtain ⟨⟨a, a'⟩, rfl⟩ := ha
  obtain ⟨⟨b, b'⟩, rfl⟩ := hb
  obtain ⟨⟨c, c'⟩, rfl⟩ := hc
  let leI (x y : I) := r x.val y.val ∨ x = y
  have htrans {x y z : I} (hxy : leI x y) (hyz : leI y z) : leI x z := by
    rcases hxy with hxy | rfl
    · rcases hyz with hyz | rfl
      · exact Or.inl (_root_.trans hxy hyz)
      · exact Or.inl hxy
    · exact hyz
  have hmax (x y : I) : ∃ z : I, leI x z ∧ leI y z := by
    rcases trichotomous_of r x.val y.val with hxy | hxy | hyx
    · exact ⟨y,Or.inl hxy,Or.inr rfl⟩
    · exact ⟨y,Or.inr (Subtype.ext hxy),Or.inr rfl⟩
    · exact ⟨x,Or.inr rfl,Or.inl hyx⟩
  obtain ⟨d,had,hbd⟩ := hmax a b
  obtain ⟨i,hdi,hci⟩ := hmax d c
  have hmem {j : I} (hj : leI j i) (s : Bool) :
      F j.val s ∈ selected {k | r k i.val} F ∪ range (F i.val) := by
    rcases hj with hj | rfl
    · exact Or.inl ⟨(⟨j.val,hj⟩,s),rfl⟩
    · exact Or.inr ⟨s,rfl⟩
  exact h i i.2 _ (hmem (htrans had hdi) a') _ (hmem (htrans hbd hdi) b') _ (hmem hci c') hn

/- In an initial well-order, each proper initial segment has smaller cardinality.
Any three selected endpoints occur together by the latest of their three stages. -/
private lemma construct_set : ∃ S : Set Plane, Good S ∧
    ∀ p : Plane, ∃ a ∈ S, ∃ b ∈ S, p = midpoint ℝ a b := by
  classical
  obtain ⟨r, hr, htype⟩ := exists_ord_eq Plane
  let _ : IsWellOrder Plane r := hr
  let chooseEndpoints (p : Plane) (S : Set Plane) : Bool → Plane :=
    if h : ∃ e : Bool → Plane, Good (S ∪ range e) ∧ midpoint ℝ (e false) (e true) = p
    then h.choose else fun _ => p
  let step (p : Plane) (prev : ∀ q, r q p → Bool → Plane) : Bool → Plane :=
    chooseEndpoints p (range fun i : {q // r q p} × Bool => prev i.1.val i.1.2 i.2)
  let wf : WellFounded r := IsWellFounded.wf
  let F : Plane → Bool → Plane := wf.fix step
  let past (p : Plane) := selected {q | r q p} F
  have hF (p : Plane) : F p = chooseEndpoints p (past p) := WellFounded.fix_eq wf step p
  have hstage : ∀ p, Good (past p ∪ range (F p)) ∧ midpoint ℝ (F p false) (F p true) = p := by
    intro p
    induction p using wf.induction with
    | h p ih =>
      have hpast : Good (past p) :=
        good_selected_of_stages F {q | r q p} (fun q hq => (ih q hq).1)
      have hpre : Cardinal.mk {q // r q p} < 𝔠 := by
        rw [← Ordinal.card_typein, ← plane_card]
        exact card_typein_lt p htype
      have hcard : Cardinal.mk (past p) < 𝔠 := by
        refine mk_range_le.trans_lt ?_
        simp only [mk_prod,lift_id,mk_bool]
        exact mul_lt_of_lt aleph0_le_continuum hpre (nat_lt_continuum 2)
      have hex := midpoint_extension hcard hpast p
      rw [hF p]
      simpa only [chooseEndpoints, dif_pos hex] using hex.choose_spec
  refine ⟨selected Set.univ F,good_selected_of_stages F Set.univ (fun i _ => (hstage i).1),?_⟩
  intro p
  exact ⟨F p false,⟨(⟨p,mem_univ p⟩,false),rfl⟩,F p true,⟨(⟨p,mem_univ p⟩,true),rfl⟩,
    (hstage p).2.symm⟩

end OMA.Mo293843

theorem OMA.solution : type_of% @OMA.S_mo_293843.main := by
  obtain ⟨S,hS,hmid⟩ := OMA.Mo293843.construct_set
  exact ⟨S,hS,fun p => Or.inr (hmid p)⟩
