import OMAStatements.S_mo_418768

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace OMA.Oscillation

private abbrev E := EuclideanSpace ℝ (Fin 1)

private def coord : E ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toLinearEquiv
  norm_map' x := by
    change ‖WithLp.ofLp x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma pullIntegral (S : Set ℝ) (hS : MeasurableSet S) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in coord ⁻¹' S, f (coord x)) = ∫⁻ t in S, f t :=
  (coord.measurePreserving.restrict_preimage hS).lintegral_comp_emb
    coord.toMeasurableEquiv.measurableEmbedding f

private lemma pullDouble (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (f : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ x in coord ⁻¹' S, ∫⁻ y in coord ⁻¹' T, f (coord x) (coord y)) =
    ∫⁻ x in S, ∫⁻ y in T, f x y := by
  simp_rw [pullIntegral T hT]
  exact pullIntegral S hS (fun x => ∫⁻ y in T, f x y)

private def B : Set ℝ := ball 0 2

private lemma pullBall : coord ⁻¹' B = ball (0 : E) 2 := by
  ext x
  simp only [mem_preimage, B, mem_ball, ← coord.map_zero, coord.dist_map]

private def g (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (z ^ (-(1/2 : ℝ))) + ENNReal.ofReal ((-z) ^ (-(1/2 : ℝ)))

private lemma gFinite : (∫⁻ z in Ioc (-4 : ℝ) 4, g z) < ⊤ := by
  have h : IntervalIntegrable (fun z : ℝ => z ^ (-(1/2 : ℝ))) volume (-4) 4 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' : IntervalIntegrable (fun z : ℝ => (-z) ^ (-(1/2 : ℝ))) volume (-4) 4 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa using h.symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h h'
  unfold g
  rw [lintegral_add_left (by fun_prop)]
  exact ENNReal.add_lt_top.mpr ⟨h.lintegral_lt_top, h'.lintegral_lt_top⟩

private lemma kernelBound {v : ℝ → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v) (x y : ℝ) :
    ENNReal.ofReal (|v x - v y| / dist x y ^ (1 + (1/2 : ℝ))) ≤
      ENNReal.ofReal K * g (y - x) := by
  by_cases he : x = y
  · subst y
    simp
  have hp := dist_pos.mpr he
  have hl := hv.dist_le_mul x y
  rw [Real.dist_eq] at hl
  have hpow : dist x y / dist x y ^ (1 + (1/2 : ℝ)) = dist x y ^ (-(1/2 : ℝ)) := by
    rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_neg (le_of_lt hp)]
    field_simp [hp.ne', (Real.rpow_pos_of_pos hp (1/2 : ℝ)).ne']
  have hg : ENNReal.ofReal (dist x y ^ (-(1/2 : ℝ))) ≤ g (y - x) := by
    unfold g
    rw [dist_comm, Real.dist_eq]
    rcases le_total 0 (y-x) with h | h
    · rw [abs_of_nonneg h]
      exact le_self_add
    · rw [abs_of_nonpos h]
      exact le_add_self
  calc
    _ ≤ ENNReal.ofReal ((↑K * dist x y) / dist x y ^ (1 + (1/2 : ℝ))) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hl (Real.rpow_nonneg hp.le _))
    _ = ENNReal.ofReal K * ENNReal.ofReal (dist x y ^ (-(1/2 : ℝ))) := by
      rw [mul_div_assoc, hpow, ENNReal.ofReal_mul K.coe_nonneg]
    _ ≤ _ := mul_le_mul_right hg _

private lemma finiteSeminorm {v : ℝ → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v) :
    (∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (|v x - v y| / dist x y ^ (1 + (1/2 : ℝ)))) < ⊤ := by
  let G := ENNReal.ofReal (K : ℝ) * ∫⁻ z in Ioc (-4 : ℝ) 4, g z
  have hg : G < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top gFinite
  have hinner (x : ℝ) (hx : x ∈ B) :
      (∫⁻ y in B, ENNReal.ofReal (|v x - v y| / dist x y ^ (1 + (1/2 : ℝ)))) ≤ G := by
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight (-x)).toMeasurableEquiv
    have em : MeasurePreserving e volume volume := measurePreserving_add_right volume (-x)
    have hsub : B ⊆ e ⁻¹' Ioc (-4 : ℝ) 4 := by
      intro y hy
      change -4 < y + -x ∧ y + -x ≤ 4
      simp only [B, mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx hy
      constructor <;> linarith
    calc
      _ ≤ ∫⁻ y in e ⁻¹' Ioc (-4 : ℝ) 4, ENNReal.ofReal (K : ℝ) * g (e y) := by
        apply le_trans (lintegral_mono (kernelBound hv x))
        simpa [e, sub_eq_add_neg] using
          (lintegral_mono_set (f := fun y => ENNReal.ofReal (K : ℝ) * g (e y)) hsub)
      _ = G := by
        rw [(em.restrict_preimage measurableSet_Ioc).lintegral_comp_emb e.measurableEmbedding
          (fun z => ENNReal.ofReal (K : ℝ) * g z)]
        exact lintegral_const_mul _ (by unfold g; fun_prop)
  refine lt_of_le_of_lt (setLIntegral_mono' (by exact measurableSet_ball) hinner) ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top hg measure_ball_lt_top

private def centers (n : ℕ) (a : ℝ) : Set ℝ :=
  range (fun i : Fin n => (i.val : ℝ) + a)

private def tent (n : ℕ) (a z : ℝ) : ℝ :=
  max 0 (1/4 - infDist z (centers n a))

private def v (n : ℕ) (x : ℝ) : ℝ :=
  8 * (tent n (3/4) (n*x) - tent n (1/4) (n*x))

private lemma vLip (n : ℕ) : ∃ K : ℝ≥0, LipschitzWith K (v n) := by
  have ht (a : ℝ) : LipschitzWith 1 (tent n a) := by
    change LipschitzWith 1 (fun z => max 0 (1/4 - infDist z (centers n a)))
    simpa using
      (LipschitzWith.const (0 : ℝ)).max
        ((LipschitzWith.const (1/4 : ℝ)).sub (lipschitz_infDist_pt (centers n a)))
  have hs := (lipschitzWith_smul (8 : ℝ) (β := ℝ)).comp ((ht (3/4)).sub (ht (1/4)))
  refine ⟨(‖(8 : ℝ)‖₊ * (1 + 1)) * ‖(n : ℝ)‖₊, ?_⟩
  change LipschitzWith _ (fun x => 8 * (tent n (3/4) (n*x) - tent n (1/4) (n*x)))
  simpa [Function.comp_def, smul_eq_mul] using
    hs.comp (lipschitzWith_smul (n : ℝ) (β := ℝ))

private def cell (n : ℕ) (a : ℝ) (i : Fin n) : Set ℝ :=
  Ioo (((i.val : ℝ) + a - 1/8) / n) (((i.val : ℝ) + a + 1/8) / n)

private lemma cellMem {n : ℕ} (hn : 0 < n) {a x : ℝ} {i : Fin n} :
    x ∈ cell n a i ↔ dist ((n : ℝ)*x) ((i.val : ℝ)+a) < 1/8 := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [cell, mem_Ioo, div_lt_iff₀ h, lt_div_iff₀ h, Real.dist_eq, abs_lt]
  rw [mul_comm x]
  constructor <;> intro H <;> constructor <;> linarith [H.1, H.2]

private lemma infCent {n : ℕ} (hn : 0 < n) {a z r : ℝ} :
    infDist z (centers n a) < r ↔ ∃ i : Fin n, dist z ((i.val : ℝ)+a) < r := by
  have h : (centers n a).Nonempty := ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
  rw [infDist_lt_iff h]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, ⟨i, rfl⟩, hi⟩

private lemma centersSep {n : ℕ} (i j : Fin n) :
    (1/2 : ℝ) ≤ dist ((i.val : ℝ)+1/4) ((j.val : ℝ)+3/4) := by
  rw [Real.dist_eq]
  by_cases h : i.val ≤ j.val
  · have h' : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
    linarith [neg_abs_le ((i.val : ℝ)+1/4-((j.val : ℝ)+3/4))]
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (show j.val + 1 ≤ i.val by omega)
    linarith [le_abs_self ((i.val : ℝ)+1/4-((j.val : ℝ)+3/4))]

private lemma tentsDisjoint {n : ℕ} (hn : 0 < n) (z : ℝ) :
    tent n (1/4) z = 0 ∨ tent n (3/4) z = 0 := by
  by_contra! h
  have hp (a : ℝ) (ha : tent n a z ≠ 0) : infDist z (centers n a) < 1/4 := by
    unfold tent at ha
    by_contra! hh
    exact ha (max_eq_left (by linarith))
  obtain ⟨i, hi⟩ := (infCent hn).mp (hp _ h.1)
  obtain ⟨j, hj⟩ := (infCent hn).mp (hp _ h.2)
  have ht := dist_triangle ((i.val : ℝ) + 1/4) z ((j.val : ℝ) + 3/4)
  rw [dist_comm ((i.val : ℝ) + 1/4) z] at ht
  linarith [centersSep i j]

private lemma cellInBall {n : ℕ} (a : ℝ) (ha : a ∈ Icc (1/4 : ℝ) (3/4)) (i : Fin n) :
    cell n a i ⊆ B := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n by omega)
  have hi' : (0 : ℝ) ≤ i.val := by positivity
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := hx
  have hl := (div_lt_iff₀ hn).mp hx₁
  have hu := (lt_div_iff₀ hn).mp hx₂
  have h0 : 0 < x := by
    apply (lt_of_mul_lt_mul_right _ hn.le)
    simp only [zero_mul]
    linarith [ha.1]
  have h1 : x < 1 := by
    apply (lt_of_mul_lt_mul_right _ hn.le)
    simp only [one_mul]
    linarith [ha.2]
  simp only [B, mem_ball, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

private lemma levels {n : ℕ} (hn : 0 < n) :
    {x ∈ B | v n x < -1} = ⋃ i, cell n (1/4) i ∧
    {x ∈ B | 1 < v n x} = ⋃ i, cell n (3/4) i := by
  have ht (a x : ℝ) :
      1/8 < tent n a ((n : ℝ)*x) ↔ x ∈ ⋃ i, cell n a i := by
    simp only [tent, lt_max_iff, mem_iUnion]
    norm_num
    have H : (1/8 : ℝ) < 1/4 - infDist ((n : ℝ)*x) (centers n a) ↔
        infDist ((n : ℝ)*x) (centers n a) < 1/8 := by constructor <;> intro h <;> linarith
    rw [H, infCent hn]
    simp_rw [cellMem hn]
  have hneg (x : ℝ) : v n x < -1 ↔ 1/8 < tent n (1/4) ((n : ℝ)*x) := by
    have hp := le_max_left (0:ℝ) (1/4 - infDist ((n : ℝ)*x) (centers n (3/4)))
    change 0 ≤ tent n (3/4) ((n : ℝ)*x) at hp
    unfold v
    rcases tentsDisjoint hn ((n : ℝ)*x) with h | h <;> rw [h] <;> constructor <;>
      intro hh <;> linarith
  have hpos (x : ℝ) : 1 < v n x ↔ 1/8 < tent n (3/4) ((n : ℝ)*x) := by
    have hp := le_max_left (0:ℝ) (1/4 - infDist ((n : ℝ)*x) (centers n (1/4)))
    change 0 ≤ tent n (1/4) ((n : ℝ)*x) at hp
    unfold v
    rcases tentsDisjoint hn ((n : ℝ)*x) with h | h <;> rw [h] <;> constructor <;>
      intro hh <;> linarith
  constructor
  · ext x
    change (x ∈ B ∧ v n x < -1) ↔ _
    rw [hneg, ht]
    exact and_iff_right_of_imp fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact cellInBall _ (by norm_num) i hi
  · ext x
    change (x ∈ B ∧ 1 < v n x) ↔ _
    rw [hpos, ht]
    exact and_iff_right_of_imp fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact cellInBall _ (by norm_num) i hi

private lemma cellVol (n : ℕ) (a : ℝ) (i : Fin n) :
    volume (cell n a i) = ENNReal.ofReal (1 / (4 * (n : ℝ))) := by
  rw [cell, Real.volume_Ioo]
  congr 1
  ring

private lemma cellDisjoint (n : ℕ) (a : ℝ) :
    Pairwise (Function.onFun Disjoint (cell n a)) := by
  have H (i j : Fin n) (hij : i < j) : Disjoint (cell n a i) (cell n a j) := by
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
    have h : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' := (lt_div_iff₀ hn).mp hx.2
    have hy' := (div_lt_iff₀ hn).mp hy.1
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact H i j h
  · exact (H j i h).symm

private lemma unionVol {n : ℕ} (hn : 0 < n) (a : ℝ) :
    volume (⋃ i, cell n a i) = ENNReal.ofReal (1/4 : ℝ) := by
  rw [measure_iUnion (cellDisjoint n a) (fun _ => measurableSet_Ioo)]
  simp_rw [cellVol, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 1
  field_simp

private lemma cellKernel {m : ℕ} (hm : 0 < m) (i : Fin (m^2)) {x y : ℝ}
    (hx : x ∈ cell (m^2) (1/4) i) (hy : y ∈ cell (m^2) (3/4) i) :
    ENNReal.ofReal ((m : ℝ)^3) ≤ ENNReal.ofReal (1 / dist x y ^ (1 + (1/2 : ℝ))) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < ((m^2 : ℕ) : ℝ) := by positivity
  have hx₁ := (div_lt_iff₀ hn).mp hx.1
  have hx₂ := (lt_div_iff₀ hn).mp hx.2
  have hy₁ := (div_lt_iff₀ hn).mp hy.1
  have hy₂ := (lt_div_iff₀ hn).mp hy.2
  have hxy : x < y := by
    apply lt_of_mul_lt_mul_right _ hn.le
    linarith
  have hd : dist x y ≤ (1 / (m : ℝ))^2 := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxy)]
    have H : -(x-y) * ((m^2 : ℕ) : ℝ) ≤ 1 := by linarith
    have H' := (le_div_iff₀ hn).mpr H
    simpa [Nat.cast_pow, div_pow] using H'
  have he : (((1 : ℝ) / m)^2) ^ (1 + (1/2 : ℝ)) = (1 / (m : ℝ))^3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hp := Real.rpow_le_rpow dist_nonneg hd (show 0 ≤ (1 + 1/2 : ℝ) by norm_num)
  rw [he] at hp
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 1 / ((1 / (m : ℝ))^3) := by rw [div_pow]; simp
    _ ≤ _ := one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (dist_pos.mpr hxy.ne) _) hp

private lemma interaction {m : ℕ} (hm : 0 < m) :
    ENNReal.ofReal ((m : ℝ) / 16) ≤
      ∫⁻ x in ⋃ i, cell (m^2) (1/4) i, ∫⁻ y in ⋃ i, cell (m^2) (3/4) i,
        ENNReal.ofReal (1 / dist x y ^ (1 + (1/2 : ℝ))) := by
  let n := m^2
  let A := cell n (1/4)
  let D := cell n (3/4)
  let F := fun x y : ℝ => ENNReal.ofReal (1 / dist x y ^ (1 + (1/2 : ℝ)))
  let w := 1 / (4 * (n : ℝ))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hinner (i : Fin n) (x : ℝ) (hx : x ∈ A i) :
      ENNReal.ofReal ((m : ℝ)^3 * w) ≤ ∫⁻ y in ⋃ j, D j, F x y := by
    calc
      _ = ∫⁻ _ in D i, ENNReal.ofReal ((m : ℝ)^3) := by
        rw [lintegral_const, Measure.restrict_apply_univ, cellVol, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ y in D i, F x y :=
        setLIntegral_mono' measurableSet_Ioo (fun y hy => cellKernel hm i hx hy)
      _ ≤ _ := lintegral_mono_set (subset_iUnion D i)
  have heach (i : Fin n) : ENNReal.ofReal ((m : ℝ)^3 * w * w) ≤
      ∫⁻ x in A i, ∫⁻ y in ⋃ j, D j, F x y := by
    calc
      _ = ∫⁻ _ in A i, ENNReal.ofReal ((m : ℝ)^3 * w) := by
        rw [lintegral_const, Measure.restrict_apply_univ, cellVol, ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo (hinner i)
  change _ ≤ ∫⁻ x in ⋃ i, A i, ∫⁻ y in ⋃ j, D j, F x y
  rw [lintegral_iUnion (s := A) (fun _ => measurableSet_Ioo) (cellDisjoint n (1/4))
    (fun x => ∫⁻ y in ⋃ j, D j, F x y), tsum_fintype]
  calc
    _ = ∑ _i : Fin n, ENNReal.ofReal ((m : ℝ)^3 * w * w) := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul,
        nsmul_eq_mul]
      congr 1
      dsimp [w, n]
      push_cast
      field_simp
      <;> ring
    _ ≤ _ := Finset.sum_le_sum (fun i _ => heach i)

private lemma memWs (n : ℕ) :
    S_mo_418768.InWs1 (ball (0 : E) 2) (1/2) (fun x => v n (coord x)) := by
  obtain ⟨K, hK⟩ := vLip n
  unfold S_mo_418768.InWs1
  rw [← pullBall]
  constructor
  · have h : IntegrableOn (v n) B volume :=
      (hK.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℝ) 2)).mono_set ball_subset_closedBall
    have hp := coord.measurePreserving.restrict_preimage (s := B) measurableSet_ball
    exact (hp.integrable_comp_emb coord.toMeasurableEquiv.measurableEmbedding).mpr h
  · simp only [Nat.cast_one, ← coord.dist_map]
    rw [pullDouble B B measurableSet_ball measurableSet_ball
      (fun x y => ENNReal.ofReal (|v n x - v n y| / dist x y ^ (1 + (1/2 : ℝ))))]
    exact finiteSeminorm hK

end OMA.Oscillation

open OMA.Oscillation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418768.main) := by
  intro H
  obtain ⟨C, hC⟩ := H 1 (by decide) (1/2) (by norm_num) (by norm_num)
    0 2 (by norm_num) (-1) 1 (by norm_num)
  let c := C (1/4) (1/4)
  obtain ⟨m, hm⟩ := exists_nat_gt (16 * max 0 c)
  have hm' : 0 < m := by
    have hh : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    exact_mod_cast hh
  have hn : 0 < m^2 := by positivity
  let A := ⋃ i, cell (m^2) (1/4) i
  let D := ⋃ i, cell (m^2) (3/4) i
  have hA : MeasurableSet A := MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
  have hD : MeasurableSet D := MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
  have h₁ : {x ∈ ball (0 : E) 2 | v (m^2) (coord x) < -1} = coord ⁻¹' A := by
    rw [← pullBall]
    change coord ⁻¹' {x ∈ B | v (m^2) x < -1} = coord ⁻¹' A
    rw [(levels hn).1]
  have h₂ : {x ∈ ball (0 : E) 2 | 1 < v (m^2) (coord x)} = coord ⁻¹' D := by
    rw [← pullBall]
    change coord ⁻¹' {x ∈ B | 1 < v (m^2) x} = coord ⁻¹' D
    rw [(levels hn).2]
  specialize hC (fun x => v (m^2) (coord x)) (memWs _)
  simp only [Nat.cast_one] at hC
  rw [h₁, h₂, coord.measurePreserving.measure_preimage hA.nullMeasurableSet,
    coord.measurePreserving.measure_preimage hD.nullMeasurableSet] at hC
  have hAv : volume A = ENNReal.ofReal (1/4 : ℝ) := unionVol hn _
  have hDv : volume D = ENNReal.ofReal (1/4 : ℝ) := unionVol hn _
  rw [hAv, hDv, ENNReal.toReal_ofReal (by norm_num)] at hC
  simp only [← coord.dist_map] at hC
  rw [pullDouble A D hA hD
    (fun x y => ENNReal.ofReal (1 / dist x y ^ (1 + (1/2 : ℝ))))] at hC
  have h := le_trans (interaction hm') hC
  have hb : ENNReal.ofReal ((m : ℝ) / 16) ≤ ENNReal.ofReal (max 0 c) :=
    h.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 c))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (le_max_left 0 c)] at hr
  linarith
