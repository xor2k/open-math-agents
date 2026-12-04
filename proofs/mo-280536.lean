import OMAStatements.S_mo_280536
open OMA.S_mo_280536
open Set Polynomial

private lemma zero_between (f : ℝ → ℝ) {x y : ℝ} (hxy : x < y)
    (hf : ContinuousOn f (Icc x y)) (hs : f x * f y < 0) :
    ∃ z ∈ Ioo x y, f z = 0 := by
  have hz : (0 : ℝ) ∈ f '' Icc x y := by
    rcases mul_neg_iff.mp hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact intermediate_value_Icc' hxy.le hf ⟨hy.le, hx.le⟩
    · exact intermediate_value_Icc hxy.le hf ⟨hx.le, hy.le⟩
  obtain ⟨z, hz, hz0⟩ := hz
  have hx : x ≠ z := by
    rintro rfl
    simp [hz0] at hs
  have hy : z ≠ y := by
    rintro rfl
    simp [hz0] at hs
  exact ⟨z, ⟨lt_of_le_of_ne hz.1 hx, lt_of_le_of_ne hz.2 hy⟩, hz0⟩

private lemma polynomial_block (d m : ℕ) (E : ℝ) (hE : 0 < E) :
    ∃ (D : ℕ) (η : ℝ) (p : Polynomial ℝ),
      d < D ∧ 0 < η ∧
      (∀ j ∈ p.support, d < j ∧ j ≤ D) ∧
      (∑ j ∈ p.support, |p.coeff j|) ≤ E ∧
      ∀ r : ℝ → ℝ, ContinuousOn r (Ioo 0 1) →
        (∀ t ∈ Ioo 0 1, |r t| ≤ η) →
        (m : ℕ∞) ≤ {t ∈ Ioo (0 : ℝ) 1 | p.eval t + r t = 0}.encard := by
  classical
  let L : ℝ := (m : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let x (i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) / L
  let y (i : ℕ) : ℝ := ((i : ℝ) + 1) / L
  have hxpos (i : ℕ) : 0 < x i := by dsimp [x]; positivity
  have hxunit {i : ℕ} (hi : i ≤ m) : x i ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hxpos i, (div_lt_iff₀ hL).2 ?_⟩
    have hc : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
    dsimp [L]
    linarith
  have hxmono : StrictMono x := by
    intro i j hij
    apply div_lt_div_of_pos_right _ hL
    have hc : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  have hxy {i j : ℕ} (h : i ≤ j) : x i < y j := by
    have hc : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
    exact div_lt_div_of_pos_right (by linarith) hL
  have hyx {i j : ℕ} (h : j < i) : y j < x i := by
    have hc : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
    exact div_lt_div_of_pos_right (by linarith) hL
  let q : Polynomial ℝ :=
    (∏ j ∈ Finset.range m, (X - C (y j))) * X ^ (d + 1)
  let N : ℝ := ∑ j ∈ q.support, |q.coeff j|
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let c : ℝ := E / (N + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  let p : Polynomial ℝ := C c * q
  have heval (t : ℝ) :
      p.eval t = c * ((∏ j ∈ Finset.range m, (t - y j)) * t ^ (d + 1)) := by
    simp [p, q, Polynomial.eval_prod]
  have hnonzero (i : ℕ) : p.eval (x i) ≠ 0 := by
    rw [heval]
    refine mul_ne_zero hc.ne' (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
      (pow_ne_zero _ (hxpos i).ne'))
    intro j _
    apply sub_ne_zero.mpr
    by_cases hij : i ≤ j
    · exact (hxy hij).ne
    · exact (hyx (Nat.lt_of_not_ge hij)).ne'
  obtain ⟨i₀, hi₀, hmin⟩ :=
    Finset.exists_min_image (Finset.range (m + 1)) (fun i => |p.eval (x i)|)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  have hmargin {i : ℕ} (hi : i ≤ m) :
      |p.eval (x i₀)| / 2 < |p.eval (x i)| := by
    have h := hmin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hpos := abs_pos.mpr (hnonzero i₀)
    change |p.eval (x i₀)| ≤ |p.eval (x i)| at h
    linarith
  let η : ℝ := |p.eval (x i₀)| / 2
  have hη : 0 < η := div_pos (abs_pos.mpr (hnonzero i₀)) (by norm_num)
  refine ⟨max (d + 1) p.natDegree, η, p, by omega, hη, ?_, ?_, ?_⟩
  · intro j hj
    have hj' := Polynomial.mem_support_iff.mp hj
    refine ⟨?_, (Polynomial.le_natDegree_of_ne_zero hj').trans (le_max_right _ _)⟩
    by_contra! h
    apply hj'
    change (C c * q).coeff j = 0
    rw [Polynomial.coeff_C_mul]
    change c * ((∏ i ∈ Finset.range m, (X - C (y i))) * X ^ (d + 1)).coeff j = 0
    rw [Polynomial.coeff_mul_X_pow', if_neg (by omega), mul_zero]
  · have hs : p.support ⊆ q.support := by
      intro j hj
      rw [Polynomial.mem_support_iff] at hj ⊢
      intro hz
      apply hj
      change (C c * q).coeff j = 0
      rw [Polynomial.coeff_C_mul, hz, mul_zero]
    calc
      (∑ j ∈ p.support, |p.coeff j|) = ∑ j ∈ p.support, c * |q.coeff j| := by
        apply Finset.sum_congr rfl
        intro j _
        change |(C c * q).coeff j| = _
        rw [Polynomial.coeff_C_mul, abs_mul, abs_of_pos hc]
      _ ≤ ∑ j ∈ q.support, c * |q.coeff j| :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
          mul_nonneg hc.le (abs_nonneg _))
      _ = c * N := (Finset.mul_sum _ _ _).symm
      _ ≤ E := by
        have hprod : c * (N + 1) = E := div_mul_cancel₀ _ (by positivity)
        nlinarith
  · intro r hr hrb
    let f (t : ℝ) := p.eval t + r t
    have hf : ContinuousOn f (Ioo 0 1) := p.continuous.continuousOn.add hr
    have hpairs (i : ℕ) (hi : i < m) : p.eval (x i) * p.eval (x (i + 1)) < 0 := by
      let g (j : ℕ) := (x i - y j) * (x (i + 1) - y j)
      have hgneg : g i < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr (hxy (le_refl i)))
          (sub_pos.mpr (hyx (Nat.lt_succ_self i)))
      have hgpos (j : ℕ) (hj : j ∈ (Finset.range m).erase i) : 0 < g j := by
        have hne := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hne with hji | hij
        · exact mul_pos (sub_pos.mpr (hyx hji))
            (sub_pos.mpr (hyx (by omega)))
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hxy hij.le))
            (sub_neg.mpr (hxy (by omega)))
      have hprod : (∏ j ∈ Finset.range m, g j) < 0 := by
        rw [← Finset.prod_erase_mul _ g (Finset.mem_range.mpr hi)]
        exact mul_neg_of_pos_of_neg (Finset.prod_pos hgpos) hgneg
      calc
        p.eval (x i) * p.eval (x (i + 1)) =
            (c * c * (x i ^ (d + 1) * x (i + 1) ^ (d + 1))) *
              ∏ j ∈ Finset.range m, g j := by
          simp only [heval, g, Finset.prod_mul_distrib]
          ring
        _ < 0 := mul_neg_of_pos_of_neg (by positivity) hprod
    have hsign (i : ℕ) (hi : i ≤ m) :
        (0 < p.eval (x i) → 0 < f (x i)) ∧ (p.eval (x i) < 0 → f (x i) < 0) := by
      have hb := abs_le.mp (hrb (x i) (hxunit hi))
      have hm := hmargin hi
      change η < |p.eval (x i)| at hm
      constructor
      · intro hp
        rw [abs_of_pos hp] at hm
        dsimp [f]
        linarith [hb.1]
      · intro hp
        rw [abs_of_neg hp] at hm
        dsimp [f]
        linarith [hb.2]
    have hz (i : Fin m) : ∃ t ∈ Ioo (x i.val) (x (i.val + 1)), f t = 0 := by
      have hi := i.isLt
      have hi₀ : i.val ≤ m := by omega
      have hi₁ : i.val + 1 ≤ m := by omega
      apply zero_between f (hxmono (Nat.lt_succ_self _))
        (hf.mono (Icc_subset_Ioo (hxunit hi₀).1 (hxunit hi₁).2))
      rcases mul_neg_iff.mp (hpairs i.val hi) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact mul_neg_of_pos_of_neg ((hsign i.val hi₀).1 h₁)
          ((hsign (i.val + 1) hi₁).2 h₂)
      · exact mul_neg_of_neg_of_pos ((hsign i.val hi₀).2 h₁)
          ((hsign (i.val + 1) hi₁).1 h₂)
    choose z hzinterval hzz using hz
    have hlt : StrictMono z := by
      intro i j hij
      have hij' : i.val + 1 ≤ j.val := by exact hij
      exact (hzinterval i).2.trans_le ((hxmono.monotone hij').trans (hzinterval j).1.le)
    have hcard : (z '' (univ : Set (Fin m))).encard = (m : ℕ∞) := by
      rw [hlt.injective.injOn.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    rw [← hcard]
    apply encard_le_encard
    rintro t ⟨i, _, rfl⟩
    have hi := i.isLt
    have hi₀ : i.val ≤ m := by omega
    have hi₁ : i.val + 1 ≤ m := by omega
    exact ⟨Icc_subset_Ioo (hxunit hi₀).1 (hxunit hi₁).2
      (Ioo_subset_Icc_self (hzinterval i)), hzz i⟩

theorem OMA.solution : type_of% @OMA.S_mo_280536.main := by
  classical
  intro a
  let S := ℕ × {e : ℝ // 0 < e}
  have blocks (q : S) := polynomial_block q.1 (a (4 * q.1)) q.2.val q.2.property
  choose D η p hD hη hsupp hnorm hrob using blocks
  let next (q : S) : S :=
    (D q, ⟨min (q.2.val / 2) (η q / 4),
      lt_min (div_pos q.2.property (by norm_num)) (div_pos (hη q) (by norm_num))⟩)
  let s : ℕ → S := Nat.rec (0, ⟨1, by norm_num⟩) (fun _ q => next q)
  let b (n : ℕ) := (s n).1
  let e (n : ℕ) := (s n).2.val
  have he (n : ℕ) : 0 < e n := (s n).2.property
  have hhalf (n : ℕ) : e (n + 1) ≤ e n / 2 := min_le_left _ _
  have hquarter (n : ℕ) : e (n + 1) ≤ η (s n) / 4 := min_le_right _ _
  have hgeom (n j : ℕ) : e (n + j) ≤ e n * (1 / 2 : ℝ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
        calc
          e (n + (j + 1)) ≤ e (n + j) / 2 := hhalf (n + j)
          _ ≤ (e n * (1 / 2 : ℝ) ^ j) / 2 := by linarith
          _ = e n * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hg (n : ℕ) : Summable (fun j : ℕ => e n * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (e n)
  refine ⟨b, e, (fun n => η (s n)), (fun n => p (s n)),
    strictMono_nat_of_lt_succ (fun n => hD (s n)), (fun n => ⟨he n, hη (s n)⟩),
    (fun n => hsupp (s n)), (fun n => hnorm (s n)), (fun n => hrob (s n)),
    ?_, ?_⟩
  · exact (hg 0).of_nonneg_of_le (fun j => (he j).le) (fun j => by simpa using hgeom 0 j)
  · intro n
    have ht : Summable (fun j : ℕ => e (n + 1 + j)) :=
      (hg (n + 1)).of_nonneg_of_le (fun j => (he _).le) (hgeom (n + 1))
    calc
      (∑' j : ℕ, e (n + 1 + j)) ≤ ∑' j : ℕ, e (n + 1) * (1 / 2 : ℝ) ^ j :=
        ht.tsum_le_tsum (hgeom (n + 1)) (hg (n + 1))
      _ = 2 * e (n + 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      _ < η (s n) := by linarith [hquarter n, hη (s n)]
