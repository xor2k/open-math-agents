import OMAStatements.S_mo_92685

/-!
Disproves doubling for degree-at-most-three real algebraic loci in the closed unit disk:
for any N, taking N+1 loci each consisting of a horizontal chord at height -r together
with a single point (3kr, 2r) produces N+1 loci within Hausdorff distance 2r of the
horizontal diameter that are pairwise separated by at least 3r in Hausdorff distance.
-/

namespace MO92685Proof

open Metric

noncomputable def rVal (N : ℕ) : ℝ := 1 / (10 * ((N : ℝ) + 1))

noncomputable def xkVal (N : ℕ) (k : Fin (N + 1)) : ℝ := 3 * (k : ℝ) * rVal N

noncomputable def p₀ : MvPolynomial Bool ℝ := MvPolynomial.X true

noncomputable def pkVal (N : ℕ) (k : Fin (N + 1)) : MvPolynomial Bool ℝ :=
  (MvPolynomial.X true + MvPolynomial.C (rVal N)) *
    ((MvPolynomial.X false - MvPolynomial.C (xkVal N k)) ^ 2 +
      (MvPolynomial.X true - MvPolynomial.C (2 * rVal N)) ^ 2)

lemma rVal_pos (N : ℕ) : 0 < rVal N := by
  unfold rVal
  positivity

lemma rVal_le (N : ℕ) : rVal N ≤ 1 / 10 := by
  unfold rVal
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma xkVal_nonneg (N : ℕ) (k : Fin (N + 1)) : 0 ≤ xkVal N k := by
  unfold xkVal
  have hr := rVal_pos N
  positivity

lemma xkVal_le (N : ℕ) (k : Fin (N + 1)) : xkVal N k ≤ 3 / 10 := by
  unfold xkVal rVal
  have hk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [show 3 * (k : ℝ) * (1 / (10 * ((N : ℝ) + 1))) =
    (3 * (k : ℝ)) / (10 * ((N : ℝ) + 1)) by ring]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma mem_locus_norm_le {p : MvPolynomial Bool ℝ} {z : ℂ}
    (hz : z ∈ OMA.S_mo_92685.locus p) : ‖z‖ ≤ 1 := hz.1

lemma hausdorffEDist_ne_top_of_family {s t : Set ℂ}
    (hs : OMA.S_mo_92685.family s) (ht : OMA.S_mo_92685.family t) :
    Metric.hausdorffEDist s t ≠ ⊤ := by
  rcases hs with ⟨hsne, p, _, _, rfl⟩
  rcases ht with ⟨htne, q, _, _, rfl⟩
  refine Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hsne htne ?_ ?_
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using mem_locus_norm_le hz
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using mem_locus_norm_le hz

lemma base_family : OMA.S_mo_92685.family (OMA.S_mo_92685.locus p₀) := by
  refine ⟨⟨0, ?_⟩, p₀, MvPolynomial.X_ne_zero true, ?_, rfl⟩
  · simp [OMA.S_mo_92685.locus, OMA.S_mo_92685.coords, p₀]
  · simp only [p₀]
    rw [MvPolynomial.totalDegree_X]
    norm_num

lemma poly_family (N : ℕ) (k : Fin (N + 1)) :
    OMA.S_mo_92685.family (OMA.S_mo_92685.locus (pkVal N k)) := by
  have hr_pos := rVal_pos N
  have hr_le := rVal_le N
  have hxk_nonneg := xkVal_nonneg N k
  have hxk_le := xkVal_le N k
  let Pk : ℂ := ⟨xkVal N k, 2 * rVal N⟩
  have hPk_norm : ‖Pk‖ ≤ 1 := by
    have hsq : ‖Pk‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [Pk]
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have heval : ∀ z : ℂ, MvPolynomial.eval (OMA.S_mo_92685.coords z) (pkVal N k) =
      (z.im + rVal N) * ((z.re - xkVal N k) ^ 2 + (z.im - 2 * rVal N) ^ 2) := by
    intro z
    simp [pkVal, OMA.S_mo_92685.coords]
  have hPk_mem : Pk ∈ OMA.S_mo_92685.locus (pkVal N k) := by
    refine ⟨hPk_norm, ?_⟩
    rw [heval]
    simp [Pk]
  have hpk_ne : pkVal N k ≠ 0 := by
    intro h0
    have hz : MvPolynomial.eval (OMA.S_mo_92685.coords 0) (pkVal N k) = 0 := by rw [h0]; simp
    rw [heval] at hz
    simp only [Complex.zero_re, Complex.zero_im, zero_add, zero_sub, even_two, Even.neg_pow] at hz
    have hpos : 0 < rVal N * (xkVal N k ^ 2 + (2 * rVal N) ^ 2) := by positivity
    linarith
  have hdeg : (pkVal N k).totalDegree ≤ 3 := by
    have h1 : (MvPolynomial.X true + MvPolynomial.C (rVal N) : MvPolynomial Bool ℝ).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
      · rw [MvPolynomial.totalDegree_C]; norm_num
    have h2a : ((MvPolynomial.X false - MvPolynomial.C (xkVal N k) : MvPolynomial Bool ℝ) ^ 2).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
      have hs : (MvPolynomial.X false - MvPolynomial.C (xkVal N k) : MvPolynomial Bool ℝ).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_C]; norm_num
      omega
    have h2b : ((MvPolynomial.X true - MvPolynomial.C (2 * rVal N) : MvPolynomial Bool ℝ) ^ 2).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
      have hs : (MvPolynomial.X true - MvPolynomial.C (2 * rVal N) : MvPolynomial Bool ℝ).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_C]; norm_num
      omega
    have h2 : ((MvPolynomial.X false - MvPolynomial.C (xkVal N k) : MvPolynomial Bool ℝ) ^ 2 +
        (MvPolynomial.X true - MvPolynomial.C (2 * rVal N)) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le h2a h2b)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  exact ⟨⟨Pk, hPk_mem⟩, pkVal N k, hpk_ne, hdeg, rfl⟩

lemma mem_poly_locus_iff (N : ℕ) (k : Fin (N + 1)) (z : ℂ) :
    z ∈ OMA.S_mo_92685.locus (pkVal N k) ↔
      ‖z‖ ≤ 1 ∧ (z.im = -rVal N ∨ z = ⟨xkVal N k, 2 * rVal N⟩) := by
  simp only [OMA.S_mo_92685.locus, Set.mem_ofPred_eq, pkVal, map_mul, map_add, map_sub, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, OMA.S_mo_92685.coords, Bool.false_eq_true,
    ↓reduceIte, mul_eq_zero]
  constructor
  · rintro ⟨hn, hmul⟩
    refine ⟨hn, ?_⟩
    rcases hmul with h1 | h2
    · left; linarith
    · right
      exact Complex.ext
        (by nlinarith [sq_nonneg (z.re - xkVal N k), sq_nonneg (z.im - 2 * rVal N)])
        (by nlinarith [sq_nonneg (z.re - xkVal N k), sq_nonneg (z.im - 2 * rVal N)])
  · rintro ⟨hn, him | rfl⟩
    · exact ⟨hn, Or.inl (by linarith)⟩
    · exact ⟨hn, Or.inr (by simp)⟩

lemma hausdorffDist_tk_s_le (N : ℕ) (k : Fin (N + 1)) :
    Metric.hausdorffDist (OMA.S_mo_92685.locus (pkVal N k)) (OMA.S_mo_92685.locus p₀) ≤
      2 * rVal N := by
  have hr_pos := rVal_pos N
  have hr_le := rVal_le N
  refine Metric.hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
  · intro z hz
    rw [mem_poly_locus_iff] at hz
    rcases hz with ⟨hz_norm, hz_eq⟩
    refine ⟨⟨z.re, 0⟩, ⟨?_, ?_⟩, ?_⟩
    · have hsq : ‖(⟨z.re, 0⟩ : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz_norm
        nlinarith [abs_le.mp hre]
      exact le_of_sq_le_sq hsq (by norm_num)
    · simp [p₀, OMA.S_mo_92685.coords]
    · have hdist : dist z ⟨z.re, 0⟩ = |z.im| := by
        rw [Complex.dist_eq]
        have hsq : ‖z - ⟨z.re, 0⟩‖ ^ 2 = |z.im| ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [sq_abs]
          ring
        exact le_antisymm
          (le_of_sq_le_sq hsq.le (abs_nonneg _))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _))
      rw [hdist]
      rcases hz_eq with him | rfl
      · rw [him, abs_neg, abs_of_pos hr_pos]
        linarith
      · simp only [abs_of_pos (by linarith : 0 < 2 * rVal N)]
        exact le_rfl
  · intro w hw
    simp only [OMA.S_mo_92685.locus, Set.mem_ofPred_eq, p₀, MvPolynomial.eval_X,
      OMA.S_mo_92685.coords, ↓reduceIte] at hw
    rcases hw with ⟨hw_norm, hw_im⟩
    have hw_re : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw_norm
    let a : ℝ := Real.sqrt (1 - rVal N ^ 2)
    have h1r2 : 0 ≤ 1 - rVal N ^ 2 := by nlinarith
    have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = 1 - rVal N ^ 2 := Real.sq_sqrt h1r2
    have ha_lb : 1 - 2 * rVal N ^ 2 ≤ a := by
      have hr2 : rVal N ^ 2 ≤ 1 / 100 := by nlinarith
      have hsq : (1 - 2 * rVal N ^ 2) ^ 2 ≤ a ^ 2 := by
        rw [ha_sq]
        nlinarith [sq_nonneg (rVal N ^ 2)]
      exact le_of_sq_le_sq hsq ha_nonneg
    by_cases hwa : |w.re| ≤ a
    · let z : ℂ := ⟨w.re, -rVal N⟩
      refine ⟨z, ?_, ?_⟩
      · rw [mem_poly_locus_iff]
        refine ⟨?_, Or.inl rfl⟩
        have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp [z]
          have hw2 : |w.re| ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg w.re]
          rw [sq_abs] at hw2
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
      · have hsq : dist w z ^ 2 ≤ (2 * rVal N) ^ 2 := by
          rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp [z]
          rw [hw_im]
          nlinarith
        exact le_of_sq_le_sq hsq (by linarith)
    · push Not at hwa
      let zx : ℝ := if 0 ≤ w.re then a else -a
      let z : ℂ := ⟨zx, -rVal N⟩
      refine ⟨z, ?_, ?_⟩
      · rw [mem_poly_locus_iff]
        refine ⟨?_, Or.inl rfl⟩
        have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp [z, zx]
          split_ifs <;> nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
      · have hdiff : (w.re - zx) ^ 2 ≤ (1 - a) ^ 2 := by
          dsimp [zx]
          split_ifs with h0
          · have hw1 : w.re ≤ 1 := (abs_le.mp hw_re).2
            have haw : a ≤ w.re := by linarith [abs_of_nonneg h0]
            nlinarith
          · have hw1 : -1 ≤ w.re := (abs_le.mp hw_re).1
            have haw : w.re ≤ -a := by
              have habs : |w.re| = -w.re := abs_of_neg (lt_of_not_ge h0)
              linarith
            nlinarith
        have hsq : dist w z ^ 2 ≤ (2 * rVal N) ^ 2 := by
          rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp [z]
          rw [hw_im]
          have h2a : (1 - a) ^ 2 + rVal N ^ 2 ≤ (2 * rVal N) ^ 2 := by
            nlinarith [ha_sq, ha_lb]
          nlinarith
        exact le_of_sq_le_sq hsq (by linarith)

lemma hausdorffDist_tk_tj_ge (N : ℕ) {k j : Fin (N + 1)} (hkj : k ≠ j) :
    3 * rVal N ≤
      Metric.hausdorffDist (OMA.S_mo_92685.locus (pkVal N k)) (OMA.S_mo_92685.locus (pkVal N j)) := by
  have hr_pos := rVal_pos N
  have hr_le := rVal_le N
  have hxk_nonneg := xkVal_nonneg N k
  have hxk_le := xkVal_le N k
  have hPk_mem : (⟨xkVal N k, 2 * rVal N⟩ : ℂ) ∈ OMA.S_mo_92685.locus (pkVal N k) := by
    rw [mem_poly_locus_iff]
    refine ⟨?_, Or.inr rfl⟩
    have hsq : ‖(⟨xkVal N k, 2 * rVal N⟩ : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hdist_pt : ∀ z ∈ OMA.S_mo_92685.locus (pkVal N j),
      3 * rVal N ≤ dist (⟨xkVal N k, 2 * rVal N⟩ : ℂ) z := by
    intro z hz
    rw [mem_poly_locus_iff] at hz
    rcases hz with ⟨_, him | rfl⟩
    · have him_le := Complex.abs_im_le_norm ((⟨xkVal N k, 2 * rVal N⟩ : ℂ) - z)
      rw [← Complex.dist_eq] at him_le
      have h3r : |((⟨xkVal N k, 2 * rVal N⟩ : ℂ) - z).im| = 3 * rVal N := by
        simp only [Complex.sub_im, him]
        rw [show (2 * rVal N - -rVal N) = 3 * rVal N by ring, abs_of_pos (by linarith)]
      linarith
    · have hre_le := Complex.abs_re_le_norm ((⟨xkVal N k, 2 * rVal N⟩ : ℂ) - ⟨xkVal N j, 2 * rVal N⟩)
      rw [← Complex.dist_eq] at hre_le
      have hkj_nat : (k : ℕ) ≠ (j : ℕ) := fun h => hkj (Fin.ext h)
      have hkj_real : 1 ≤ |(k : ℝ) - (j : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hkj_nat with hlt | hgt
        · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      have hre_eq : |((⟨xkVal N k, 2 * rVal N⟩ : ℂ) - ⟨xkVal N j, 2 * rVal N⟩).re| =
          3 * rVal N * |(k : ℝ) - (j : ℝ)| := by
        simp only [Complex.sub_re]
        rw [show xkVal N k - xkVal N j = (3 * rVal N) * ((k : ℝ) - (j : ℝ)) by
          unfold xkVal; ring,
          abs_mul, abs_of_pos (by linarith : 0 < 3 * rVal N)]
      have h3r : 3 * rVal N ≤ 3 * rVal N * |(k : ℝ) - (j : ℝ)| := by nlinarith
      linarith
  have hinfDist : 3 * rVal N ≤
      Metric.infDist (⟨xkVal N k, 2 * rVal N⟩ : ℂ) (OMA.S_mo_92685.locus (pkVal N j)) := by
    by_contra hlt
    push Not at hlt
    have hj_ne : (OMA.S_mo_92685.locus (pkVal N j)).Nonempty := (poly_family N j).1
    rcases (Metric.infDist_lt_iff hj_ne).mp hlt with ⟨z, hz, hdz⟩
    linarith [hdist_pt z hz]
  have hfin := hausdorffEDist_ne_top_of_family (poly_family N k) (poly_family N j)
  exact hinfDist.trans (Metric.infDist_le_hausdorffDist_of_mem hPk_mem hfin)

end MO92685Proof

theorem OMA.solution : type_of% @OMA.S_mo_92685.main := by
  rintro ⟨N, hN⟩
  have hr_pos : 0 < MO92685Proof.rVal N := MO92685Proof.rVal_pos N
  let s : Set ℂ := OMA.S_mo_92685.locus MO92685Proof.p₀
  have hs_fam : OMA.S_mo_92685.family s := MO92685Proof.base_family
  obtain ⟨c, hc_fam, hcover⟩ := hN s hs_fam (MO92685Proof.rVal N) hr_pos
  let tk : Fin (N + 1) → Set ℂ := fun k => OMA.S_mo_92685.locus (MO92685Proof.pkVal N k)
  have htk_fam : ∀ k, OMA.S_mo_92685.family (tk k) := fun k => MO92685Proof.poly_family N k
  have htk_close : ∀ k, Metric.hausdorffDist (tk k) s ≤ 2 * MO92685Proof.rVal N := fun k =>
    MO92685Proof.hausdorffDist_tk_s_le N k
  have hpick : ∀ k : Fin (N + 1), ∃ j : Fin N, Metric.hausdorffDist (tk k) (c j) ≤ MO92685Proof.rVal N :=
    fun k => hcover (tk k) (htk_fam k) (htk_close k)
  choose f hf using hpick
  obtain ⟨k, j, hkj_ne, hfkj⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hsep : 3 * MO92685Proof.rVal N ≤ Metric.hausdorffDist (tk k) (tk j) :=
    MO92685Proof.hausdorffDist_tk_tj_ge N hkj_ne
  have hfin : Metric.hausdorffEDist (tk k) (c (f k)) ≠ ⊤ :=
    MO92685Proof.hausdorffEDist_ne_top_of_family (htk_fam k) (hc_fam (f k))
  have htri : Metric.hausdorffDist (tk k) (tk j) ≤
      Metric.hausdorffDist (tk k) (c (f k)) + Metric.hausdorffDist (c (f k)) (tk j) :=
    Metric.hausdorffDist_triangle hfin
  rw [Metric.hausdorffDist_comm (s := c (f k)), hfkj] at htri
  have hk_le := hf k
  rw [hfkj] at hk_le
  have hj_le := hf j
  linarith
