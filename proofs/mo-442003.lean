import OMAStatements.S_mo_442003

/-!
Proof that every nondegenerate triangle in ℂ can be dissected into any positive number n
of nondegenerate triangles all sharing the same longest side D:
- n = 1 uses a single leaf;
- n = 2 cuts to the middle side length;
- n = 3 uses a fan cut for equilateral triangles, explicit edge cuts for isosceles triangles,
  and the intermediate value theorem for scalene triangles;
- n ≥ 4 peels a corner triangle and splits the remaining trapezoid into a triangle and a
  2k-triangulated parallelogram strip.
-/

namespace OMA.S_mo_442003_proof

open OMA.S_mo_442003

noncomputable def area2 (a b c : ℂ) : ℝ :=
  (b - a).re * (c - a).im - (b - a).im * (c - a).re

noncomputable def mid3 (x y z : ℝ) : ℝ :=
  max (min x y) (min (max x y) z)

lemma mid3_of_le {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) : mid3 x y z = y := by
  unfold mid3
  rw [min_eq_left hxy, max_eq_right hxy, min_eq_left hyz, max_eq_right hxy]

lemma mid3_comm12 (x y z : ℝ) : mid3 x y z = mid3 y x z := by
  unfold mid3
  rw [min_comm x y, max_comm x y]

lemma mid3_comm23 (x y z : ℝ) : mid3 x y z = mid3 x z y := by
  unfold mid3
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma mid3_of_perm {s₁ s₂ s₃ a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hp : (s₁ = a ∧ s₂ = b ∧ s₃ = c) ∨ (s₁ = a ∧ s₂ = c ∧ s₃ = b) ∨
          (s₁ = b ∧ s₂ = a ∧ s₃ = c) ∨ (s₁ = b ∧ s₂ = c ∧ s₃ = a) ∨
          (s₁ = c ∧ s₂ = a ∧ s₃ = b) ∨ (s₁ = c ∧ s₂ = b ∧ s₃ = a)) :
    mid3 s₁ s₂ s₃ = b := by
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact mid3_of_le hab hbc
  · rw [mid3_comm23]; exact mid3_of_le hab hbc
  · rw [mid3_comm12]; exact mid3_of_le hab hbc
  · rw [mid3_comm23, mid3_comm12]; exact mid3_of_le hab hbc
  · rw [mid3_comm12, mid3_comm23]; exact mid3_of_le hab hbc
  · rw [mid3_comm12, mid3_comm23, mid3_comm12]; exact mid3_of_le hab hbc

lemma collinear_iff_area2_eq_zero (a b c : ℂ) :
    Collinear ℝ ({a, b, c} : Set ℂ) ↔ area2 a b c = 0 := by
  constructor
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h
    obtain ⟨p₀, v, hv⟩ := h
    obtain ⟨ra, ha⟩ := hv a (by simp)
    obtain ⟨rb, hb⟩ := hv b (by simp)
    obtain ⟨rc, hc⟩ := hv c (by simp)
    unfold area2
    rw [ha, hb, hc]
    simp only [vadd_eq_add, add_sub_add_right_eq_sub, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  · intro h
    by_cases hab : b = a
    · rw [hab]
      have hset : ({a, a, c} : Set ℂ) = {a, c} := by ext z; simp
      rw [hset]
      exact collinear_pair ℝ a c
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      let u : ℂ := b - a
      let w : ℂ := c - a
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hab
      have hden_pos : 0 < u.re ^ 2 + u.im ^ 2 := by
        rcases eq_or_ne u.re 0 with hre | hre <;> rcases eq_or_ne u.im 0 with him | him
        · exact False.elim (hu_ne (Complex.ext hre him))
        · positivity
        · positivity
        · positivity
      let r : ℝ := (u.re * w.re + u.im * w.im) / (u.re ^ 2 + u.im ^ 2)
      have hw_eq : w = r • u := by
        have harea : u.re * w.im - u.im * w.re = 0 := h
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          have hden_ne : u.re ^ 2 + u.im ^ 2 ≠ 0 := hden_pos.ne'
          dsimp only [r]
          field_simp
          linear_combination -u.im * harea
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          have hden_ne : u.re ^ 2 + u.im ^ 2 ≠ 0 := hden_pos.ne'
          dsimp only [r]
          field_simp
          linear_combination u.re * harea
      refine ⟨a, u, fun z hz => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [u]⟩
      · refine ⟨r, ?_⟩
        rw [vadd_eq_add, ← hw_eq]
        dsimp only [w]
        ring

lemma not_collinear_perm {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    ¬ Collinear ℝ ({b, c, a} : Set ℂ) ∧ ¬ Collinear ℝ ({b, a, c} : Set ℂ) := by
  have h1 : ({b, c, a} : Set ℂ) = {a, b, c} := by ext z; simp; tauto
  have h2 : ({b, a, c} : Set ℂ) = {a, b, c} := by ext z; simp; tauto
  rw [h1, h2]
  exact ⟨h, h⟩

lemma not_collinear_mix {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ))
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ¬ Collinear ℝ ({a, mix a b t, c} : Set ℂ) ∧
    ¬ Collinear ℝ ({b, mix a b t, c} : Set ℂ) := by
  rw [collinear_iff_area2_eq_zero] at h ⊢
  rw [collinear_iff_area2_eq_zero]
  have harea1 : area2 a (mix a b t) c = t * area2 a b c := by
    unfold area2 mix
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, sub_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_mul, add_zero]
    ring
  have harea2 : area2 b (mix a b t) c = (1 - t) * area2 b a c := by
    unfold area2 mix
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, sub_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_mul, add_zero]
    ring
  have harea_ba : area2 b a c = -area2 a b c := by
    unfold area2
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  constructor
  · rw [harea1]; exact mul_ne_zero ht0 h
  · rw [harea2, harea_ba]; exact mul_ne_zero (sub_ne_zero.mpr ht1.symm) (neg_ne_zero.mpr h)

lemma not_collinear_scale {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ))
    {t : ℝ} (ht : t ≠ 0) :
    ¬ Collinear ℝ ({b, mix b a t, mix b c t} : Set ℂ) := by
  rw [collinear_iff_area2_eq_zero] at h ⊢
  have harea : area2 b (mix b a t) (mix b c t) = -(t ^ 2 * area2 a b c) := by
    unfold area2 mix
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, sub_zero, sub_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_mul, add_zero]
    ring
  rw [harea]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ht) h)

lemma not_collinear_dist_pos {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    0 < dist a b ∧ 0 < dist b c ∧ 0 < dist c a := by
  have hab : a ≠ b := by
    rintro rfl
    exact h (by simpa using collinear_pair ℝ a c)
  have hbc : b ≠ c := by
    rintro rfl
    exact h (by simpa using collinear_pair ℝ a b)
  have hca : c ≠ a := by
    rintro rfl
    exact h (by
      have : ({c, b, c} : Set ℂ) = {c, b} := by ext z; simp; tauto
      rw [this]; exact collinear_pair ℝ c b)
  exact ⟨dist_pos.mpr hab, dist_pos.mpr hbc, dist_pos.mpr hca⟩

lemma not_collinear_strict_tri {a b c : ℂ} (h : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    dist a b < dist b c + dist c a := by
  have hle : dist a b ≤ dist b c + dist c a := by
    linarith [dist_triangle_right a b c, dist_comm a c]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    let u : ℂ := a - c
    let v : ℂ := c - b
    have huv_eq : u + v = a - b := by dsimp [u, v]; ring
    have hnorm : ‖u + v‖ = ‖u‖ + ‖v‖ := by
      rw [huv_eq]
      dsimp only [u, v]
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm a c, dist_comm c b]
      linarith
    have hsq : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [hnorm]
    rw [norm_add_sq_real] at hsq
    have hinner : inner ℝ u v = ‖u‖ * ‖v‖ := by linarith
    have hzero : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, hinner]
      ring
    have hvec : ‖v‖ • u - ‖u‖ • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    have hsmul : ‖v‖ • u = ‖u‖ • v := sub_eq_zero.mp hvec
    have hv_pos : 0 < ‖v‖ := by
      rw [← dist_eq_norm]
      change 0 < dist c b
      rw [dist_comm]
      exact (not_collinear_dist_pos h).2.1
    rw [collinear_iff_area2_eq_zero] at h
    apply h
    have hdet0 : ‖v‖ * (u.re * v.im - u.im * v.re) = 0 := by
      have hre := congrArg Complex.re hsmul
      have him := congrArg Complex.im hsmul
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero, Complex.mul_im, zero_mul, add_zero] at hre him
      calc
        ‖v‖ * (u.re * v.im - u.im * v.re) = (‖v‖ * u.re) * v.im - (‖v‖ * u.im) * v.re := by ring
        _ = (‖u‖ * v.re) * v.im - (‖u‖ * v.im) * v.re := by rw [hre, him]
        _ = 0 := by ring
    have huv0 : u.re * v.im - u.im * v.re = 0 :=
      (mul_eq_zero.mp hdet0).resolve_left hv_pos.ne'
    unfold area2
    rw [show (b - a).re * (c - a).im - (b - a).im * (c - a).re = -(u.re * v.im - u.im * v.re) by
      dsimp only [u, v]; simp only [Complex.sub_re, Complex.sub_im]; ring, huv0, neg_zero]

lemma mix_eq_smul (a b : ℂ) (t : ℝ) : mix a b t = a + t • (b - a) := by
  unfold mix
  rw [Complex.real_smul]
  ring

lemma mix_symm (a b : ℂ) (t : ℝ) : mix a b t = mix b a (1 - t) := by
  unfold mix
  push_cast
  ring

lemma dist_mix_left (a b : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    dist a (mix a b t) = t * dist a b := by
  rw [mix_eq_smul, dist_eq_norm, show a - (a + t • (b - a)) = (-t) • (b - a) by
    rw [neg_smul]; abel]
  rw [norm_smul, Real.norm_of_nonpos (by linarith), dist_comm, dist_eq_norm]
  ring

lemma dist_mix_right (a b : ℂ) {t : ℝ} (ht : t ≤ 1) :
    dist b (mix a b t) = (1 - t) * dist a b := by
  rw [mix_eq_smul, dist_eq_norm, show b - (a + t • (b - a)) = (1 - t) • (b - a) by
    rw [sub_smul, one_smul]; abel]
  rw [norm_smul, Real.norm_of_nonneg (by linarith), dist_comm, dist_eq_norm]

lemma dist_mix_mix (c a b : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    dist (mix c a t) (mix c b t) = t * dist a b := by
  rw [mix_eq_smul, mix_eq_smul, dist_eq_norm,
    show (c + t • (a - c)) - (c + t • (b - c)) = t • (a - b) by
      simp only [Complex.real_smul]; ring]
  rw [norm_smul, Real.norm_of_nonneg ht, dist_eq_norm]

lemma dist_mix_le_max (a b c : ℂ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist c (mix a b t) ≤ max (dist c a) (dist c b) := by
  rw [dist_eq_norm, mix]
  have heq : c - ((1 - (t : ℂ)) * a + (t : ℂ) * b) =
      (1 - t) • (c - a) + t • (c - b) := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have h1t : 0 ≤ 1 - t := by linarith
  rw [heq]
  calc
    ‖(1 - t) • (c - a) + t • (c - b)‖ ≤ ‖(1 - t) • (c - a)‖ + ‖t • (c - b)‖ := norm_add_le _ _
    _ = (1 - t) * dist c a + t * dist c b := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0,
        dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - t) * max (dist c a) (dist c b) + t * max (dist c a) (dist c b) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = max (dist c a) (dist c b) := by ring

lemma cut_leaf_of_le {D : ℝ} {a b c : ℂ}
    (h1 : dist a b ≤ D) (h2 : dist b c ≤ D) (h3 : dist c a ≤ D)
    (heq : dist a b = D ∨ dist b c = D ∨ dist c a = D) : Cut D [a, b, c] 1 := by
  rcases heq with heq1 | heq2 | heq3
  · exact Cut.leaf heq1 (by rw [dist_comm]; exact h3) h2
  · exact Cut.rotate (Cut.leaf heq2 (by rw [dist_comm]; exact h1) h3)
  · exact Cut.rotate (Cut.rotate (Cut.leaf heq3 (by rw [dist_comm]; exact h2) h1))

lemma cut_perm_abc {D : ℝ} {a b c : ℂ} {n : ℕ} (h : Cut D [a, b, c] n) :
    Cut D [b, c, a] n ∧ Cut D [c, a, b] n ∧
    Cut D [b, a, c] n ∧ Cut D [a, c, b] n ∧ Cut D [c, b, a] n := by
  have h_cab : Cut D [c, a, b] n := Cut.rotate h
  have h_bca : Cut D [b, c, a] n := Cut.rotate h_cab
  have h_bac : Cut D [b, a, c] n := Cut.swap h
  have h_acb : Cut D [a, c, b] n := Cut.swap h_cab
  have h_cba : Cut D [c, b, a] n := Cut.swap h_bca
  exact ⟨h_bca, h_cab, h_bac, h_acb, h_cba⟩

lemma cut_two_ordered {a b c : ℂ} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ))
    (h1 : dist b c ≤ dist c a) (h2 : dist c a ≤ dist a b) :
    Cut (dist c a) [a, b, c] 2 := by
  let sa := dist b c
  let sb := dist c a
  let sc := dist a b
  have hpos := not_collinear_dist_pos hnc
  have hsa : 0 < sa := hpos.2.1
  have hsb : 0 < sb := hpos.2.2
  have hsc : 0 < sc := hpos.1
  rcases eq_or_lt_of_le h2 with heq | hlt
  · refine Cut.rotate ?_
    refine Cut.edge (t := 1 / 2) (m := 1) (n := 1) (by norm_num) (by norm_num) ?_ ?_
    · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inr (Or.inr ?_))
      · rw [dist_mix_left _ _ (by norm_num)]; linarith [show dist b c ≤ sb from h1]
      · rw [dist_comm]
        exact (dist_mix_le_max b c a (by norm_num) (by norm_num)).trans
          (max_le (by rw [← heq]) (by rw [dist_comm]))
      · exact heq.symm.le
      · exact heq.symm
    · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inr (Or.inr (dist_comm _ _)))
      · rw [dist_mix_right _ _ (by norm_num)]; linarith [show dist b c ≤ sb from h1]
      · rw [dist_comm]
        exact (dist_mix_le_max b c a (by norm_num) (by norm_num)).trans
          (max_le (by rw [← heq]) (by rw [dist_comm]))
      · rw [dist_comm]
  · let t : ℝ := 1 - sb / sc
    have ht0 : 0 < t := sub_pos.mpr ((div_lt_one hsc).mpr hlt)
    have ht1 : t < 1 := sub_lt_self 1 (div_pos hsb hsc)
    have htri : sc < sa + sb := not_collinear_strict_tri hnc
    refine Cut.edge (t := t) (m := 1) (n := 1) ht0 ht1 ?_ ?_
    · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inr (Or.inr rfl))
      · rw [dist_mix_left _ _ ht0.le]
        have hmul : (1 - sb / sc) * sc = sc - sb := by
          have hne : sc ≠ 0 := hsc.ne'
          field_simp
        rw [show t * dist a b = (1 - sb / sc) * sc from rfl, hmul]
        linarith
      · rw [dist_comm]
        exact (dist_mix_le_max a b c ht0.le ht1.le).trans (max_le (by rw [dist_comm]) (by rw [dist_comm]; exact h1))
      · rfl
    · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inl ?_)
      · rw [dist_mix_right _ _ ht1.le]
        have hmul : (1 - (1 - sb / sc)) * sc = sb := by
          have hne : sc ≠ 0 := hsc.ne'
          field_simp
          ring
        rw [show (1 - t) * dist a b = (1 - (1 - sb / sc)) * sc from rfl, hmul]
      · rw [dist_comm]
        exact (dist_mix_le_max a b c ht0.le ht1.le).trans (max_le (by rw [dist_comm]) (by rw [dist_comm]; exact h1))
      · rw [dist_comm]; exact h1
      · rw [dist_mix_right _ _ ht1.le]
        have hmul : (1 - (1 - sb / sc)) * sc = sb := by
          have hne : sc ≠ 0 := hsc.ne'
          field_simp
          ring
        rw [show (1 - t) * dist a b = (1 - (1 - sb / sc)) * sc from rfl, hmul]

lemma exists_perm_ordered (a b c : ℂ) :
    ∃ a' b' c' : ℂ,
      (dist b' c' ≤ dist c' a' ∧ dist c' a' ≤ dist a' b') ∧
      ({a', b', c'} : Set ℂ) = {a, b, c} ∧
      (∀ D n, Cut D [a', b', c'] n → Cut D [a, b, c] n) ∧
      mid3 (dist a b) (dist b c) (dist c a) = dist c' a' := by
  by_cases h1 : dist b c ≤ dist a b ∧ dist c a ≤ dist a b
  · rcases le_total (dist b c) (dist c a) with h | h
    · refine ⟨a, b, c, ⟨h, h1.2⟩, rfl, fun _ _ hc => hc, ?_⟩
      unfold mid3; simp only [min_def, max_def]
      split_ifs <;> linarith [h1.1, h1.2]
    · refine ⟨b, a, c, ?_, ?_, fun _ _ hc => Cut.swap hc, ?_⟩
      · constructor <;> linarith [dist_comm a c, dist_comm b c, dist_comm a b, h1.1]
      · ext z; simp; tauto
      · unfold mid3; simp only [min_def, max_def]
        split_ifs <;> linarith [dist_comm a c, dist_comm b c, h1.1, h1.2]
  · by_cases h2 : dist c a ≤ dist b c ∧ dist a b ≤ dist b c
    · rcases le_total (dist c a) (dist a b) with h | h
      · refine ⟨b, c, a, ⟨h, h2.2⟩, ?_, fun _ _ hc => Cut.rotate hc, ?_⟩
        · ext z; simp; tauto
        · unfold mid3; simp only [min_def, max_def]
          split_ifs <;> linarith [h2.1, h2.2]
      · refine ⟨c, b, a, ?_, ?_, fun _ _ hc => Cut.rotate (Cut.swap hc), ?_⟩
        · constructor <;> linarith [dist_comm a b, dist_comm a c, dist_comm b c, h2.1]
        · ext z; simp; tauto
        · unfold mid3; simp only [min_def, max_def]
          split_ifs <;> linarith [dist_comm a c, dist_comm b c, h2.1, h2.2]
    · have h3 : dist a b ≤ dist c a ∧ dist b c ≤ dist c a := by
        rw [not_and_or, not_le, not_le] at h1 h2
        constructor <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
      rcases le_total (dist a b) (dist b c) with h | h
      · refine ⟨c, a, b, ⟨h, h3.2⟩, ?_, fun _ _ hc => Cut.rotate (Cut.rotate hc), ?_⟩
        · ext z; simp; tauto
        · unfold mid3; simp only [min_def, max_def]
          split_ifs <;> linarith [h3.1, h3.2]
      · refine ⟨a, c, b, ?_, ?_, fun _ _ hc => Cut.rotate (Cut.rotate (Cut.swap hc)), ?_⟩
        · constructor <;> linarith [dist_comm b c, dist_comm a c, dist_comm a b, h3.1]
        · ext z; simp; tauto
        · unfold mid3; simp only [min_def, max_def]
          split_ifs <;> linarith [dist_comm b c, dist_comm a c, dist_comm a b, h3.1, h3.2]

lemma cut_two {a b c : ℂ} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    Cut (mid3 (dist a b) (dist b c) (dist c a)) [a, b, c] 2 := by
  obtain ⟨a', b', c', ⟨h1, h2⟩, hset, hcut, hmid⟩ := exists_perm_ordered a b c
  rw [hmid]
  exact hcut _ _ (cut_two_ordered (hset.symm ▸ hnc) h1 h2)

lemma cut_three_ordered {a b c : ℂ} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ))
    (h1 : dist b c ≤ dist c a) (h2 : dist c a ≤ dist a b) :
    ∃ D : ℝ, Cut D [a, b, c] 3 := by
  let sa := dist b c
  let sb := dist c a
  let sc := dist a b
  have hpos := not_collinear_dist_pos hnc
  have hsa : 0 < sa := hpos.2.1
  have hsb : 0 < sb := hpos.2.2
  have hsc : 0 < sc := hpos.1
  rcases eq_or_lt_of_le h1 with h_eq1 | h_lt1 <;> rcases eq_or_lt_of_le h2 with h_eq2 | h_lt2
  · -- sa = sb = sc (equilateral)
    let m := mix a b (1 / 2)
    let p := mix m c (1 / 3)
    have hm_c : dist c m ≤ sc := by
      exact (dist_mix_le_max a b c (by norm_num) (by norm_num)).trans
        (max_le h_eq2.le (by rw [dist_comm]; exact (h_eq1.trans h_eq2).le))
    have hm_a : dist a m ≤ sc := by
      exact (dist_mix_le_max a b a (by norm_num) (by norm_num)).trans
        (max_le (by simp; positivity) le_rfl)
    have hm_b : dist b m ≤ sc := by
      exact (dist_mix_le_max a b b (by norm_num) (by norm_num)).trans
        (max_le (by rw [dist_comm]) (by simp; positivity))
    have hp_a : dist a p ≤ sc :=
      (dist_mix_le_max m c a (by norm_num) (by norm_num)).trans
        (max_le hm_a (by rw [dist_comm a c]; exact h_eq2.le))
    have hp_b : dist b p ≤ sc :=
      (dist_mix_le_max m c b (by norm_num) (by norm_num)).trans
        (max_le hm_b (h_eq1.trans h_eq2).le)
    have hp_c : dist c p ≤ sc :=
      (dist_mix_le_max m c c (by norm_num) (by norm_num)).trans
        (max_le hm_c (by simp; positivity))
    refine ⟨sc, Cut.fan (t := 1 / 2) (s := 1 / 3) (m := 1) (n := 1) (k := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_⟩
    · refine cut_leaf_of_le le_rfl hp_b (by rw [dist_comm]; exact hp_a) (Or.inl rfl)
    · refine cut_leaf_of_le (h_eq1.trans h_eq2).le hp_c (by rw [dist_comm]; exact hp_b)
        (Or.inl (h_eq1.trans h_eq2))
    · refine cut_leaf_of_le h_eq2.le hp_a (by rw [dist_comm]; exact hp_c) (Or.inl h_eq2)
  · -- sa = sb < sc
    let t : ℝ := (1 + sb / sc) / 2
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      have : sb / sc < 1 := (div_lt_one hsc).mpr h_lt2
      dsimp only [t]; linarith
    have htri : sc < sa + sb := not_collinear_strict_tri hnc
    refine ⟨sb, Cut.edge (t := t) (m := 2) (n := 1) ht0 ht1 ?_ ?_⟩
    · have hnc_a := (not_collinear_mix hnc ht0.ne' ht1.ne).1
      have h_ap : sb < dist a (mix a b t) := by
        rw [dist_mix_left _ _ ht0.le]
        have hmul : t * sc = (sc + sb) / 2 := by
          have hne : sc ≠ 0 := hsc.ne'
          dsimp [t]; field_simp
        rw [show t * dist a b = t * sc from rfl, hmul]
        linarith
      have h_pc : dist (mix a b t) c ≤ sb := by
        rw [dist_comm]
        exact (dist_mix_le_max a b c ht0.le ht1.le).trans
          (max_le le_rfl (by rw [dist_comm]; exact h1))
      have h_mid : mid3 (dist a (mix a b t)) (dist (mix a b t) c) (dist c a) = sb :=
        mid3_of_perm h_pc h_ap.le (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      rw [← h_mid]
      exact cut_two hnc_a
    · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inr (Or.inr (by rw [dist_comm c b]; exact h_eq1)))
      · rw [dist_mix_right _ _ ht1.le]
        have hmul : (1 - t) * sc = (sc - sb) / 2 := by
          have hne : sc ≠ 0 := hsc.ne'
          dsimp [t]; field_simp; ring
        rw [show (1 - t) * dist a b = (1 - t) * sc from rfl, hmul]
        linarith
      · rw [dist_comm]
        exact (dist_mix_le_max a b c ht0.le ht1.le).trans
          (max_le le_rfl (by rw [dist_comm]; exact h1))
      · rw [dist_comm c b]; exact h_eq1.le
  · -- sa < sb = sc
    let t : ℝ := (sb - sa) / (2 * sb)
    have ht0 : 0 < t := div_pos (by linarith) (by positivity)
    have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    let p := mix a b t
    let D := dist c p
    have hap : dist a p = (sb - sa) / 2 := by
      rw [dist_mix_left _ _ ht0.le, show dist a b = sc from rfl, show sc = sb from h_eq2.symm]
      have hne : sb ≠ 0 := hsb.ne'
      dsimp [t]; field_simp
    have hbp : dist b p = (sb + sa) / 2 := by
      rw [dist_mix_right _ _ ht1.le, show dist a b = sc from rfl, show sc = sb from h_eq2.symm]
      have hne : sb ≠ 0 := hsb.ne'
      dsimp [t]; field_simp; ring
    have hD_ge : dist b p ≤ D := by
      have htri : dist a c ≤ dist a p + dist p c := dist_triangle a p c
      rw [dist_comm a c, dist_comm p c] at htri
      linarith [show dist a c = dist c a from dist_comm a c]
    have hD_le : D ≤ dist c a :=
      (dist_mix_le_max a b c ht0.le ht1.le).trans (max_le le_rfl (by rw [dist_comm]; exact h1))
    refine ⟨D, Cut.edge (t := t) (m := 2) (n := 1) ht0 ht1 ?_ ?_⟩
    · have hnc_a := (not_collinear_mix hnc ht0.ne' ht1.ne).1
      have hap_le : dist a p ≤ D := by linarith
      have h_mid : mid3 (dist a p) (dist p c) (dist c a) = D := by
        rw [dist_comm p c]
        unfold mid3; simp only [min_def, max_def]
        split_ifs <;> linarith
      rw [← h_mid]
      exact cut_two hnc_a
    · refine cut_leaf_of_le hD_ge (by rw [dist_comm]) ?_ (Or.inr (Or.inl (dist_comm _ _)))
      rw [dist_comm]; change sa ≤ D; linarith
  · -- sa < sb < sc (scalene)
    let f1 : ℝ → ℝ := fun t => dist c (mix a b t)
    let lhs : ℝ → ℝ := fun t => mid3 sb (t * sc) (f1 t)
    let rhs : ℝ → ℝ := fun t => max (max sa ((1 - t) * sc)) (f1 t)
    let g : ℝ → ℝ := fun t => rhs t - lhs t
    have hf1_cont : Continuous f1 := by
      have hmix : Continuous (fun t : ℝ => mix a b t) := by
        unfold mix; fun_prop
      exact continuous_const.dist hmix
    have hlhs_cont : Continuous lhs := by
      unfold lhs mid3
      fun_prop
    have hrhs_cont : Continuous rhs := by
      unfold rhs
      fun_prop
    have hg_cont : Continuous g := hrhs_cont.sub hlhs_cont
    have hg0 : g 0 = sc - sb := by
      have hm0 : mix a b 0 = a := by unfold mix; simp
      have hf0 : f1 0 = sb := by dsimp [f1]; rw [hm0]
      have hl0 : lhs 0 = sb := by
        dsimp [lhs]; rw [hf0, zero_mul]
        exact mid3_of_perm (by linarith) le_rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      have hr0 : rhs 0 = sc := by
        dsimp [rhs]; rw [hf0, sub_zero, one_mul]
        simp only [max_def]; split_ifs <;> linarith
      dsimp [g]; linarith
    have hg1 : g 1 = sa - sb := by
      have hm1 : mix a b 1 = b := by unfold mix; simp
      have hf1 : f1 1 = sa := by dsimp [f1]; rw [hm1, dist_comm]
      have hl1 : lhs 1 = sb := by
        dsimp [lhs]; rw [hf1, one_mul]
        exact mid3_of_perm h1 h2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      have hr1 : rhs 1 = sa := by
        dsimp [rhs]; rw [hf1, sub_self, zero_mul]
        simp only [max_def]; split_ifs <;> linarith
      dsimp [g]; linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨by linarith, by linarith⟩
    obtain ⟨t, ht_icc, hgt⟩ := intermediate_value_Icc' (by norm_num) hg_cont.continuousOn h0_mem
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht_icc.1 with rfl | hlt
      · exfalso; linarith
      · exact hlt
    have ht1 : t < 1 := by
      rcases eq_or_lt_of_le ht_icc.2 with rfl | hlt
      · exfalso; linarith
      · exact hlt
    let D : ℝ := lhs t
    have hD_eq : rhs t = D := by dsimp [g, D] at hgt ⊢; linarith
    refine ⟨D, Cut.edge (t := t) (m := 2) (n := 1) ht0 ht1 ?_ ?_⟩
    · have hnc_a := (not_collinear_mix hnc ht0.ne' ht1.ne).1
      have h_ap : dist a (mix a b t) = t * sc := dist_mix_left _ _ ht0.le
      have h_pc : dist (mix a b t) c = f1 t := dist_comm _ _
      have h_ca : dist c a = sb := rfl
      have h_mid : mid3 (dist a (mix a b t)) (dist (mix a b t) c) (dist c a) = D := by
        rw [h_ap, h_pc, h_ca, mid3_comm23, mid3_comm12]
      rw [← h_mid]
      exact cut_two hnc_a
    · have h_bp : dist b (mix a b t) = (1 - t) * sc := dist_mix_right _ _ ht1.le
      have h_pc : dist (mix a b t) c = f1 t := dist_comm _ _
      have h_bc : dist b c = sa := rfl
      have h1_le : dist b (mix a b t) ≤ D := by
        rw [h_bp, ← hD_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
      have h2_le : dist (mix a b t) c ≤ D := by
        rw [h_pc, ← hD_eq]; exact le_max_right _ _
      have h3_le : dist c b ≤ D := by
        rw [dist_comm, h_bc, ← hD_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
      refine cut_leaf_of_le h1_le h2_le h3_le ?_
      have hmax : max (max sa ((1 - t) * sc)) (f1 t) = D := hD_eq
      rcases max_choice (max sa ((1 - t) * sc)) (f1 t) with h_l | h_r
      · rw [h_l] at hmax
        rcases max_choice sa ((1 - t) * sc) with h_ll | h_lr
        · rw [h_ll] at hmax; exact Or.inr (Or.inr (by rw [dist_comm]; exact hmax))
        · rw [h_lr] at hmax; exact Or.inl (by rw [h_bp]; exact hmax)
      · rw [h_r] at hmax; exact Or.inr (Or.inl (by rw [h_pc]; exact hmax))

lemma cut_parallelogram (D : ℝ) (p u v : ℂ) (hu : ‖u‖ = D) (hv : ‖v‖ ≤ D)
    (huv : ‖v‖ ^ 2 ≤ 2 * inner ℝ u v) :
    ∀ k : ℕ, 0 < k → Cut D [p, p + u, p + u + v, p + v] (2 * k) := by
  intro k hk
  induction k generalizing p v with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hk0 | hk_pos
    · -- Base case k = 0, so k + 1 = 1
      cases hk0.symm
      rw [zero_add, mul_one]
      have hdiag : ‖u - v‖ ≤ D := by
        have hD0 : 0 ≤ D := hu ▸ norm_nonneg u
        rw [← sq_le_sq₀ (norm_nonneg _) hD0, norm_sub_sq_real, hu]
        linarith
      refine Cut.diagonal (m := 1) (n := 1) ?_ ?_
      · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inl ?_)
        · rw [dist_eq_norm, show p - (p + u) = -u by ring, norm_neg, hu]
        · rw [dist_eq_norm, show (p + u) - (p + v) = u - v by ring]; exact hdiag
        · rw [dist_eq_norm, show (p + v) - p = v by ring]; exact hv
        · rw [dist_eq_norm, show p - (p + u) = -u by ring, norm_neg, hu]
      · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inl ?_)
        · rw [dist_eq_norm, show (p + u + v) - (p + v) = u by ring, hu]
        · rw [dist_eq_norm, show (p + v) - (p + u) = -(u - v) by ring, norm_neg]; exact hdiag
        · rw [dist_eq_norm, show (p + u) - (p + u + v) = -v by ring, norm_neg]; exact hv
        · rw [dist_eq_norm, show (p + u + v) - (p + v) = u by ring, hu]
    · -- Inductive step k ≥ 1
      let t : ℝ := 1 / ((k : ℝ) + 1)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by
        dsimp only [t]
        rw [one_div]
        exact inv_lt_one_of_one_lt₀ (by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          linarith)
      have hmix1 : mix (p + u) (p + u + v) t = p + u + t • v := by
        rw [mix_eq_smul]; congr 1
        rw [show (p + u + v) - (p + u) = v by ring]
      have hmix2 : mix p (p + v) t = p + t • v := by
        rw [mix_eq_smul]; congr 1; ring
      have hv1 : ‖t • v‖ ≤ D := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        nlinarith [norm_nonneg v]
      have huv1 : ‖t • v‖ ^ 2 ≤ 2 * inner ℝ u (t • v) := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_pow, real_inner_smul_right]
        have ht_sq : t ^ 2 ≤ t := by nlinarith
        have h1 : t ^ 2 * ‖v‖ ^ 2 ≤ t * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ht_sq (sq_nonneg _)
        have h2 : t * ‖v‖ ^ 2 ≤ t * (2 * inner ℝ u v) :=
          mul_le_mul_of_nonneg_left huv ht0.le
        linarith
      have h1_cut : Cut D [p, p + u, p + u + t • v, p + t • v] 2 := by
        have hdiag : ‖u - t • v‖ ≤ D := by
          have hD0 : 0 ≤ D := hu ▸ norm_nonneg u
          rw [← sq_le_sq₀ (norm_nonneg _) hD0, norm_sub_sq_real, hu]
          linarith
        refine Cut.diagonal (m := 1) (n := 1) ?_ ?_
        · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inl ?_)
          · rw [dist_eq_norm, show p - (p + u) = -u by ring, norm_neg, hu]
          · rw [dist_eq_norm, show (p + u) - (p + t • v) = u - t • v by ring]; exact hdiag
          · rw [dist_eq_norm, show (p + t • v) - p = t • v by ring]; exact hv1
          · rw [dist_eq_norm, show p - (p + u) = -u by ring, norm_neg, hu]
        · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inl ?_)
          · rw [dist_eq_norm, show (p + u + t • v) - (p + t • v) = u by ring, hu]
          · rw [dist_eq_norm, show (p + t • v) - (p + u) = -(u - t • v) by ring, norm_neg]; exact hdiag
          · rw [dist_eq_norm, show (p + u) - (p + u + t • v) = -(t • v) by ring, norm_neg]; exact hv1
          · rw [dist_eq_norm, show (p + u + t • v) - (p + t • v) = u by ring, hu]
      have hv2 : ‖(1 - t) • v‖ ≤ D := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [norm_nonneg v]
      have huv2 : ‖(1 - t) • v‖ ^ 2 ≤ 2 * inner ℝ u ((1 - t) • v) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, real_inner_smul_right]
        have ht_sq : (1 - t) ^ 2 ≤ 1 - t := by nlinarith
        have h1 : (1 - t) ^ 2 * ‖v‖ ^ 2 ≤ (1 - t) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ht_sq (sq_nonneg _)
        have h2 : (1 - t) * ‖v‖ ^ 2 ≤ (1 - t) * (2 * inner ℝ u v) :=
          mul_le_mul_of_nonneg_left huv (by linarith)
        linarith
      have h2_cut := ih (p + t • v) ((1 - t) • v) hv2 huv2 hk_pos
      have hp_eq1 : (p + t • v) + u = p + u + t • v := by abel
      have hp_eq2 : p + u + t • v + (1 - t) • v = p + u + v := by
        simp only [Complex.real_smul]; push_cast; ring
      have hp_eq3 : (p + t • v) + (1 - t) • v = p + v := by
        rw [add_assoc, ← add_smul]; simp
      rw [hp_eq1, hp_eq2, hp_eq3] at h2_cut
      rw [show 2 * (k + 1) = 2 + 2 * k by omega]
      refine Cut.across (t := t) (s := t) (m := 2) (n := 2 * k) ht0 ht1 ht0 ht1 ?_ ?_
      · rw [hmix1, hmix2]; exact h1_cut
      · rw [hmix1, hmix2]; exact h2_cut

lemma cut_n_ordered {a b c : ℂ} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ))
    (h1 : dist b c ≤ dist c a) (h2 : dist c a ≤ dist a b) :
    ∀ n : ℕ, 0 < n → ∃ D : ℝ, Cut D [a, b, c] n := by
  intro n hn
  rcases Nat.lt_trichotomy n 3 with hlt3 | rfl | hgt3
  · have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · refine ⟨dist a b, cut_leaf_of_le le_rfl (by rw [show dist b c = dist b c from rfl]; exact h1.trans h2) h2 (Or.inl rfl)⟩
    · exact ⟨dist c a, cut_two_ordered hnc h1 h2⟩
  · exact cut_three_ordered hnc h1 h2
  · let sa := dist b c
    let sb := dist c a
    let sc := dist a b
    have hpos := not_collinear_dist_pos hnc
    have hsa : 0 < sa := hpos.2.1
    have hsb : 0 < sb := hpos.2.2
    have hsc : 0 < sc := hpos.1
    have hinner : 2 * inner ℝ (b - a) (c - a) = sc ^ 2 + sb ^ 2 - sa ^ 2 := by
      have hbc : ‖(b - a) - (c - a)‖ ^ 2 = ‖b - c‖ ^ 2 := by congr 1; ring
      rw [norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm b a] at hbc
      dsimp only [sa, sb, sc]
      linarith
    by_cases heven : n % 2 = 0
    · let k : ℕ := (n - 2) / 2
      have hk_pos : 0 < k := by omega
      have hn_eq : n = 1 + (1 + 2 * k) := by omega
      rw [hn_eq]
      let D : ℝ := sc / 2
      refine ⟨D, Cut.corner (t := 1 / 2) (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
      · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inr (Or.inl ?_))
        · rw [dist_mix_left _ _ (by norm_num)]
          dsimp only [D, sc]
          linarith [show dist c a = sb from rfl]
        · rw [dist_mix_mix _ _ _ (by norm_num)]
          dsimp only [D, sc]
          linarith
        · rw [dist_comm, dist_mix_left _ _ (by norm_num)]
          dsimp only [D, sc]
          linarith [show dist c b = sa from dist_comm c b]
        · rw [dist_mix_mix _ _ _ (by norm_num)]
          dsimp only [D, sc]
          ring
      · refine Cut.snip (t := 1 / 2) (by norm_num) (by norm_num) ?_ ?_
        · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inl ?_)
          · rw [dist_mix_right _ _ (by norm_num)]
            dsimp only [D, sc]
            linarith
          · rw [mix_symm a b (1 / 2), mix_symm c b (1 / 2),
              show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
              dist_mix_mix b a c (by norm_num), dist_comm a c]
            dsimp only [D, sc]
            linarith [show dist c a = sb from rfl]
          · rw [dist_comm, mix_symm c b (1 / 2), show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
              dist_mix_left _ _ (by norm_num)]
            dsimp only [D, sc]
            linarith [show dist b c = sa from rfl]
          · rw [dist_mix_right _ _ (by norm_num)]
            dsimp only [D, sc]
            ring
        · let u : ℂ := (1 / 2 : ℝ) • (b - a)
          let v : ℂ := (1 / 2 : ℝ) • (c - a)
          have h_m : mix a b (1 / 2) = a + u := by rw [mix_eq_smul]
          have h_ca : mix c a (1 / 2) = a + v := by
            rw [mix_symm, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mix_eq_smul]
          have h_cb : mix c b (1 / 2) = a + u + v := by
            unfold mix u v
            rw [Complex.real_smul, Complex.real_smul]
            push_cast
            ring
          rw [h_m, h_cb, h_ca]
          have hu_norm : ‖u‖ = D := by
            change ‖(1 / 2 : ℝ) • (b - a)‖ = D
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]
            dsimp only [D, sc]
            ring
          have hv_norm : ‖v‖ ≤ D := by
            change ‖(1 / 2 : ℝ) • (c - a)‖ ≤ D
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
            dsimp only [D, sc]
            linarith [show dist c a = sb from rfl]
          have huv_inner : ‖v‖ ^ 2 ≤ 2 * inner ℝ u v := by
            change ‖(1 / 2 : ℝ) • (c - a)‖ ^ 2 ≤ 2 * inner ℝ ((1 / 2 : ℝ) • (b - a)) ((1 / 2 : ℝ) • (c - a))
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, real_inner_smul_left,
              real_inner_smul_right, ← dist_eq_norm, show dist c a = sb from rfl]
            have hsq_le : sb ^ 2 ≤ sc ^ 2 + sb ^ 2 - sa ^ 2 := by
              have : sa ^ 2 ≤ sc ^ 2 := sq_le_sq' (by linarith) (h1.trans h2)
              linarith
            linarith
          exact cut_parallelogram D a u v hu_norm hv_norm huv_inner k hk_pos
    · -- Odd n ≥ 5
      let k : ℕ := (n - 3) / 2
      have hk_pos : 0 < k := by omega
      have hn_eq : n = 1 + (2 + 2 * k) := by omega
      rw [hn_eq]
      let lam : ℝ := sb / (sb + sc)
      have hlam0 : 0 < lam := div_pos hsb (by positivity)
      have hlam1 : lam < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      let D : ℝ := lam * sc
      have hD_eq : (1 - lam) * sb = D := by
        have hne : sb + sc ≠ 0 := by positivity
        dsimp [lam, D]
        field_simp
        ring
      refine ⟨D, Cut.corner (t := lam) (s := lam) hlam0 hlam1 hlam0 hlam1 ?_ ?_⟩
      · refine cut_leaf_of_le ?_ ?_ ?_ (Or.inr (Or.inl ?_))
        · rw [dist_mix_left _ _ hlam0.le, show dist c a = sb from rfl]
          exact mul_le_mul_of_nonneg_left h2 hlam0.le
        · rw [dist_mix_mix _ _ _ hlam0.le]
        · rw [dist_comm, dist_mix_left _ _ hlam0.le, dist_comm c b]
          exact mul_le_mul_of_nonneg_left (h1.trans h2) hlam0.le
        · rw [dist_mix_mix _ _ _ hlam0.le]
      · refine Cut.snip (t := lam) hlam0 hlam1 ?_ ?_
        · have h_m_symm : mix a b lam = mix b a (1 - lam) := mix_symm a b lam
          have h_cb_symm : mix c b lam = mix b c (1 - lam) := mix_symm c b lam
          have hnc_small : ¬ Collinear ℝ ({b, mix a b lam, mix c b lam} : Set ℂ) := by
            rw [h_m_symm, h_cb_symm]
            exact not_collinear_scale hnc (sub_ne_zero.mpr hlam1.ne')
          have h_mid : mid3 (dist b (mix a b lam)) (dist (mix a b lam) (mix c b lam)) (dist (mix c b lam) b) = D := by
            rw [h_m_symm, h_cb_symm, dist_mix_left b a (by linarith), dist_mix_mix b a c (by linarith),
              dist_comm (mix b c (1 - lam)) b, dist_mix_left b c (by linarith)]
            have hs1 : (1 - lam) * dist b c ≤ (1 - lam) * dist a c :=
              mul_le_mul_of_nonneg_left (by rw [dist_comm a c]; exact h1) (by linarith)
            have hs2 : (1 - lam) * dist a c ≤ (1 - lam) * dist b a :=
              mul_le_mul_of_nonneg_left (by rw [dist_comm a c, dist_comm b a]; exact h2) (by linarith)
            rw [mid3_of_perm hs1 hs2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))),
              dist_comm a c]
            exact hD_eq
          rw [← h_mid]
          exact cut_two hnc_small
        · let u : ℂ := lam • (b - a)
          let v : ℂ := (1 - lam) • (c - a)
          have h_m : mix a b lam = a + u := by rw [mix_eq_smul]
          have h_ca : mix c a lam = a + v := by
            rw [mix_symm, mix_eq_smul]
          have h_cb : mix c b lam = a + u + v := by
            unfold mix u v
            rw [Complex.real_smul, Complex.real_smul]
            push_cast
            ring
          rw [h_m, h_cb, h_ca]
          have hu_norm : ‖u‖ = D := by
            change ‖lam • (b - a)‖ = D
            rw [norm_smul, Real.norm_of_nonneg hlam0.le, ← dist_eq_norm, dist_comm]
          have hv_norm : ‖v‖ ≤ D := by
            change ‖(1 - lam) • (c - a)‖ ≤ D
            rw [norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
            exact hD_eq.le
          have huv_inner : ‖v‖ ^ 2 ≤ 2 * inner ℝ u v := by
            change ‖(1 - lam) • (c - a)‖ ^ 2 ≤ 2 * inner ℝ (lam • (b - a)) ((1 - lam) • (c - a))
            rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, real_inner_smul_left,
              real_inner_smul_right, ← dist_eq_norm, show dist c a = sb from rfl]
            have h_sq : ((1 - lam) * sb) ^ 2 = lam * (1 - lam) * (sb * sc) := by
              calc
                ((1 - lam) * sb) ^ 2 = D ^ 2 := by rw [hD_eq]
                _ = lam * (lam * sc) * sc := by dsimp [D]; ring
                _ = lam * D * sc := rfl
                _ = lam * ((1 - lam) * sb) * sc := by rw [← hD_eq]
                _ = lam * (1 - lam) * (sb * sc) := by ring
            rw [← mul_pow, h_sq]
            have hsb_sc : sb * sc ≤ sc ^ 2 + sb ^ 2 - sa ^ 2 := by
              have h_sa_sb : sa ^ 2 ≤ sb ^ 2 := sq_le_sq' (by linarith) h1
              have h_sb_sc : sb * sc ≤ sc ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h2 hsc.le
              linarith
            have h_nonneg : 0 ≤ lam * (1 - lam) := mul_nonneg hlam0.le (by linarith)
            nlinarith
          exact cut_parallelogram D a u v hu_norm hv_norm huv_inner k hk_pos

end OMA.S_mo_442003_proof

theorem OMA.solution : type_of% @OMA.S_mo_442003.main := by
  intro a b c hnc n hn
  obtain ⟨a', b', c', ⟨h1, h2⟩, hset, hcut, _⟩ :=
    OMA.S_mo_442003_proof.exists_perm_ordered a b c
  obtain ⟨D, hD⟩ :=
    OMA.S_mo_442003_proof.cut_n_ordered (hset.symm ▸ hnc) h1 h2 n hn
  exact ⟨D, hcut D n hD⟩
