import OMAStatements.S_mo_167671
import Mathlib

open OMA.S_mo_167671
open Set

private lemma horizontal_le {p u q r : ℝ × ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hu : u.1 ^ 2 + u.2 ^ 2 = s ^ 2)
    (hq : q ∈ RotSquare p u) (hr : r ∈ RotSquare p u) :
    r.1 - q.1 ≤ 2 * s := by
  obtain ⟨a, b, ha₀, ha₁, hb₀, hb₁, rfl⟩ := hq
  obtain ⟨c, d, hc₀, hc₁, hd₀, hd₁, rfl⟩ := hr
  have hx : |u.1| ≤ s := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.2]) hs
  have hy : |u.2| ≤ s := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.1]) hs
  have hac : |c - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd : |b - d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change (p.1 + c * u.1 - d * u.2) - (p.1 + a * u.1 - b * u.2) ≤ 2 * s
  calc
    _ = (c - a) * u.1 + (b - d) * u.2 := by ring
    _ ≤ |(c - a) * u.1| + |(b - d) * u.2| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ 2 * s := by
      rw [abs_mul, abs_mul, two_mul]
      exact add_le_add
        (by simpa using mul_le_mul hac hx (abs_nonneg _) zero_le_one)
        (by simpa using mul_le_mul hbd hy (abs_nonneg _) zero_le_one)

private lemma horizontal_le_minOutSide {F : Set (ℝ × ℝ)} (hF : IsSquareBounded F)
    {q r : ℝ × ℝ} (hq : q ∈ F) (hr : r ∈ F) :
    r.1 - q.1 ≤ 2 * minOutSide F := by
  suffices (r.1 - q.1) / 2 ≤ minOutSide F by linarith
  unfold minOutSide
  apply le_csInf
  · obtain ⟨p, u, hsub⟩ := hF
    exact ⟨√(u.1 ^ 2 + u.2 ^ 2), Real.sqrt_nonneg _, p, u,
      (Real.sq_sqrt (by positivity)).symm, hsub⟩
  · intro s hs
    obtain ⟨hs₀, p, u, hu, hsub⟩ := hs
    linarith [horizontal_le hs₀ hu (hsub hq) (hsub hr)]

private lemma square_le_of_strip {F : Set (ℝ × ℝ)} {M s : ℝ} (hM : 0 ≤ M)
    (hstrip : ∀ q ∈ F, 0 ≤ q.2 ∧ q.2 ≤ M)
    (hs : s ∈ {s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ,
      u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ RotSquare p u ⊆ F}) : s ≤ 2 * M := by
  obtain ⟨hs₀, p, u, hu, hsub⟩ := hs
  have hp := hstrip p (hsub ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp⟩)
  have he := hstrip (p.1 + u.1, p.2 + u.2)
    (hsub ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
  have hf := hstrip (p.1 - u.2, p.2 + u.1)
    (hsub ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
  change 0 ≤ p.2 + u.2 ∧ p.2 + u.2 ≤ M at he
  change 0 ≤ p.2 + u.1 ∧ p.2 + u.1 ≤ M at hf
  have hx : u.1 ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [hp.2, hf.1]) (by linarith [hp.1, hf.2])
  have hy : u.2 ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [hp.2, he.1]) (by linarith [hp.1, he.2])
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg M]) (by positivity)

private lemma maxInSide_le_of_strip {F : Set (ℝ × ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hstrip : ∀ q ∈ F, 0 ≤ q.2 ∧ q.2 ≤ M) (hF : F.Nonempty) :
    maxInSide F ≤ 2 * M := by
  unfold maxInSide
  refine csSup_le ?_ (fun _ hs => square_le_of_strip hM hstrip hs)
  obtain ⟨p, hp⟩ := hF
  refine ⟨0, le_rfl, p, (0, 0), by norm_num, ?_⟩
  rintro q ⟨a, b, _, _, _, _, rfl⟩
  simpa using hp

/-- In a sufficiently narrow wedge, a fat set has comparable horizontal coordinates. -/
private lemma horizontal_le_of_fat {F : Set (ℝ × ℝ)} {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (hscale : R * ε = 1 / 8)
    (hwedge : ∀ q ∈ F, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ ε * q.1)
    (hfat : IsRFat R F) {q r : ℝ × ℝ} (hq : q ∈ F) (hr : r ∈ F) :
    r.1 ≤ 2 * q.1 := by
  obtain ⟨hbounded, hfat⟩ := hfat
  have hmin : 0 ≤ minOutSide F := by
    linarith [horizontal_le_minOutSide hbounded hq hq]
  have hM : 0 ≤ ε * (q.1 + 2 * minOutSide F) :=
    mul_nonneg hε (by linarith [(hwedge q hq).1])
  have hstrip (z : ℝ × ℝ) (hz : z ∈ F) :
      0 ≤ z.2 ∧ z.2 ≤ ε * (q.1 + 2 * minOutSide F) := by
    obtain ⟨_, hy₀, hy₁⟩ := hwedge z hz
    have hx : z.1 ≤ q.1 + 2 * minOutSide F := by
      linarith [horizontal_le_minOutSide hbounded hq hz]
    exact ⟨hy₀, hy₁.trans (mul_le_mul_of_nonneg_left hx hε)⟩
  have hmul : R * maxInSide F ≤ (q.1 + 2 * minOutSide F) / 4 := calc
    _ ≤ R * (2 * (ε * (q.1 + 2 * minOutSide F))) :=
      mul_le_mul_of_nonneg_left (maxInSide_le_of_strip hM hstrip ⟨q, hq⟩) hR
    _ = 2 * (R * ε) * (q.1 + 2 * minOutSide F) := by ring
    _ = _ := by rw [hscale]; ring
  linarith [horizontal_le_minOutSide hbounded hq hr]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167671.main) := by
  classical
  rintro ⟨R, hR, hcover⟩
  have hRpos : 0 < R := by linarith
  let ε : ℝ := 1 / (8 * R)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hscale : R * ε = 1 / 8 := by
    dsimp [ε]
    field_simp
  have hεle : ε ≤ 1 := by
    linarith [le_mul_of_one_le_left hε.le hR, hscale]
  let C : Set (ℝ × ℝ) :=
    {q | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ ε * q.1}
  have hwedge (q : ℝ × ℝ) (hq : q ∈ C) : 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ ε * q.1 :=
    ⟨hq.1, hq.2.2⟩
  have hstrip (q : ℝ × ℝ) (hq : q ∈ C) : 0 ≤ q.2 ∧ q.2 ≤ ε :=
    ⟨hq.2.2.1, hq.2.2.2.trans (by simpa using mul_le_mul_of_nonneg_left hq.2.1 hε.le)⟩
  have hconvex : Convex ℝ C := by
    intro p hp q hq a b ha hb hab
    obtain ⟨hp₀, hp₁, hp₂, hp₃⟩ := hp
    obtain ⟨hq₀, hq₁, hq₂, hq₃⟩ := hq
    change 0 ≤ a * p.1 + b * q.1 ∧ a * p.1 + b * q.1 ≤ 1 ∧
      0 ≤ a * p.2 + b * q.2 ∧ a * p.2 + b * q.2 ≤ ε * (a * p.1 + b * q.1)
    refine ⟨add_nonneg (mul_nonneg ha hp₀) (mul_nonneg hb hq₀), ?_,
      add_nonneg (mul_nonneg ha hp₂) (mul_nonneg hb hq₂), ?_⟩
    · simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left hp₁ ha)
        (mul_le_mul_of_nonneg_left hq₁ hb)
    · nlinarith [mul_le_mul_of_nonneg_left hp₃ ha, mul_le_mul_of_nonneg_left hq₃ hb]
  have hbounded : IsSquareBounded C := by
    refine ⟨(0, 0), (1, 0), ?_⟩
    intro q hq
    exact ⟨q.1, q.2, hq.1, hq.2.1, (hstrip q hq).1, (hstrip q hq).2.trans hεle,
      by simp⟩
  have haxis {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : (x, 0) ∈ C :=
    ⟨hx₀, hx₁, le_rfl, mul_nonneg hε.le hx₀⟩
  have h0 := haxis (x := 0) le_rfl zero_le_one
  have h1 := haxis (x := 1) zero_le_one le_rfl
  have hsmall : ε / 2 ∈ {s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ,
      u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ RotSquare p u ⊆ C} := by
    refine ⟨by positivity, (1 / 2, 0), (ε / 2, 0), by simp, ?_⟩
    rintro q ⟨a, b, ha₀, ha₁, hb₀, hb₁, rfl⟩
    change (0 ≤ 1 / 2 + a * (ε / 2) - b * 0 ∧ 1 / 2 + a * (ε / 2) - b * 0 ≤ 1 ∧
      0 ≤ 0 + a * 0 + b * (ε / 2) ∧
      0 + a * 0 + b * (ε / 2) ≤ ε * (1 / 2 + a * (ε / 2) - b * 0))
    have ha : 0 ≤ a * (ε / 2) := by positivity
    have hε₂ : 0 ≤ ε / 2 := by positivity
    have hax := mul_le_mul_of_nonneg_right ha₁ hε₂
    have hby := mul_le_mul_of_nonneg_right hb₁ hε₂
    have hay := mul_nonneg hε.le ha
    have hb := mul_nonneg hb₀ hε₂
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hmaxpos : 0 < maxInSide C := by
    apply lt_of_lt_of_le (show 0 < ε / 2 by positivity)
    unfold maxInSide
    exact le_csSup ⟨2 * ε, fun _ hs => square_le_of_strip hε.le hstrip hs⟩ hsmall
  have hlarge : 1 / 2 ≤ minOutSide C := by
    have h := horizontal_le_minOutSide hbounded h0 h1
    change 1 - 0 ≤ 2 * minOutSide C at h
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (maxInSide_le_of_strip hε.le hstrip ⟨(0, 0), h0⟩) hRpos.le
  let k := (minOutSide C / maxInSide C) / R
  have hk : 1 ≤ k := by
    dsimp [k]
    rw [le_div_iff₀ hRpos, one_mul, le_div_iff₀ hmaxpos]
    linarith [show R * (2 * ε) = 2 * (R * ε) by ring]
  have hratio : minOutSide C / maxInSide C = k * R := by
    dsimp [k]
    rw [div_mul_cancel₀ _ hRpos.ne']
  obtain ⟨F, hF, hUnion⟩ := hcover k hk C hconvex hbounded hmaxpos hratio
  have hsub (i : Fin (Nat.ceil k)) : F i ⊆ C := by
    intro q hq
    rw [← hUnion]
    exact mem_iUnion.mpr ⟨i, hq⟩
  have hex (i : Fin (Nat.ceil k)) :
      ∃ d : ℝ, 0 < d ∧ ∀ q ∈ F i, 0 < q.1 → d ≤ q.1 := by
    by_cases h : ∃ r ∈ F i, 0 < r.1
    · obtain ⟨r, hr, hr₀⟩ := h
      refine ⟨r.1 / 2, by positivity, fun q hq _ => ?_⟩
      have hqr := horizontal_le_of_fat hRpos.le hε.le hscale
        (fun z hz => hwedge z (hsub i hz)) (hF i).2 hq hr
      linarith
    · exact ⟨1, zero_lt_one, fun q hq hq₀ => (h ⟨q, hq, hq₀⟩).elim⟩
  choose d hdpos hd using hex
  have hmem : (1, 0) ∈ ⋃ i, F i := hUnion.symm ▸ h1
  obtain ⟨i₀, _⟩ := mem_iUnion.mp hmem
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image d ⟨i₀, Finset.mem_univ _⟩
  let x := min (d j) 1 / 2
  have hx₀ : 0 < x := by dsimp [x]; exact half_pos (lt_min (hdpos j) zero_lt_one)
  have hx₁ : x ≤ 1 := by
    have h := min_le_right (d j) (1 : ℝ)
    dsimp [x]
    linarith
  have hxj : x < d j := by
    have h := min_le_left (d j) (1 : ℝ)
    dsimp [x]
    linarith [hdpos j]
  have hxmem : (x, 0) ∈ ⋃ i, F i := hUnion.symm ▸ haxis hx₀.le hx₁
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxmem
  exact (hxj.trans_le (hj i (Finset.mem_univ i))).not_ge (hd i (x, 0) hi hx₀)
