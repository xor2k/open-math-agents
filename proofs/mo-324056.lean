import OMAStatements.S_mo_324056
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_324056_sol

open OMA.S_mo_324056

section Helpers

variable {F : Type} [Field F] [LinearOrder F] [IsOrderedRing F]

private lemma normSq_nonneg (p : F × F) : 0 ≤ normSq p :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma cauchy_schwarz_dot (a b : F × F) (ra rb : F)
    (hra : 0 ≤ ra) (hrb : 0 ≤ rb)
    (ha : ra * ra = normSq a) (hb : rb * rb = normSq b) :
    a.1 * b.1 + a.2 * b.2 ≤ ra * rb := by
  have h1 : 0 ≤ (ra * rb) * (ra * rb) - (a.1 * b.1 + a.2 * b.2) * (a.1 * b.1 + a.2 * b.2) := by
    have hsq : (ra * rb) * (ra * rb) - (a.1 * b.1 + a.2 * b.2) * (a.1 * b.1 + a.2 * b.2) =
        (a.1 * b.2 - a.2 * b.1) * (a.1 * b.2 - a.2 * b.1) := by
      have ha' : ra * ra = a.1 * a.1 + a.2 * a.2 := ha
      have hb' : rb * rb = b.1 * b.1 + b.2 * b.2 := hb
      calc (ra * rb) * (ra * rb) - (a.1 * b.1 + a.2 * b.2) * (a.1 * b.1 + a.2 * b.2)
          = (ra * ra) * (rb * rb) - (a.1 * b.1 + a.2 * b.2) * (a.1 * b.1 + a.2 * b.2) := by ring
        _ = (a.1 * a.1 + a.2 * a.2) * (b.1 * b.1 + b.2 * b.2) -
              (a.1 * b.1 + a.2 * b.2) * (a.1 * b.1 + a.2 * b.2) := by rw [ha', hb']
        _ = (a.1 * b.2 - a.2 * b.1) * (a.1 * b.2 - a.2 * b.1) := by ring
    rw [hsq]
    exact mul_self_nonneg _
  have hrab : 0 ≤ ra * rb := mul_nonneg hra hrb
  by_contra hlt
  have hlt' : ra * rb < a.1 * b.1 + a.2 * b.2 := lt_of_not_ge hlt
  have hpos : 0 < (a.1 * b.1 + a.2 * b.2) - ra * rb := sub_pos.mpr hlt'
  have hsum : 0 < (a.1 * b.1 + a.2 * b.2) + ra * rb := by linarith
  have hneg : (ra * rb) * (ra * rb) - (a.1 * b.1 + a.2 * b.2) * (a.1 * b.1 + a.2 * b.2) < 0 := by
    have heq : (ra * rb) * (ra * rb) - (a.1 * b.1 + a.2 * b.2) * (a.1 * b.1 + a.2 * b.2) =
        -(((a.1 * b.1 + a.2 * b.2) - ra * rb) * ((a.1 * b.1 + a.2 * b.2) + ra * rb)) := by ring
    rw [heq]
    exact neg_neg_of_pos (mul_pos hpos hsum)
  linarith

private lemma radius_sub_sq_le (p q : F × F) (rp rq : F)
    (hrp : 0 ≤ rp) (hrq : 0 ≤ rq)
    (hp : rp * rp = normSq p) (hq : rq * rq = normSq q) :
    (rp - rq) * (rp - rq) ≤ distSq p q := by
  have hcs := cauchy_schwarz_dot p q rp rq hrp hrq hp hq
  have hd : distSq p q - (rp - rq) * (rp - rq) = 2 * (rp * rq - (p.1 * q.1 + p.2 * q.2)) := by
    have hp' : rp * rp = p.1 * p.1 + p.2 * p.2 := hp
    have hq' : rq * rq = q.1 * q.1 + q.2 * q.2 := hq
    unfold distSq normSq
    linear_combination (-1 : F) * hp' - hq'
  linarith

private lemma radius_sub_bounds {p q : F × F} {rp rq ε : F}
    (hrp : 0 ≤ rp) (hrq : 0 ≤ rq) (hε : 0 < ε)
    (hp : rp * rp = normSq p) (hq : rq * rq = normSq q)
    (hdist : distSq p q < ε * ε) :
    rq - ε < rp ∧ rp < rq + ε := by
  have hle : (rp - rq) * (rp - rq) < ε * ε :=
    lt_of_le_of_lt (radius_sub_sq_le p q rp rq hrp hrq hp hq) hdist
  constructor
  · by_contra hle1
    have hle1' : rp ≤ rq - ε := le_of_not_gt hle1
    have h1 : ε ≤ rq - rp := by linarith
    have h2 : ε * ε ≤ (rq - rp) * (rq - rp) := mul_self_le_mul_self hε.le h1
    have h3 : (rq - rp) * (rq - rp) = (rp - rq) * (rp - rq) := by ring
    linarith
  · by_contra hle2
    have hle2' : rq + ε ≤ rp := le_of_not_gt hle2
    have h1 : ε ≤ rp - rq := by linarith
    have h2 : ε * ε ≤ (rp - rq) * (rp - rq) := mul_self_le_mul_self hε.le h1
    linarith

private lemma sq_lt_sq_pos {a b : F} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_contra hle
  have hle' : b ≤ a := le_of_not_gt hle
  have := mul_self_le_mul_self hb hle'
  linarith

private lemma distSq_triangle_le (u w z : F × F) (duw dwz : F)
    (h1 : 0 ≤ duw) (h2 : 0 ≤ dwz)
    (huw : duw * duw = distSq u w) (hwz : dwz * dwz = distSq w z) :
    distSq u z ≤ (duw + dwz) * (duw + dwz) := by
  have hcs := cauchy_schwarz_dot (u.1 - w.1, u.2 - w.2) (w.1 - z.1, w.2 - z.2) duw dwz h1 h2 huw hwz
  have heq : (duw + dwz) * (duw + dwz) - distSq u z =
      2 * (duw * dwz - ((u.1 - w.1) * (w.1 - z.1) + (u.2 - w.2) * (w.2 - z.2))) := by
    have huw' : duw * duw = (u.1 - w.1) * (u.1 - w.1) + (u.2 - w.2) * (u.2 - w.2) := huw
    have hwz' : dwz * dwz = (w.1 - z.1) * (w.1 - z.1) + (w.2 - z.2) * (w.2 - z.2) := hwz
    unfold distSq normSq
    linear_combination huw' + hwz'
  dsimp only at hcs
  linarith

private lemma openDisk_isPlaneOpen
    (hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
    (z : F × F) (δ : F) (hδ : 0 < δ) : IsPlaneOpen (openDisk z δ) := by
  intro w hw
  rcases hsqrt (distSq w z) (normSq_nonneg _) with ⟨dw, hdw0, hdw2⟩
  have hwlt : dw * dw < δ * δ := by rw [hdw2]; exact hw
  have hdw_lt : dw < δ := sq_lt_sq_pos hδ.le hwlt
  refine ⟨δ - dw, sub_pos.mpr hdw_lt, ?_⟩
  intro u hu
  rcases hsqrt (distSq u w) (normSq_nonneg _) with ⟨duw, hduw0, hduw2⟩
  have hult : duw * duw < (δ - dw) * (δ - dw) := by rw [hduw2]; exact hu
  have hduw_lt : duw < δ - dw := sq_lt_sq_pos (sub_pos.mpr hdw_lt).le hult
  have hsum_lt : duw + dw < δ := by linarith
  have hsum_nonneg : 0 ≤ duw + dw := add_nonneg hduw0 hdw0
  have hsq_lt : (duw + dw) * (duw + dw) < δ * δ :=
    mul_self_lt_mul_self hsum_nonneg hsum_lt
  exact lt_of_le_of_lt (distSq_triangle_le u w z duw dw hduw0 hdw0 hduw2 hdw2) hsq_lt

private lemma isPlaneOpen_inter {U V : Set (F × F)}
    (hU : IsPlaneOpen U) (hV : IsPlaneOpen V) : IsPlaneOpen (U ∩ V) := by
  intro w ⟨hwU, hwV⟩
  rcases hU w hwU with ⟨ε₁, hε₁, hsub₁⟩
  rcases hV w hwV with ⟨ε₂, hε₂, hsub₂⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro u hu
  have hmin : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hle1 : min ε₁ ε₂ * min ε₁ ε₂ ≤ ε₁ * ε₁ :=
    mul_self_le_mul_self hmin.le (min_le_left _ _)
  have hle2 : min ε₁ ε₂ * min ε₁ ε₂ ≤ ε₂ * ε₂ :=
    mul_self_le_mul_self hmin.le (min_le_right _ _)
  exact ⟨hsub₁ (lt_of_lt_of_le hu hle1), hsub₂ (lt_of_lt_of_le hu hle2)⟩

private lemma normSq_circleArcPt (z : F × F) (R r₀ t : F)
    (hR : R ≠ 0) (hz : normSq z = R * R) :
    normSq (circleArcPt z R r₀ t) = r₀ * r₀ := by
  unfold normSq at hz
  unfold circleArcPt normSq
  field_simp
  linear_combination r₀^2*(1+t^2)^2 * hz

private lemma distSq_circleArcPt_z (z : F × F) (R r₀ t : F)
    (hR : R ≠ 0) (hz : normSq z = R * R) :
    distSq (circleArcPt z R r₀ t) z =
      (r₀ - R) * (r₀ - R) + 4 * r₀ * R * (t * t / (1 + t * t)) := by
  unfold normSq at hz
  unfold circleArcPt distSq normSq
  field_simp
  linear_combination (r₀^2*(1+t^2)^2 - 2*r₀*R*(1+t^2)*(1-t^2) + R^2*(1+t^2)^2) * hz

private lemma distSq_circleArcPt_chord (z : F × F) (R r₀ t₀ : F)
    (hR : R ≠ 0) (hz : normSq z = R * R) :
    distSq (circleArcPt z R r₀ t₀) (circleArcPt z R r₀ (-t₀)) =
      16 * (r₀ * r₀) * (t₀ * t₀) / ((1 + t₀ * t₀) * (1 + t₀ * t₀)) := by
  unfold normSq at hz
  unfold circleArcPt distSq normSq
  have h1 : 1 + -t₀ * -t₀ = 1 + t₀ * t₀ := by ring
  have h2 : 1 - -t₀ * -t₀ = 1 - t₀ * t₀ := by ring
  rw [h1, h2]
  field_simp
  linear_combination 16 * r₀^2 * t₀^2 * hz

private lemma part1
    (hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
    (K : Set (F × F)) (hrot : IsRotInv K)
    (z : F × F) (R δ : F)
    (hR : 0 < R) (hz : normSq z = R * R) (hb : IsBoundaryPt K z)
    (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∃ r₀ t₀ : F, 0 < r₀ ∧ 0 < t₀ ∧
      (∀ t : F, -t₀ ≤ t → t ≤ t₀ →
        circleArcPt z R r₀ t ∈ openDisk z δ \ K) ∧
      δ * δ < distSq (circleArcPt z R r₀ t₀) (circleArcPt z R r₀ (-t₀)) := by
  have hε : 0 < δ / 16 := by positivity
  rcases (hb (δ / 16) hε).2 with ⟨w, hw_disk, hw_nK⟩
  rcases hsqrt (normSq w) (normSq_nonneg w) with ⟨r₀, hr₀_nonneg, hr₀_sq⟩
  have hr₀_bounds := radius_sub_bounds hr₀_nonneg hR.le hε hr₀_sq hz.symm hw_disk
  have hr₀_gt : 15 * R / 16 < r₀ := by linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_lt : r₀ < 17 * R / 16 := by linarith
  have hdiff_sq : (r₀ - R) * (r₀ - R) < (δ / 16) * (δ / 16) := by
    have h1 : r₀ - R < δ / 16 := by linarith
    have h2 : -(δ / 16) < r₀ - R := by linarith
    nlinarith
  obtain ⟨c₀, hc₀def⟩ : ∃ c : F, c = 3 * (δ * δ) / (16 * (R * R)) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by rw [hc₀def]; positivity
  have hc₀_le : c₀ ≤ 3 / 16 := by
    rw [hc₀def]
    have hδ2 : δ * δ ≤ R * R := mul_self_le_mul_self hδ.le hδR
    have hR2 : 0 < 16 * (R * R) := by positivity
    rw [div_le_div_iff₀ hR2 (by norm_num)]
    linarith
  have h1mc₀_pos : 0 < 1 - c₀ := by linarith
  have h1mc₀_ne : 1 - c₀ ≠ 0 := h1mc₀_pos.ne'
  have hc₀_div_pos : 0 < c₀ / (1 - c₀) := div_pos hc₀_pos h1mc₀_pos
  rcases hsqrt (c₀ / (1 - c₀)) hc₀_div_pos.le with ⟨t₀, ht₀_nonneg, ht₀_sq⟩
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ht₀_sq
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (Ne.symm ht₀_ne)
  have h1pt₀ : 1 + t₀ * t₀ = 1 / (1 - c₀) := by
    rw [ht₀_sq]
    field_simp
    ring
  have ht₀_frac : t₀ * t₀ / (1 + t₀ * t₀) = c₀ := by
    rw [h1pt₀, ht₀_sq]
    field_simp
  refine ⟨r₀, t₀, hr₀_pos, ht₀_pos, ?_, ?_⟩
  · intro t ht1 ht2
    have ht_sq_le : t * t ≤ t₀ * t₀ := by nlinarith
    have h1pt_pos : 0 < 1 + t * t := add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg t)
    have h1pt₀_pos : 0 < 1 + t₀ * t₀ := add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg t₀)
    have hfrac_le : t * t / (1 + t * t) ≤ c₀ := by
      rw [← ht₀_frac, div_le_div_iff₀ h1pt_pos h1pt₀_pos]
      nlinarith
    have hdist_eq := distSq_circleArcPt_z z R r₀ t hR.ne' hz
    have h4rR_nonneg : 0 ≤ 4 * r₀ * R := by positivity
    have hterm_le : 4 * r₀ * R * (t * t / (1 + t * t)) ≤ 4 * r₀ * R * c₀ :=
      mul_le_mul_of_nonneg_left hfrac_le h4rR_nonneg
    have h4rRc₀_lt : 4 * r₀ * R * c₀ < 51 / 64 * (δ * δ) := by
      have h1 : 4 * r₀ * R * c₀ < 4 * (17 * R / 16) * R * c₀ := by
        have hc₀R_pos : 0 < 4 * R * c₀ := by positivity
        have := mul_lt_mul_of_pos_right hr₀_lt hc₀R_pos
        calc 4 * r₀ * R * c₀ = r₀ * (4 * R * c₀) := by ring
          _ < (17 * R / 16) * (4 * R * c₀) := this
          _ = 4 * (17 * R / 16) * R * c₀ := by ring
      have h2 : 4 * (17 * R / 16) * R * c₀ = 51 / 64 * (δ * δ) := by
        rw [hc₀def]
        field_simp
        ring
      linarith
    have h_in_disk : circleArcPt z R r₀ t ∈ openDisk z δ := by
      change distSq (circleArcPt z R r₀ t) z < δ * δ
      rw [hdist_eq]
      have h256 : (δ / 16) * (δ / 16) = 1 / 256 * (δ * δ) := by ring
      have hδ2 : 0 < δ * δ := by positivity
      linarith
    have h_not_K : circleArcPt z R r₀ t ∉ K := by
      intro hmem
      have hnorm : normSq (circleArcPt z R r₀ t) = normSq w := by
        rw [normSq_circleArcPt z R r₀ t hR.ne' hz, hr₀_sq]
      exact hw_nK (hrot (circleArcPt z R r₀ t) w hnorm hmem)
    exact ⟨h_in_disk, h_not_K⟩
  · have hchord := distSq_circleArcPt_chord z R r₀ t₀ hR.ne' hz
    have hchord_simp : 16 * (r₀ * r₀) * (t₀ * t₀) / ((1 + t₀ * t₀) * (1 + t₀ * t₀)) =
        16 * (r₀ * r₀) * c₀ * (1 - c₀) := by
      rw [h1pt₀, ht₀_sq]
      field_simp
    rw [hchord, hchord_simp]
    have hr₀_sq_gt : (15 * R / 16) * (15 * R / 16) < r₀ * r₀ :=
      mul_self_lt_mul_self (by positivity) hr₀_gt
    have h1mc₀_ge : 13 / 16 ≤ 1 - c₀ := by linarith
    have hc₀_pos' : 0 < 16 * c₀ * (1 - c₀) := by positivity
    have h1 : 16 * ((15 * R / 16) * (15 * R / 16)) * c₀ * (1 - c₀) <
        16 * (r₀ * r₀) * c₀ * (1 - c₀) := by
      have := mul_lt_mul_of_pos_right hr₀_sq_gt hc₀_pos'
      calc 16 * ((15 * R / 16) * (15 * R / 16)) * c₀ * (1 - c₀)
          = ((15 * R / 16) * (15 * R / 16)) * (16 * c₀ * (1 - c₀)) := by ring
        _ < (r₀ * r₀) * (16 * c₀ * (1 - c₀)) := this
        _ = 16 * (r₀ * r₀) * c₀ * (1 - c₀) := by ring
    have h2 : 16 * ((15 * R / 16) * (15 * R / 16)) * c₀ * (1 - c₀) =
        (675 / 256) * (δ * δ) * (1 - c₀) := by
      rw [hc₀def]
      field_simp
      ring
    have h3 : (675 / 256) * (δ * δ) * (13 / 16) ≤ (675 / 256) * (δ * δ) * (1 - c₀) := by
      have hpos : 0 ≤ (675 / 256 : F) * (δ * δ) := by positivity
      exact mul_le_mul_of_nonneg_left h1mc₀_ge hpos
    have h4 : δ * δ < (675 / 256) * (δ * δ) * (13 / 16) := by
      have hδ2 : 0 < δ * δ := by positivity
      linarith
    linarith

private lemma part2
    (hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
    (K : Set (F × F)) (hrot : IsRotInv K) (hopen : IsPlaneOpen Kᶜ)
    (cap : AnalyticCapData F) (z : F × F) (R δ : F)
    (hR : 0 < R) (hz : normSq z = R * R) (hb : IsBoundaryPt K z)
    (hδ : 0 < δ) (hδR : δ ≤ R) :
    δ / 4 ≤ cap.α (openDisk z δ \ K) ∧
      cap.α (openDisk z δ \ planeInterior K) / cap.α (openDisk z δ \ K) ≤ 4 := by
  rcases part1 hsqrt K hrot z R δ hR hz hb hδ hδR with
    ⟨r₀, t₀, hr₀, ht₀, harc_sub, hchord_gt⟩
  have harc_le := cap.gamma_arc_ge z R r₀ t₀ δ hR hr₀ ht₀ hδ hchord_gt.le
  have harc_subset : {w : F × F | ∃ t : F, -t₀ ≤ t ∧ t ≤ t₀ ∧ w = circleArcPt z R r₀ t}
      ⊆ openDisk z δ \ K := by
    rintro w ⟨t, ht1, ht2, hw⟩
    rw [hw]
    exact harc_sub t ht1 ht2
  have hγ_le : δ / 4 ≤ cap.γ (openDisk z δ \ K) :=
    le_trans harc_le (cap.gamma_mono harc_subset)
  have hdiff_open : IsPlaneOpen (openDisk z δ \ K) :=
    isPlaneOpen_inter (openDisk_isPlaneOpen hsqrt z δ hδ) hopen
  have hα_eq : cap.α (openDisk z δ \ K) = cap.γ (openDisk z δ \ K) :=
    cap.alpha_eq_gamma_open (openDisk z δ \ K) hdiff_open
  have hα_ge : δ / 4 ≤ cap.α (openDisk z δ \ K) := by
    rw [hα_eq]
    exact hγ_le
  refine ⟨hα_ge, ?_⟩
  have hα_le : cap.α (openDisk z δ \ planeInterior K) ≤ δ := by
    have hsub : openDisk z δ \ planeInterior K ⊆ openDisk z δ := fun _ h => h.1
    exact le_trans (cap.alpha_mono hsub) (cap.alpha_disk_le z δ hδ)
  have hα_pos : 0 < cap.α (openDisk z δ \ K) := by linarith
  rw [div_le_iff₀ hα_pos]
  linarith

private lemma part3
    (hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
    (K : Set (F × F)) (hrot : IsRotInv K)
    (δ : F) (hδ : 0 < δ) :
    (∃ r₀ : F, δ / 2 < r₀ ∧ r₀ < δ ∧
      ∀ w : F × F, normSq w = r₀ * r₀ → w ∈ openDisk (0, 0) δ \ K) ∨
    (∀ w : F × F, (δ / 2) * (δ / 2) < normSq w → normSq w < δ * δ →
      w ∈ planeInterior K) := by
  by_cases h : ∀ w : F × F, (δ / 2) * (δ / 2) < normSq w → normSq w < δ * δ →
      w ∈ planeInterior K
  · exact Or.inr h
  · left
    simp only [not_forall] at h
    rcases h with ⟨w₀, hw₀_lo, hw₀_hi, hw₀_nint⟩
    rcases hsqrt (normSq w₀) (normSq_nonneg w₀) with ⟨rw₀, hrw₀_nonneg, hrw₀_sq⟩
    have hrw₀_lo : δ / 2 < rw₀ := by
      have h1 : (δ / 2) * (δ / 2) < rw₀ * rw₀ := by rw [hrw₀_sq]; exact hw₀_lo
      exact sq_lt_sq_pos hrw₀_nonneg h1
    have hrw₀_hi : rw₀ < δ := by
      have h1 : rw₀ * rw₀ < δ * δ := by rw [hrw₀_sq]; exact hw₀_hi
      exact sq_lt_sq_pos hδ.le h1
    obtain ⟨ε, hεdef⟩ : ∃ e : F, e = min (rw₀ - δ / 2) (δ - rw₀) := ⟨_, rfl⟩
    have hε : 0 < ε := by
      rw [hεdef]; exact lt_min (sub_pos.mpr hrw₀_lo) (sub_pos.mpr hrw₀_hi)
    have hex : ∃ w ∈ openDisk w₀ ε, w ∉ K := by
      by_contra hno
      apply hw₀_nint
      refine ⟨ε, hε, ?_⟩
      intro u hu
      by_contra huK
      exact hno ⟨u, hu, huK⟩
    rcases hex with ⟨w, hw_disk, hw_nK⟩
    rcases hsqrt (normSq w) (normSq_nonneg w) with ⟨r₀, hr₀_nonneg, hr₀_sq⟩
    have hr₀_bds := radius_sub_bounds hr₀_nonneg hrw₀_nonneg hε hr₀_sq hrw₀_sq hw_disk
    have hε1 : ε ≤ rw₀ - δ / 2 := by rw [hεdef]; exact min_le_left _ _
    have hε2 : ε ≤ δ - rw₀ := by rw [hεdef]; exact min_le_right _ _
    have hr₀_lo : δ / 2 < r₀ := by linarith [hr₀_bds.1]
    have hr₀_hi : r₀ < δ := by linarith [hr₀_bds.2]
    refine ⟨r₀, hr₀_lo, hr₀_hi, ?_⟩
    intro v hv
    have hr₀_pos : 0 < r₀ := by linarith
    have hdist0 : distSq v (0, 0) = normSq v := by
      unfold distSq normSq
      ring
    have hv_disk : v ∈ openDisk (0, 0) δ := by
      change distSq v (0, 0) < δ * δ
      rw [hdist0, hv]
      exact mul_self_lt_mul_self hr₀_pos.le hr₀_hi
    have hv_nK : v ∉ K := by
      intro hvK
      have hnorm : normSq v = normSq w := by rw [hv, hr₀_sq]
      exact hw_nK (hrot v w hnorm hvK)
    exact ⟨hv_disk, hv_nK⟩

end Helpers

end OMA.S_mo_324056_sol

theorem OMA.solution : type_of% @OMA.S_mo_324056.main := by
  intro F _ _ _ hsqrt K hrot hopen
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.S_mo_324056_sol.part1 hsqrt K hrot
  · exact OMA.S_mo_324056_sol.part2 hsqrt K hrot hopen
  · exact OMA.S_mo_324056_sol.part3 hsqrt K hrot
