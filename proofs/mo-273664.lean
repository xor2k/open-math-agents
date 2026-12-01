import OMAStatements.S_mo_273664

open OMA.S_mo_273664

private lemma conic_endpoints (a h b e f c : ℝ) (m v : Pt) :
    (F a h b e f c (m.1 + v.1, m.2 + v.2) = 0 ∧
      F a h b e f c (m.1 - v.1, m.2 - v.2) = 0) ↔
    (2 * a * m.1 + 2 * h * m.2 + e) * v.1 +
      (2 * h * m.1 + 2 * b * m.2 + f) * v.2 = 0 ∧
      F a h b e f c m + a * v.1 ^ 2 + 2 * h * v.1 * v.2 + b * v.2 ^ 2 = 0 := by
  let oddPart := (2 * a * m.1 + 2 * h * m.2 + e) * v.1 +
    (2 * h * m.1 + 2 * b * m.2 + f) * v.2
  let evenPart := F a h b e f c m + a * v.1 ^ 2 + 2 * h * v.1 * v.2 + b * v.2 ^ 2
  have hplus : F a h b e f c (m.1 + v.1, m.2 + v.2) = evenPart + oddPart := by
    simp only [F, evenPart, oddPart]
    ring
  have hminus : F a h b e f c (m.1 - v.1, m.2 - v.2) = evenPart - oddPart := by
    simp only [F, evenPart, oddPart]
    ring
  change _ ↔ oddPart = 0 ∧ evenPart = 0
  rw [hplus, hminus]
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨by linarith only [hp, hm], by linarith only [hp, hm]⟩
  · rintro ⟨ho, he⟩
    simp [ho, he]

private lemma incidence_iff_meet (A B J G X : Pt) (h : det (sub J A) (sub G B) ≠ 0) :
    (det (sub X A) (sub J A) = 0 ∧ det (sub X B) (sub G B) = 0) ↔
      X = meet A B J G := by
  let U := sub J A
  let V := sub G B
  let W := sub B A
  let t := det W V / det U V
  change det (sub X A) U = 0 ∧ det (sub X B) V = 0 ↔
    X = (A.1 + t * U.1, A.2 + t * U.2)
  have ht : t * det U V = det W V := div_mul_cancel₀ _ h
  constructor
  · rintro ⟨hU, hV⟩
    have hW : det (sub X A) V = det W V := by
      calc
        det (sub X A) V = det (sub X B) V + det W V := by
          simp only [det, sub, W]
          ring
        _ = det W V := by rw [hV, zero_add]
    apply Prod.ext
    · change X.1 = A.1 + t * U.1
      apply mul_right_cancel₀ h
      change X.1 * det U V = (A.1 + t * U.1) * det U V
      simp only [det, sub, W] at hU hW ht ⊢
      linear_combination U.1 * hW - V.1 * hU - U.1 * ht
    · change X.2 = A.2 + t * U.2
      apply mul_right_cancel₀ h
      change X.2 * det U V = (A.2 + t * U.2) * det U V
      simp only [det, sub, W] at hU hW ht ⊢
      linear_combination U.2 * hW - V.2 * hU - U.2 * ht
  · rintro rfl
    constructor
    · simp only [det, sub]
      ring
    · simp only [det, sub, W] at ht ⊢
      linear_combination ht

theorem OMA.solution : type_of% @OMA.S_mo_273664.main := by
  intro a h b e f c d A B X _
  constructor
  · rintro ⟨J, G, hJ, hG, hdist, hdet, hA, hB⟩
    let m : Pt := ((J.1 + G.1) / 2, (J.2 + G.2) / 2)
    let v : Pt := ((J.1 - G.1) / 2, (J.2 - G.2) / 2)
    have hplus : (m.1 + v.1, m.2 + v.2) = J := by
      apply Prod.ext <;> dsimp [m, v] <;> ring
    have hminus : (m.1 - v.1, m.2 - v.2) = G := by
      apply Prod.ext <;> dsimp [m, v] <;> ring
    obtain ⟨hodd, heven⟩ := (conic_endpoints a h b e f c m v).mp (by
      rw [hplus, hminus]
      exact ⟨hJ, hG⟩)
    refine ⟨m, v, ?_, hodd, heven, ?_⟩
    · dsimp [v]
      linear_combination hdist / 4
    · rw [hplus, hminus]
      exact ⟨hdet, (incidence_iff_meet A B J G X hdet).mp ⟨hA, hB⟩⟩
  · rintro ⟨m, v, hdist, hodd, heven, hdet, hX⟩
    obtain ⟨hJ, hG⟩ := (conic_endpoints a h b e f c m v).mpr ⟨hodd, heven⟩
    refine ⟨_, _, hJ, hG, ?_, hdet, (incidence_iff_meet A B _ _ X hdet).mpr hX⟩
    dsimp only
    linear_combination 4 * hdist
