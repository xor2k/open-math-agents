import OMAStatements.S_mo_385762

open OMA.S_mo_385762

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  classical
  intro X H _ _ _ feature _ R κ δ η hR hκ S hS Q hQ
  let B := {f : H // ‖f‖ ≤ R}
  -- Round each evaluation on the domain net to a point of the scalar net.
  have exists_round (f : B) (s : ↥S) : ∃ q : ↥Q, |value feature f.1 s.1 - q.1| ≤ η := by
    have hbound : |value feature f.1 s.1| ≤ κ * R :=
      (abs_real_inner_le_norm (feature s.1) f.1).trans
        ((mul_le_mul_of_nonneg_left f.2 (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hκ s.1) hR))
    obtain ⟨q, hq, herr⟩ := hQ _ hbound
    exact ⟨⟨q, hq⟩, herr⟩
  choose code hcode using exists_round
  -- Choose one representative of each tuple of rounded evaluations attained in the ball.
  let rep : Set.range code → B := Function.surjInv Set.rangeFactorization_surjective
  let center (c : Set.range code) : H := (rep c).1
  let centers : Finset H := Finset.univ.image center
  refine ⟨centers, ?_, ?_, ?_⟩
  · calc
      centers.card ≤ Fintype.card (Set.range code) :=
        Finset.card_image_le.trans_eq Finset.card_univ
      _ ≤ Fintype.card (↥S → ↥Q) := Fintype.card_subtype_le _
      _ = Q.card ^ S.card := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
  · intro g hg
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hg
    exact (rep c).2
  · intro f hf
    let b : B := ⟨f, hf⟩
    let c := Set.rangeFactorization code b
    refine ⟨center c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    have hsame : code (rep c) = code b :=
      congrArg Subtype.val (Function.surjInv_eq Set.rangeFactorization_surjective c)
    intro x
    obtain ⟨s, hs, hxs⟩ := hS x
    let site : ↥S := ⟨s, hs⟩
    have hg_round : |value feature (center c) s - (code b site).1| ≤ η := by
      rw [← hsame]
      exact hcode (rep c) site
    have hsite : |value feature f s - value feature (center c) s| ≤ 2 * η := by
      calc
        _ ≤ |value feature f s - (code b site).1| +
            |(code b site).1 - value feature (center c) s| := abs_sub_le _ _ _
        _ ≤ η + η := add_le_add (hcode b site) (by rwa [abs_sub_comm])
        _ = 2 * η := (two_mul η).symm
    -- Cauchy–Schwarz bounds the error of moving from a net point to x.
    have hmove (a : H) (ha : ‖a‖ ≤ R) : |value feature a x - value feature a s| ≤ δ * R := by
      rw [value, value, ← inner_sub_left]
      exact (abs_real_inner_le_norm (feature x - feature s) a).trans
        ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hxs hR))
    calc
      _ ≤ |value feature f x - value feature f s| +
          |value feature f s - value feature (center c) s| +
          |value feature (center c) s - value feature (center c) x| := by
        simpa only [Real.dist_eq] using
          dist_triangle4 (value feature f x) (value feature f s)
            (value feature (center c) s) (value feature (center c) x)
      _ ≤ 2 * η + 2 * R * δ := by
        have hg_move := hmove (center c) (rep c).2
        rw [abs_sub_comm] at hg_move
        linarith only [hmove f hf, hsite, hg_move]
