import OMAStatements.S_mo_269823

open NumberField hiding FinitePlace
open IsDedekindDomain Filter OMA.S_mo_269823

variable {K : Type*} [Field K] [NumberField K]

private lemma zero_inBall (v : FinitePlace K) (n : ℤ) : inBall v n 0 := by
  simp [inBall]

-- The single-place finite adele is integral away from that place.
-- adapted from `singleFinUnit` in proofs/mo-120585.lean
open Classical in
private noncomputable def singleFinite (v : FinitePlace K) (x : v.adicCompletion K) :
    FiniteAdeleRing (𝓞 K) K :=
  ⟨Pi.single v x, by
    rw [eventually_cofinite]
    refine (Set.finite_singleton v).subset ?_
    intro w hw
    by_contra hwv
    rw [Set.mem_singleton_iff] at hwv
    apply hw
    rw [Pi.single_eq_of_ne hwv]
    exact zero_mem _⟩

-- adapted from `singleFinUnit_apply_ne` in proofs/mo-120585.lean
private lemma singleFinite_apply_ne (v w : FinitePlace K) (x : v.adicCompletion K)
    (hw : w ≠ v) : singleFinite v x w = 0 := by
  classical
  change Pi.single v x w = 0
  rw [Pi.single_eq_of_ne hw]

private lemma finite_annihilator (ψ : LocalCharacters K) (v : FinitePlace K) (n : ℤ)
    (a : v.adicCompletion K) :
    (∀ x, inBall v n x → ψ.finite v (a * x) = 1) ↔
      inBall v (ψ.conductor v - n) a := by
  by_cases ha : a = 0
  · subst a
    simp [zero_inBall]
  -- Multiplication by a shifts the ball exponent by the negative logarithm of its valuation.
  let k : ℤ := WithZero.log (Valued.v a)
  have hk : Valued.v a = WithZero.exp k :=
    (WithZero.exp_log (Valued.v.ne_zero_iff.mpr ha)).symm
  have hscale (x : v.adicCompletion K) :
      inBall v (n - k) (a * x) ↔ inBall v n x := by
    have hexp : WithZero.exp (-(n - k)) = WithZero.exp k * WithZero.exp (-n) := by
      rw [← WithZero.exp_add]
      congr 1
      omega
    unfold inBall
    rw [map_mul, hk, hexp, mul_le_mul_iff_of_pos_left WithZero.exp_pos]
  have htranslate :
      (∀ x, inBall v n x → ψ.finite v (a * x) = 1) ↔
      (∀ y, inBall v (n - k) y → ψ.finite v y = 1) := by
    constructor
    · intro h y hy
      let x := a⁻¹ * y
      have hax : a * x = y := mul_inv_cancel_left₀ ha y
      rw [← hax] at hy ⊢
      exact h x ((hscale x).mp hy)
    · intro h x hx
      exact h (a * x) ((hscale x).mpr hx)
  rw [htranslate, ψ.conductor_spec, inBall, hk, WithZero.exp_le_exp]
  omega

private lemma infinite_annihilator (ψ : LocalCharacters K) (v : InfinitePlace K)
    (a : v.Completion) :
    (∀ x, ψ.infinite v (a * x) = 1) ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨y, hy⟩ := ψ.infinite_nontrivial v
    exact hy (by simpa only [mul_inv_cancel_left₀ ha] using h (a⁻¹ * y))
  · rintro rfl x
    simp

theorem OMA.solution : type_of% @OMA.S_mo_269823.main := by
  classical
  intro K _ _ ψ n _ a
  dsimp only
  have hcharacter (b : AdeleRing (𝓞 K) K) :
      adelicCharacter ψ (a * b) =
        (∏ v, ψ.infinite v (a.1 v * b.1 v)) *
        ∏ᶠ v, ψ.finite v (a.2 v * b.2 v) := rfl
  have hlocal :
      (∀ b : AdeleRing (𝓞 K) K,
        (∀ v, inBall v (n v) (b.2 v)) → adelicCharacter ψ (a * b) = 1) ↔
      (∀ v x, ψ.infinite v (a.1 v * x) = 1) ∧
      (∀ v x, inBall v (n v) x → ψ.finite v (a.2 v * x) = 1) := by
    constructor
    · intro h
      constructor
      · intro v x
        let b : AdeleRing (𝓞 K) K := (Pi.single v x, 0)
        have hb (w : FinitePlace K) : inBall w (n w) (b.2 w) :=
          zero_inBall w (n w)
        have hprod : (∏ w, ψ.infinite w (a.1 w * b.1 w)) =
            ψ.infinite v (a.1 v * x) := by
          rw [Finset.prod_eq_single v]
          · change ψ.infinite v (a.1 v * Pi.single v x v) = _
            rw [Pi.single_eq_same]
          · intro w _ hw
            change ψ.infinite w (a.1 w * Pi.single v x w) = 1
            simp [Pi.single_eq_of_ne hw]
          · simp
        have hfin : (∏ᶠ w, ψ.finite w (a.2 w * b.2 w)) = 1 := by
          have hf (w : FinitePlace K) : ψ.finite w (a.2 w * b.2 w) = 1 := by
            change ψ.finite w (a.2 w * 0) = 1
            simp
          simp [hf]
        simpa only [hcharacter, hprod, hfin, mul_one] using h b hb
      · intro v x hx
        let b : AdeleRing (𝓞 K) K := (0, singleFinite v x)
        have hb (w : FinitePlace K) : inBall w (n w) (b.2 w) := by
          by_cases hw : w = v
          · subst w
            change inBall v (n v) (Pi.single v x v)
            simpa only [Pi.single_eq_same] using hx
          · change inBall w (n w) (singleFinite v x w)
            rw [singleFinite_apply_ne v w x hw]
            exact zero_inBall w (n w)
        have hprod : (∏ w, ψ.infinite w (a.1 w * b.1 w)) = 1 := by
          have hi (w : InfinitePlace K) : ψ.infinite w (a.1 w * b.1 w) = 1 := by
            change ψ.infinite w (a.1 w * 0) = 1
            simp
          simp [hi]
        have hfin : (∏ᶠ w, ψ.finite w (a.2 w * b.2 w)) =
            ψ.finite v (a.2 v * x) := by
          rw [finprod_eq_single _ v]
          · change ψ.finite v (a.2 v * Pi.single v x v) = _
            rw [Pi.single_eq_same]
          · intro w hw
            change ψ.finite w (a.2 w * singleFinite v x w) = 1
            simp [singleFinite_apply_ne v w x hw]
        simpa only [hcharacter, hprod, hfin, one_mul] using h b hb
    · rintro ⟨hinf, hfin⟩ b hb
      rw [hcharacter]
      simp [hinf, fun v => hfin v (b.2 v) (hb v)]
  refine ⟨hlocal, hlocal.trans ?_⟩
  simp_rw [infinite_annihilator ψ, finite_annihilator ψ]
