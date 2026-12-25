import OMAStatements.S_mo_185624
import Mathlib

open OMA.S_mo_185624

theorem OMA.solution : type_of% @OMA.S_mo_185624.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ V _ _ _ w F hanti h0 hlast
    have hstep : ∀ p : Fin (w + 1),
        Module.finrank k (F p.castSucc) =
        Module.finrank k (F p.succ) +
        Module.finrank k (F p.castSucc ⧸ (F p.succ).comap (F p.castSucc).subtype) := by
      intro p
      have hle : F p.succ ≤ F p.castSucc := hanti (Fin.castSucc_le_succ p)
      let S : Submodule k (F p.castSucc) := (F p.succ).comap (F p.castSucc).subtype
      have hadd := Submodule.finrank_quotient_add_finrank S
      have heqS : Module.finrank k S = Module.finrank k (F p.succ) := by
        let e : S ≃ₗ[k] F p.succ :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact e.finrank_eq
      rw [heqS] at hadd
      dsimp only [S] at hadd
      omega
    have htel : ∀ m (hm : m ≤ w + 1),
        Module.finrank k (F 0) =
        Module.finrank k (F ⟨m, by omega⟩) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin (w + 1) => p.1 < m),
          Module.finrank k (F p.castSucc ⧸ (F p.succ).comap (F p.castSucc).subtype) := by
      intro m hm
      induction m with
      | zero => simp; rfl
      | succ m ih =>
        let idx : Fin (w + 1) := ⟨m, by omega⟩
        have hfilt : Finset.univ.filter (fun p : Fin (w + 1) => p.1 < m + 1) =
            insert idx (Finset.univ.filter (fun p : Fin (w + 1) => p.1 < m)) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          omega
        have hnot : idx ∉ Finset.univ.filter (fun p : Fin (w + 1) => p.1 < m) := by
          simp [idx]
        rw [hfilt, Finset.sum_insert hnot]
        have hs := hstep idx
        have hih := ih (by omega)
        change Module.finrank k (F idx.castSucc) =
          Module.finrank k (F idx.succ) +
          Module.finrank k (F idx.castSucc ⧸ (F idx.succ).comap (F idx.castSucc).subtype) at hs
        change Module.finrank k (F 0) =
          Module.finrank k (F idx.castSucc) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin (w + 1) => p.1 < m), _ at hih
        change Module.finrank k (F 0) =
          Module.finrank k (F idx.succ) + _
        omega
    have h := htel (w + 1) le_rfl
    have hfull : Finset.univ.filter (fun p : Fin (w + 1) => p.1 < w + 1) = Finset.univ := by
      ext p; simp; exact Nat.lt_succ_iff.mp p.2
    rw [hfull, h0, finrank_top] at h
    have hb : F ⟨w + 1, by omega⟩ = ⊥ := hlast
    rw [hb, finrank_bot, zero_add] at h
    exact h
  · intro w h hsym
    have hpair : ∀ (s : Finset (Fin (w + 1))),
        (∀ p ∈ s, p.1 < w - p.1) →
        (∑ p ∈ s, h p) + (∑ p ∈ s, h (Fin.rev p)) = ∑ p ∈ s ∪ s.image Fin.rev, h p := by
      intro s hs
      have hdisj : Disjoint s (s.image Fin.rev) := by
        rw [Finset.disjoint_left]
        intro p hp hpr
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hpr
        have h1 := hs p hp
        have h2 := hs q hq
        have hval : p.1 = w - q.1 := by
          rw [← hqp, Fin.val_rev]; omega
        omega
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab => Fin.rev_injective hab)]
    constructor
    · rintro ⟨m, rfl⟩
      let s : Finset (Fin (2 * m + 1 + 1)) := Finset.univ.filter fun p => p.1 ≤ m
      have hlt : ∀ p ∈ s, p.1 < (2 * m + 1) - p.1 := by
        intro p hp
        have : p.1 ≤ m := (Finset.mem_filter.mp hp).2
        omega
      have hunion : s ∪ s.image Fin.rev = Finset.univ := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, iff_true, s]
        by_cases hp : p.1 ≤ m
        · exact Or.inl hp
        · right
          refine ⟨Fin.rev p, ?_, Fin.rev_rev p⟩
          rw [Fin.val_rev]; omega
      have hsum := hpair s hlt
      rw [hunion] at hsum
      have heq : ∑ p ∈ s, h (Fin.rev p) = ∑ p ∈ s, h p :=
        Finset.sum_congr rfl fun p _ => (hsym p).symm
      rw [heq] at hsum
      exact ⟨∑ p ∈ s, h p, hsum.symm⟩
    · intro m hw
      subst hw
      let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
      let s : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun p => p.1 < m
      have hlt : ∀ p ∈ s, p.1 < 2 * m - p.1 := by
        intro p hp
        have : p.1 < m := (Finset.mem_filter.mp hp).2
        omega
      have hunion : insert mid (s ∪ s.image Fin.rev) = Finset.univ := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, iff_true, s, mid, Fin.ext_iff]
        by_cases h1 : p.1 = m
        · exact Or.inl h1
        · right
          by_cases h2 : p.1 < m
          · exact Or.inl h2
          · right
            refine ⟨Fin.rev p, ?_, congrArg Fin.val (Fin.rev_rev p)⟩
            rw [Fin.val_rev]; omega
      have hnot : mid ∉ s ∪ s.image Fin.rev := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, s, mid]
        rintro (h1 | ⟨q, hq, hqm⟩)
        · omega
        · have : q.1 < m := hq
          have hval : 2 * m + 1 - (q.1 + 1) = m := by
            have := congrArg Fin.val hqm
            rwa [Fin.val_rev] at this
          omega
      have hsum := hpair s hlt
      have htot : ∑ p : Fin (2 * m + 1), h p = h mid + (∑ p ∈ s, h p + ∑ p ∈ s, h p) := by
        rw [← hunion, Finset.sum_insert hnot, ← hsum]
        have heq : ∑ p ∈ s, h (Fin.rev p) = ∑ p ∈ s, h p :=
          Finset.sum_congr rfl fun p _ => (hsym p).symm
        rw [heq]
      rw [htot]
      change (h mid + (∑ p ∈ s, h p + ∑ p ∈ s, h p)) % 2 = h mid % 2
      omega
  · intro q hq w1 w2 lam1 lam2
    have hqpos : 0 < q := by linarith
    have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
    have hs_gt1 : 1 < Real.sqrt q := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h1 h2
      unfold IsPure at h1 h2 ⊢
      rw [norm_mul, h1, h2, zpow_add₀ hs_pos.ne']
    · intro h1
      unfold IsPure at h1 ⊢
      rw [norm_inv, h1, zpow_neg]
    · intro h1
      unfold IsPure at h1 ⊢
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hqpos.le, h1]
      have hqinv : q⁻¹ = Real.sqrt q ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_two, Real.mul_self_sqrt hqpos.le]
      rw [hqinv, ← zpow_add₀ hs_pos.ne', show -2 + w1 = w1 - 2 by omega]
    · intro h1 h2
      unfold IsPure at h1 h2
      have heq : Real.sqrt q ^ w1 = Real.sqrt q ^ w2 := h1.symm.trans h2
      exact zpow_right_injective₀ hs_pos hs_gt1.ne' heq
    · intro h1
      unfold IsPure at h1
      have hnorm_sq : (lam1 * star lam1 : ℂ) = (q : ℂ) ^ w1 := by
        have hmul : lam1 * star lam1 = ((‖lam1‖ : ℝ) : ℂ) ^ 2 := by
          rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        rw [hmul, h1]
        have hr : (Real.sqrt q ^ w1) ^ (2 : ℕ) = q ^ w1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, Real.sq_sqrt hqpos.le]
        exact_mod_cast hr
      have hne : lam1 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h1
        exact (zpow_pos hs_pos w1).ne' h1.symm
      rw [div_eq_iff hne, mul_comm]
      exact hnorm_sq.symm
