import OMAStatements.S_mo_428094
import Mathlib

namespace OMA.S_mo_428094

private lemma pow_val_eq_mul_pow_sub_one {k : Type} [Field k] {n : ℕ} [NeZero n]
    {q : k} (hq : IsPrimitiveRoot q n) (i : ZMod n) :
    q ^ i.val = q * q ^ (i - 1).val := by
  have hcast : (((i - 1).val + 1 : ℕ) : ZMod n) = i := by
    simp
  have hmod : ((i - 1).val + 1) % n = i.val := by
    rw [← ZMod.val_natCast, hcast]
  have hpow : q ^ ((i - 1).val + 1) = q ^ i.val := by
    conv_lhs => rw [← Nat.div_add_mod ((i - 1).val + 1) n, hmod]
    rw [pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
  rw [← hpow, pow_succ']

private lemma Y_single {k : Type} [Field k] {n : ℕ} [NeZero n]
    (ξ : k) (j : ZMod n) :
    Y ξ (Pi.single j (1 : k)) = ξ • Pi.single (j + 1) (1 : k) := by
  ext i
  simp only [Y, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j + 1
  · subst h
    simp [Pi.single_eq_same]
  · have h' : i - 1 ≠ j := fun hsub => h (eq_add_of_sub_eq hsub)
    simp [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]

end OMA.S_mo_428094

theorem OMA.solution : type_of% @OMA.S_mo_428094.main := by
  intro k _ _ n _ q ζ ξ hq hζ hξ
  constructor
  · ext v i
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      OMA.S_mo_428094.X, OMA.S_mo_428094.Y, LinearMap.coe_mk, AddHom.coe_mk]
    rw [OMA.S_mo_428094.pow_val_eq_mul_pow_sub_one hq i]
    ring
  · intro W hX hY
    classical
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      have hne : ∃ v ∈ W, v ≠ 0 := by
        by_contra h
        push Not at h
        exact hW ((Submodule.eq_bot_iff W).mpr h)
      rcases hne with ⟨v₀, hv₀W, hv₀⟩
      have hex_one : ∀ m : ℕ, ∀ v ∈ W, v ≠ 0 →
          (Finset.univ.filter (fun i : ZMod n => v i ≠ 0)).card = m →
          ∃ w ∈ W, w ≠ 0 ∧ (Finset.univ.filter (fun i : ZMod n => w i ≠ 0)).card = 1 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro v hvW hv0 hm
          by_cases hm0 : m = 0
          · subst hm0
            exfalso
            apply hv0
            ext i
            by_contra hvi
            have hi : i ∈ Finset.univ.filter (fun i : ZMod n => v i ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
            rw [Finset.card_eq_zero.mp hm] at hi
            exact Finset.notMem_empty i hi
          · by_cases hm1 : m = 1
            · exact ⟨v, hvW, hv0, hm.trans hm1⟩
            · have hm_gt : 1 < (Finset.univ.filter (fun i : ZMod n => v i ≠ 0)).card := by
                omega
              rcases Finset.one_lt_card.mp hm_gt with ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩
              have hvi₁ : v i₁ ≠ 0 := (Finset.mem_filter.mp hi₁).2
              have hvi₂ : v i₂ ≠ 0 := (Finset.mem_filter.mp hi₂).2
              let w : ZMod n → k := OMA.S_mo_428094.X q ζ v - (ζ * q ^ i₁.val) • v
              have hwW : w ∈ W := W.sub_mem (hX v hvW) (W.smul_mem _ hvW)
              have hwi₂ : w i₂ ≠ 0 := by
                simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  OMA.S_mo_428094.X, LinearMap.coe_mk, AddHom.coe_mk]
                have hq_ne : q ^ i₂.val ≠ q ^ i₁.val := by
                  intro heq
                  have hinj := hq.injOn_pow
                  have hi₁_lt : i₁.val ∈ (Finset.range n : Set ℕ) :=
                    Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₁))
                  have hi₂_lt : i₂.val ∈ (Finset.range n : Set ℕ) :=
                    Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i₂))
                  have hval : i₂.val = i₁.val := hinj hi₂_lt hi₁_lt heq
                  exact hi₁₂ (ZMod.val_injective n hval.symm)
                have hfac : ζ * q ^ i₂.val * v i₂ - ζ * q ^ i₁.val * v i₂ =
                    ζ * (q ^ i₂.val - q ^ i₁.val) * v i₂ := by ring
                rw [hfac]
                exact mul_ne_zero (mul_ne_zero hζ (sub_ne_zero.mpr hq_ne)) hvi₂
              have hw0 : w ≠ 0 := fun h => hwi₂ (by simp [h])
              have hsub : Finset.univ.filter (fun i : ZMod n => w i ≠ 0) ⊆
                  (Finset.univ.filter (fun i : ZMod n => v i ≠ 0)).erase i₁ := by
                intro i hi
                have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
                have hne₁ : i ≠ i₁ := by
                  intro heq
                  subst heq
                  apply hwi
                  simp [w, OMA.S_mo_428094.X]
                have hvi : v i ≠ 0 := by
                  intro hvzero
                  apply hwi
                  simp [w, OMA.S_mo_428094.X, hvzero]
                exact Finset.mem_erase.mpr ⟨hne₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
              have hcard_lt : (Finset.univ.filter (fun i : ZMod n => w i ≠ 0)).card < m := by
                have h1 := Finset.card_le_card hsub
                have h2 := Finset.card_erase_lt_of_mem hi₁
                omega
              exact ih _ hcard_lt w hwW hw0 rfl
      rcases hex_one _ v₀ hv₀W hv₀ rfl with ⟨v, hvW, _, hcard⟩
      rcases Finset.card_eq_one.mp hcard with ⟨i₀, hi₀⟩
      have hvi₀ : v i₀ ≠ 0 := by
        have hmem : i₀ ∈ Finset.univ.filter (fun i : ZMod n => v i ≠ 0) := by
          rw [hi₀]; exact Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp hmem).2
      have hsingle_i₀ : Pi.single i₀ (1 : k) ∈ W := by
        have heq : (v i₀)⁻¹ • v = Pi.single i₀ (1 : k) := by
          ext i
          by_cases h : i = i₀
          · subst h
            simp [Pi.single_eq_same, inv_mul_cancel₀ hvi₀]
          · have hnot : i ∉ Finset.univ.filter (fun j : ZMod n => v j ≠ 0) := by
              rw [hi₀]; exact Finset.notMem_singleton.mpr h
            have hvi : v i = 0 := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            simp [Pi.single_eq_of_ne h, hvi]
        rw [← heq]
        exact W.smul_mem _ hvW
      have hstep : ∀ j : ZMod n, Pi.single j (1 : k) ∈ W → Pi.single (j + 1) (1 : k) ∈ W := by
        intro j hj
        have heq : ξ⁻¹ • OMA.S_mo_428094.Y ξ (Pi.single j (1 : k)) = Pi.single (j + 1) (1 : k) := by
          rw [OMA.S_mo_428094.Y_single, smul_smul, inv_mul_cancel₀ hξ, one_smul]
        rw [← heq]
        exact W.smul_mem _ (hY _ hj)
      have hnat : ∀ r : ℕ, Pi.single (i₀ + (r : ZMod n)) (1 : k) ∈ W := by
        intro r
        induction r with
        | zero => simpa using hsingle_i₀
        | succ r ih =>
          rw [Nat.cast_succ, ← add_assoc]
          exact hstep _ ih
      have hall_single : ∀ j : ZMod n, Pi.single j (1 : k) ∈ W := by
        intro j
        have heq : i₀ + (((j - i₀).val : ℕ) : ZMod n) = j := by
          simp
        rw [← heq]
        exact hnat (j - i₀).val
      rw [Submodule.eq_top_iff']
      intro u
      have hu : u = ∑ j : ZMod n, u j • Pi.single j (1 : k) := by
        ext i
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [hu]
      exact W.sum_mem (fun j _ => W.smul_mem _ (hall_single j))
