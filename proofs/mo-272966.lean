import OMAStatements.S_mo_272966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272966.main := by
  intro K _ E _ _ _ g θ t ht hnr hcomm
  have hpow_shift : ∀ (k : ℕ) (p : ℤ) (v : E),
      g v = t ^ p • v → g ((θ ^ k) v) = t ^ (p + (k : ℤ)) • (θ ^ k) v := by
    intro k
    induction k with
    | zero => intro p v hv; simpa using hv
    | succ k ih =>
      intro p v hv
      have h1 : (θ ^ (k + 1)) v = θ ((θ ^ k) v) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [h1, hcomm, ih p v hv, map_smul, smul_smul]
      rw [show p + ((k + 1 : ℕ) : ℤ) = 1 + (p + (k : ℤ)) by push_cast; omega]
      congr 1
      rw [zpow_add₀ ht 1 (p + k), zpow_add₀ ht p k, zpow_one, zpow_natCast]
  refine ⟨?_, ?_, ?_⟩
  · intro lam v hv hlam
    by_contra hlam_ne
    have hiter : ∀ k : ℕ, θ ((g ^ k) v) = ((t⁻¹) ^ k * lam) • (g ^ k) v := by
      intro k
      induction k with
      | zero => simpa using hlam
      | succ k ih =>
        have hg_ne : g ((g ^ k) v) = (g ^ (k + 1)) v := by
          rw [pow_succ', LinearEquiv.mul_apply]
        have h1 : g (θ ((g ^ k) v)) = t • θ (g ((g ^ k) v)) := hcomm _
        rw [ih, map_smul, hg_ne] at h1
        have h2 := congrArg (fun w : E ↦ t⁻¹ • w) h1
        rw [smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] at h2
        rw [← h2]
        congr 1; rw [pow_succ]; ring
    have hnz : ∀ k : ℕ, (g ^ k) v ≠ 0 := by
      intro k h0
      exact hv ((g ^ k).injective (by rw [h0, map_zero]))
    have hev_inj : Function.Injective (fun k : ℕ ↦ (t⁻¹) ^ k * lam) := by
      intro i j hij
      have hp' : (t⁻¹) ^ i = (t⁻¹) ^ j := mul_right_cancel₀ hlam_ne hij
      have hp : t ^ i = t ^ j := inv_injective (by simpa [inv_pow] using hp')
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hnr (j - i) (by omega)
        have hmul : t ^ i * t ^ (j - i) = t ^ i * 1 := by
          rw [← pow_add, show i + (j - i) = j by omega, mul_one, hp]
        exact mul_left_cancel₀ (pow_ne_zero i ht) hmul
      · apply hnr (i - j) (by omega)
        have hmul : t ^ j * t ^ (i - j) = t ^ j * 1 := by
          rw [← pow_add, show j + (i - j) = i by omega, mul_one, hp]
        exact mul_left_cancel₀ (pow_ne_zero j ht) hmul
    have hfin : (Set.range (fun k : ℕ ↦ (t⁻¹) ^ k * lam)).Finite := by
      have : Set.range (fun k : ℕ ↦ (t⁻¹) ^ k * lam) ⊆
          {μ : K | Module.End.HasEigenvalue θ μ} := by
        rintro _ ⟨k, rfl⟩
        exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
          rw [Module.End.mem_eigenspace_iff]; exact hiter k, hnz k⟩
      exact (Module.End.finite_hasEigenvalue θ).subset this
    exact Set.infinite_range_of_injective hev_inj hfin
  · intro p v hv
    have := hpow_shift 1 p v hv
    simpa using this
  · intro a b hab hspan
    let N : ℕ := (b - a + 1).toNat
    have hzero_on : ∀ p ∈ Finset.Icc a b,
        ∀ w ∈ LinearMap.ker (g.toLinearMap - t ^ p • LinearMap.id), (θ ^ N) w = 0 := by
      intro p hp w hw
      have hgw : g w = t ^ p • w := sub_eq_zero.mp (by simpa using hw)
      have hsh : g ((θ ^ N) w) = t ^ (p + (N : ℤ)) • (θ ^ N) w := hpow_shift N p w hgw
      have hmem := hspan ((θ ^ N) w)
      -- show any vector in ⨆_{q ∈ Icc a b} E_q with eigenvalue t^r (r ∉ Icc a b) is 0!
      have hdisj : ∀ (s : Finset ℤ) (r : ℤ), r ∉ s →
          ∀ u ∈ ⨆ q ∈ s, LinearMap.ker (g.toLinearMap - t ^ q • LinearMap.id),
          g u = t ^ r • u → u = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro r _ u hu _
          simpa using hu
        | @insert q s hqs ih =>
          intro r hr u hu hgu
          have hrq : r ≠ q := fun h ↦ hr (h ▸ Finset.mem_insert_self q s)
          have hrs : r ∉ s := fun h ↦ hr (Finset.mem_insert_of_mem h)
          rw [Finset.iSup_insert] at hu
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hu
          have hgu1 : g u1 = t ^ q • u1 := sub_eq_zero.mp (by simpa using hu1)
          have hgu2_mem : g u2 - t ^ q • u2 ∈
              ⨆ q' ∈ s, LinearMap.ker (g.toLinearMap - t ^ q' • LinearMap.id) := by
            have hinv : ∀ u' ∈ ⨆ q' ∈ s, LinearMap.ker (g.toLinearMap - t ^ q' • LinearMap.id),
                g u' - t ^ q • u' ∈ ⨆ q' ∈ s, LinearMap.ker (g.toLinearMap - t ^ q' • LinearMap.id) := by
              intro u' hu'
              refine Submodule.iSup_induction _ (motive := fun x ↦ g x - t ^ q • x ∈ _) hu' ?_ (by simp) ?_
              · intro q' x hx
                by_cases hq' : q' ∈ s
                · rw [iSup_pos hq'] at hx
                  refine Submodule.mem_iSup_of_mem q' ?_
                  rw [iSup_pos hq']
                  have hgx : g x = t ^ q' • x := sub_eq_zero.mp (by simpa using hx)
                  rw [hgx, ← sub_smul]
                  exact Submodule.smul_mem _ _ hx
                · rw [iSup_neg hq'] at hx
                  simp only [Submodule.mem_bot] at hx
                  rw [hx, map_zero, smul_zero, sub_self]
                  exact zero_mem _
              · intro x y hx hy
                rw [map_add, smul_add, add_sub_add_comm]
                exact add_mem hx hy
            exact hinv u2 hu2
          have hdiff_ne : t ^ r - t ^ q ≠ 0 := by
            intro hz
            have heq_p : t ^ r = t ^ q := sub_eq_zero.mp hz
            rcases lt_or_gt_of_ne hrq with hlt | hgt
            · apply hnr (q - r).toNat (by omega)
              have hm : t ^ r * t ^ (q - r).toNat = t ^ r * 1 := by
                rw [← zpow_natCast, ← zpow_add₀ ht, show r + ((q - r).toNat : ℤ) = q by omega, mul_one, heq_p]
              exact mul_left_cancel₀ (zpow_ne_zero r ht) hm
            · apply hnr (r - q).toNat (by omega)
              have hm : t ^ q * t ^ (r - q).toNat = t ^ q * 1 := by
                rw [← zpow_natCast, ← zpow_add₀ ht, show q + ((r - q).toNat : ℤ) = r by omega, mul_one, heq_p]
              exact mul_left_cancel₀ (zpow_ne_zero q ht) hm
          have hsm : (t ^ r - t ^ q) • (u1 + u2) = g u2 - t ^ q • u2 := by
            rw [sub_smul, ← hgu, map_add, smul_add, hgu1]; abel
          have hu_mem : u1 + u2 ∈ ⨆ q' ∈ s, LinearMap.ker (g.toLinearMap - t ^ q' • LinearMap.id) := by
            have heq_u : u1 + u2 = (t ^ r - t ^ q)⁻¹ • (g u2 - t ^ q • u2) := by
              rw [← hsm, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
            rw [heq_u]
            exact Submodule.smul_mem _ _ hgu2_mem
          exact ih r hrs (u1 + u2) hu_mem hgu
      have hp_lo : a ≤ p := (Finset.mem_Icc.mp hp).1
      have hnot_mem : p + (N : ℤ) ∉ Finset.Icc a b := by
        simp only [Finset.mem_Icc]; omega
      exact hdisj (Finset.Icc a b) (p + (N : ℤ)) hnot_mem ((θ ^ N) w) hmem hsh
    ext v
    change (θ ^ N) v = 0
    refine Submodule.iSup_induction _ (motive := fun x ↦ (θ ^ N) x = 0) (hspan v) ?_ (map_zero _) ?_
    · intro p x hx
      by_cases hp : p ∈ Finset.Icc a b
      · rw [iSup_pos hp] at hx
        exact hzero_on p hp x hx
      · rw [iSup_neg hp] at hx
        rw [hx, map_zero]
    · intro x y hx hy; rw [map_add, hx, hy, add_zero]
