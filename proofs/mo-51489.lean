import OMAStatements.S_mo_51489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_51489.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n w hw
    obtain ⟨i0, hi0⟩ := hw
    set g := Finset.univ.gcd w with hg
    have gpos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with h | h
      · have : g ∣ w i0 := Finset.gcd_dvd (Finset.mem_univ i0)
        rw [h] at this
        have := Nat.eq_zero_of_zero_dvd this
        omega
      · exact h
    have hdvd : ∀ i, g ∣ w i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
    choose k hk using hdvd
    have hbez : ∃ a : Fin n → ℤ, ∑ i, a i * (w i : ℤ) = g := by
      obtain ⟨a, ha⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset (Fin n)) (fun i => (w i : ℤ))
      set G := Finset.univ.gcd (fun i => (w i : ℤ)) with hG
      have ha' : ∑ i, a i * (w i : ℤ) = G :=
        (Finset.sum_congr rfl (fun i _ => mul_comm _ _)).trans ha.symm
      have h1 : G.natAbs ∣ g := by
        apply Finset.dvd_gcd
        intro i _
        have : G ∣ (w i : ℤ) := Finset.gcd_dvd (Finset.mem_univ i)
        exact Int.natAbs_dvd_natAbs.mpr this
      have h2 : (g : ℤ) ∣ G := by
        apply Finset.dvd_gcd
        intro i _
        exact Int.natCast_dvd_natCast.mpr ⟨k i, hk i⟩
      have h3 : G.natAbs = g := Nat.dvd_antisymm h1 (by
        have := Int.natAbs_dvd_natAbs.mpr h2
        simpa using this)
      rcases Int.natAbs_eq G with h | h
      · exact ⟨a, by rw [ha']; omega⟩
      · refine ⟨fun i => - a i, ?_⟩
        have : ∑ i, -a i * (w i : ℤ) = - ∑ i, a i * (w i : ℤ) := by
          simp [Finset.sum_neg_distrib]
        rw [this, ha']; omega
    obtain ⟨a, ha⟩ := hbez
    have hsum : ∑ i, a i * (k i : ℤ) = 1 := by
      have h1 : (g : ℤ) * ∑ i, a i * (k i : ℤ) = ∑ i, a i * (w i : ℤ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hk i]; push_cast; ring
      exact mul_left_cancel₀ (by exact_mod_cast gpos.ne') ((h1.trans ha).trans (mul_one _).symm)
    have hdiv : ∀ x : OMA.S_mo_51489.Phase, ∃ t, g • t = x := by
      intro x
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine ⟨((r / g : ℝ) : OMA.S_mo_51489.Phase), ?_⟩
      rw [← AddCircle.coe_nsmul]
      congr 1
      rw [nsmul_eq_mul]
      field_simp
    refine ⟨g, k, a, rfl, gpos, hk, hsum, ?_⟩
    intro p q
    unfold OMA.S_mo_51489.encode OMA.S_mo_51489.rotate
    constructor
    · intro h
      have hi : ∀ i, q i = p i + k i • ((∑ j, a j • q j) - ∑ j, a j • p j) := by
        intro i
        have := congrFun h i
        rw [← natCast_zsmul, smul_sub]
        calc q i = (q i - (k i : ℤ) • ∑ j, a j • q j) + (k i : ℤ) • ∑ j, a j • q j := by abel
          _ = (p i - (k i : ℤ) • ∑ j, a j • p j) + (k i : ℤ) • ∑ j, a j • q j := by rw [← this]
          _ = _ := by abel
      obtain ⟨t, ht⟩ := hdiv ((∑ j, a j • q j) - ∑ j, a j • p j)
      refine ⟨t, funext fun i => ?_⟩
      rw [hi i, ← ht, hk i, mul_comm, mul_smul]
    · rintro ⟨t, ht⟩
      funext i
      subst ht
      have hs : ∑ j, a j • (p j + w j • t) = ∑ j, a j • p j + (g : ℤ) • t := by
        simp only [smul_add, Finset.sum_add_distrib]
        congr 1
        rw [← ha, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_smul, natCast_zsmul]
      have e : (g * k i) • t = (k i : ℤ) • (g : ℤ) • t := by
        rw [smul_smul, ← natCast_zsmul]
        congr 1
        push_cast; ring
      beta_reduce
      rw [hs, smul_add, hk i, e]
      abel
  · intro n p q
    constructor
    · intro h; exact ⟨0, by subst h; funext i; simp [OMA.S_mo_51489.rotate]⟩
    · rintro ⟨t, ht⟩
      rw [ht]; funext i; simp [OMA.S_mo_51489.rotate]
  · intro X Y Z _ f h mass _ _ hfh
    unfold OMA.S_mo_51489.entropy
    simp_rw [hfh]
  · intro S y hy
    intro f
    refine ⟨fun z hz => ?_, ?_⟩
    · exact Finset.prod_eq_zero hz (by simp)
    · apply Finset.prod_pos
      intro z hz
      by_contra hneg
      have h1 : (y.1 - z.1)^2 + (y.2 - z.2)^2 = 0 := le_antisymm (not_lt.mp hneg) (by positivity)
      have h2 : y.1 - z.1 = 0 := by nlinarith [sq_nonneg (y.1 - z.1), sq_nonneg (y.2 - z.2)]
      have h3 : y.2 - z.2 = 0 := by nlinarith [sq_nonneg (y.1 - z.1), sq_nonneg (y.2 - z.2)]
      apply hy
      have : y = z := Prod.ext (by linarith) (by linarith)
      rw [this]; exact hz
